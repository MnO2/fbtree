import FbTree.Bytes

/-!
# Feature search

The model of `search` / `child_hint` in `src/node.rs`, and the proof that the
feature shortcut computes exactly the lower bound that a plain comparison of
full keys would compute.

A node holds sorted keys `ks` that all start with a common prefix `P`. Per key
it stores a *feature*: the big-endian value of the four bytes following the
prefix, zero-padded. To locate a probe `key` the node

1. checks that `key` starts with `P` (only the bytes not already vouched for by
   the caller's hint `q`); if not, `key` is below or above *all* keys.
   The Rust code reads those prefix bytes from an inline copy of the last 8
   prefix bytes when it can and from the first key otherwise; the model reads
   them from the first key. Both hold the same bytes (`check_invariants`
   verifies the copy), so the model does not distinguish the two sources;
2. counts the stored features `< f` and `≤ f`, where `f` is the probe's own
   feature (this is the SIMD step);
3. binary-searches the remaining candidates — the keys whose feature equals
   `f` — by comparing actual key bytes.

`search_spec` states that the result is `lb ks key` and that the equality flag
is exact.
-/

namespace FbTree

/-! ## Features -/

/-- Big-endian value of the first `n` bytes of `s`, zero-padded. -/
def featAux : Nat → Bytes → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, b :: bs => b.toNat * 256 ^ n + featAux n bs

/-- The model of `feature(key, p)`: the four bytes of `key` from offset `p`. -/
def feature (key : Bytes) (p : Nat) : Nat := featAux 4 (key.drop p)

theorem featAux_lt (n : Nat) (s : Bytes) : featAux n s < 256 ^ n := by
  induction n generalizing s with
  | zero => simp [featAux]
  | succ n ih =>
    cases s with
    | nil =>
      simp only [featAux]
      exact Nat.pow_pos (by omega)
    | cons b bs =>
      have hb : b.toNat + 1 ≤ 256 := by have := b.toNat_lt; omega
      have h1 : (b.toNat + 1) * 256 ^ n ≤ 256 * 256 ^ n := Nat.mul_le_mul_right _ hb
      have h2 := ih bs
      have h3 : (b.toNat + 1) * 256 ^ n = b.toNat * 256 ^ n + 256 ^ n := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : 256 ^ (n + 1) = 256 * 256 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [featAux]
      omega

/-- Features are monotone: `s ≤ t` lexicographically implies
`feature s ≤ feature t`. This is the one property the search relies on. -/
theorem featAux_mono (n : Nat) {s t : Bytes} (h : bcmp s t ≠ .gt) : featAux n s ≤ featAux n t := by
  induction n generalizing s t with
  | zero => simp [featAux]
  | succ n ih =>
    cases s with
    | nil => simp [featAux]
    | cons a as =>
      cases t with
      | nil => simp at h
      | cons b bs =>
        rw [bcmp_cons_cons] at h
        simp only [featAux]
        by_cases hab : a < b
        · have h1 : a.toNat + 1 ≤ b.toNat := by rw [UInt8.lt_iff_toNat_lt] at hab; omega
          have h2 : (a.toNat + 1) * 256 ^ n ≤ b.toNat * 256 ^ n := Nat.mul_le_mul_right _ h1
          have h3 : (a.toNat + 1) * 256 ^ n = a.toNat * 256 ^ n + 256 ^ n := by
            rw [Nat.add_mul, Nat.one_mul]
          have h4 := featAux_lt n as
          omega
        · by_cases hba : b < a
          · simp [hab, hba] at h
          · have : a = b := u8_eq_of_not_lt hab hba
            subst this
            simp only [hab, ite_false] at h
            have := ih h
            omega

/-- Value stored in unused feature lanes (`u32::MAX`). -/
def PAD : Nat := 2 ^ 32 - 1

theorem feature_le_PAD (key : Bytes) (p : Nat) : feature key p ≤ PAD := by
  have := featAux_lt 4 (key.drop p)
  simp only [feature, PAD]; omega

/-! ## The algorithm -/

/-- Result of searching one node (`Found` in `node.rs`). -/
structure Found where
  /-- Number of keys strictly below the probe. -/
  idx : Nat
  /-- Whether the key at `idx` equals the probe. -/
  eq : Bool
  /-- Whether the probe starts with the node's prefix. -/
  prefixOk : Bool
  /-- The probe's feature (meaningful when `prefixOk`). -/
  feat : Nat

/-- Binary search among `ks[lo..hi)`, comparing key bytes from offset `p`. -/
def bsearch (ks : List Bytes) (p : Nat) (suffix : Bytes) (lo hi : Nat) : Nat × Bool :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match bcmp ((ks.getD mid []).drop p) suffix with
    | .lt => bsearch ks p suffix (mid + 1) hi
    | .gt => bsearch ks p suffix lo mid
    | .eq => (mid, true)
  else (lo, false)
termination_by hi - lo
decreasing_by all_goals omega

/-- Steps 2 and 3: feature counting, then binary search among the ties. -/
def searchCore (ks : List Bytes) (p : Nat) (lanes : List Nat) (key : Bytes) : Found :=
  let f := feature key p
  let lt := lanes.countP (fun x => decide (x < f))
  let le := min (lanes.countP (fun x => decide (x ≤ f))) ks.length
  let r := bsearch ks p (key.drop p) lt le
  ⟨r.1, r.2, true, f⟩

/-- The model of `search(n, key, q)`. `p` is the node's `prefix_len`, `lanes`
its 64 feature lanes, `q` the caller's hint. -/
def search (ks : List Bytes) (p : Nat) (lanes : List Nat) (key : Bytes) (q : Nat) : Found :=
  if q < p then
    match bcmp ((key.take p).drop q) (((ks.headD []).take p).drop q) with
    | .lt => ⟨0, false, false, 0⟩
    | .gt => ⟨ks.length, false, false, 0⟩
    | .eq => searchCore ks p lanes key
  else searchCore ks p lanes key

/-- The node invariant, as documented on `Node` in `node.rs` and checked at run
time by `check_invariants`. -/
structure NodeOk (ks : List Bytes) (P : Bytes) (lanes : List Nat) : Prop where
  /-- Keys are strictly increasing. -/
  sorted : Sorted ks
  /-- Every key starts with the prefix. -/
  pre : ∀ k ∈ ks, P <+: k
  /-- An empty node has an empty prefix. -/
  empty : ks = [] → P = []
  /-- Lane `i` holds the feature of key `i`; the remaining lanes hold `PAD`. -/
  lanes : ∃ m, lanes = ks.map (fun k => feature k P.length) ++ List.replicate m PAD

/-! ## Correctness -/

section
variable {ks : List Bytes} {P : Bytes} {key : Bytes}

/-- For keys carrying the prefix, comparing features can only agree with
comparing keys: a strictly smaller feature means a strictly smaller key. -/
theorem lt_of_feature_lt {k : Bytes} (hk : P <+: k) (hkey : P <+: key)
    (h : feature k P.length < feature key P.length) : k ≺ key := by
  obtain ⟨s, rfl⟩ := hk
  obtain ⟨u, rfl⟩ := hkey
  simp only [feature, List.drop_left] at h
  rw [blt_iff, bcmp_append_left]
  cases hc : bcmp s u with
  | lt => rfl
  | eq => rw [bcmp_eq_iff.mp hc] at h; omega
  | gt =>
    have := featAux_mono 4 (s := u) (t := s) (by rw [bcmp_gt_iff.mp hc]; simp)
    omega

/-- Counting lanes `< f` ignores the padding. -/
theorem countP_lt_lanes (f m : Nat) (hf : f ≤ PAD) (fs : List Nat) :
    (fs ++ List.replicate m PAD).countP (fun x => decide (x < f)) =
      fs.countP (fun x => decide (x < f)) := by
  rw [List.countP_append, List.countP_replicate]
  have : ¬ PAD < f := by omega
  simp [this]

/-- Counting lanes `≤ f` and clamping to the node length ignores the padding. -/
theorem countP_le_lanes (f m : Nat) (fs : List Nat) (hfs : ∀ x ∈ fs, x ≤ PAD) :
    min ((fs ++ List.replicate m PAD).countP (fun x => decide (x ≤ f))) fs.length =
      fs.countP (fun x => decide (x ≤ f)) := by
  rw [List.countP_append, List.countP_replicate]
  have hle : fs.countP (fun x => decide (x ≤ f)) ≤ fs.length := List.countP_le_length
  by_cases h : PAD ≤ f
  · have : fs.countP (fun x => decide (x ≤ f)) = fs.length := by
      rw [List.countP_eq_length]
      intro x hx
      have := hfs x hx
      simp; omega
    simp [h, this]
  · simp [h]; omega

/-- If a predicate is downward closed along a list, the elements satisfying it
form exactly the first `countP` elements. -/
theorem take_drop_countP {α : Type} (pr : α → Bool) (l : List α)
    (h : l.Pairwise (fun a b => pr b = true → pr a = true)) :
    (∀ x ∈ l.take (l.countP pr), pr x = true) ∧ (∀ x ∈ l.drop (l.countP pr), pr x = false) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases ha : pr a = true
    · rw [List.countP_cons_of_pos ha]
      obtain ⟨ih1, ih2⟩ := ih h2
      refine ⟨?_, by simpa using ih2⟩
      intro x hx
      simp only [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih1 x hx
    · have hall : ∀ b ∈ l, ¬ pr b = true := fun b hb hpb => ha (h1 b hb hpb)
      have h0 : l.countP pr = 0 := List.countP_eq_zero.mpr hall
      rw [List.countP_cons_of_neg ha, h0]
      refine ⟨by simp, ?_⟩
      intro x hx
      simp only [List.drop_zero, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using ha
      · simpa using hall x hx

/-- A split position with everything before it below `key` and nothing from it
on below `key` is the lower bound. -/
theorem lb_eq_of_split {α : Type} [Key α] {l : List α} {k : α} {m : Nat} (hm : m ≤ l.length)
    (h1 : ∀ x ∈ l.take m, x ≺ k) (h2 : ∀ x ∈ l.drop m, ¬ x ≺ k) : lb l k = m := by
  have e : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  rw [e, lb_append_left h1, lb_eq_zero_of_all_not_lt h2, List.length_take]
  omega

/-- In a sorted list, the elements before index `i` are below `l[i]` and the
elements after it are above. -/
theorem sorted_around {α : Type} [Key α] {l : List α} (hs : Sorted l) {i : Nat} (hi : i < l.length) :
    (∀ x ∈ l.take i, x ≺ l[i]) ∧ (∀ x ∈ l.drop (i + 1), l[i] ≺ x) := by
  have e : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hs' : Sorted (l.take i ++ l[i] :: l.drop (i + 1)) := e ▸ hs
  obtain ⟨_, hr, hx⟩ := List.pairwise_append.mp hs'
  exact ⟨fun x hx' => hx x hx' _ List.mem_cons_self, fun x hx' => (List.pairwise_cons.mp hr).1 x hx'⟩

/-- The binary search over the candidate window is correct, given that
everything before the window is below the probe and everything from its end on
is above. -/
theorem bsearch_spec (hs : Sorted ks) (hpre : ∀ k ∈ ks, P <+: k) (u : Bytes) :
    ∀ (d lo hi : Nat), hi - lo = d → lo ≤ hi → hi ≤ ks.length →
      (∀ k ∈ ks.take lo, k ≺ P ++ u) → (∀ k ∈ ks.drop hi, (P ++ u) ≺ k) →
      (bsearch ks P.length u lo hi).1 = lb ks (P ++ u) ∧
        ((bsearch ks P.length u lo hi).2 = true ↔ ks[lb ks (P ++ u)]? = some (P ++ u)) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro lo hi hd hle hhi hlo_lt hhi_gt
    unfold bsearch
    by_cases hlt : lo < hi
    · simp only [hlt, ite_true]
      have hmid : (lo + hi) / 2 < ks.length := by omega
      have hget : ks.getD ((lo + hi) / 2) [] = ks[(lo + hi) / 2] := by
        simp [List.getD, List.getElem?_eq_getElem hmid]
      obtain ⟨s, hsm⟩ := hpre _ (List.getElem_mem hmid)
      have hdrop : (ks.getD ((lo + hi) / 2) []).drop P.length = s := by
        rw [hget, ← hsm, List.drop_left]
      have hcmp : bcmp s u = bcmp ks[(lo + hi) / 2] (P ++ u) := by
        rw [← hsm, bcmp_append_left]
      obtain ⟨hbefore, hafter⟩ := sorted_around hs hmid
      rw [hdrop]
      cases hc : bcmp s u with
      | lt =>
        simp only
        have hmk : ks[(lo + hi) / 2] ≺ P ++ u := by rw [blt_iff, ← hcmp]; exact hc
        refine ih (hi - ((lo + hi) / 2 + 1)) (by omega) _ _ rfl (by omega) hhi ?_ hhi_gt
        intro k hk
        rw [List.take_add_one, List.mem_append] at hk
        rcases hk with hk | hk
        · exact Key.lt_trans (hbefore k hk) hmk
        · simp [List.getElem?_eq_getElem hmid] at hk
          exact hk ▸ hmk
      | gt =>
        simp only
        have hkm : (P ++ u) ≺ ks[(lo + hi) / 2] := by
          rw [blt_iff]; exact bcmp_gt_iff.mp (hcmp ▸ hc)
        refine ih ((lo + hi) / 2 - lo) (by omega) _ _ rfl (by omega) (by omega) hlo_lt ?_
        intro k hk
        rw [List.drop_eq_getElem_cons hmid, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hkm
        · exact Key.lt_trans hkm (hafter k hk)
      | eq =>
        simp only
        have hkey : ks[(lo + hi) / 2] = P ++ u := bcmp_eq_iff.mp (hcmp ▸ hc)
        have hlb : lb ks (P ++ u) = (lo + hi) / 2 := by
          refine lb_eq_of_split (by omega) (fun x hx => hkey ▸ hbefore x hx) ?_
          intro x hx
          rw [List.drop_eq_getElem_cons hmid, List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [hkey]; exact Key.lt_irrefl _
          · exact Key.lt_asymm (hkey ▸ hafter x hx)
        refine ⟨hlb.symm, ?_⟩
        simp [hlb, List.getElem?_eq_getElem hmid, hkey]
    · have hEq : lo = hi := by omega
      subst hEq
      simp only [hlt, ite_false]
      have hlb : lb ks (P ++ u) = lo :=
        lb_eq_of_split hhi hlo_lt (fun x hx => Key.lt_asymm (hhi_gt x hx))
      refine ⟨hlb.symm, ?_⟩
      simp only [Bool.false_eq_true, false_iff, hlb]
      intro hget
      have hmem : P ++ u ∈ ks.drop lo := by
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hget
        rw [List.drop_eq_getElem_cons hl, he]; simp
      exact Key.lt_irrefl _ (hhi_gt _ hmem)

/-- Steps 2 and 3 are correct for a probe that carries the node prefix. -/
theorem searchCore_spec {lanes : List Nat} (ok : NodeOk ks P lanes) (hkey : P <+: key) :
    (searchCore ks P.length lanes key).idx = lb ks key ∧
      ((searchCore ks P.length lanes key).eq = true ↔ ks[lb ks key]? = some key) := by
  obtain ⟨u, rfl⟩ := hkey
  obtain ⟨m, rfl⟩ := ok.lanes
  let f := feature (P ++ u) P.length
  have hfs : ∀ x ∈ ks.map (fun k => feature k P.length), x ≤ PAD := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact feature_le_PAD _ _
  have hlt := countP_lt_lanes f m (feature_le_PAD _ _) (ks.map (fun k => feature k P.length))
  have hle := countP_le_lanes f m (ks.map (fun k => feature k P.length)) hfs
  rw [List.length_map] at hle
  rw [List.countP_map] at hlt hle
  -- Both feature predicates are downward closed along the sorted keys.
  have hmono : ∀ {a b : Bytes}, a ∈ ks → b ∈ ks → a ≺ b → feature a P.length ≤ feature b P.length := by
    intro a b ha hb hab
    obtain ⟨sa, rfl⟩ := ok.pre a ha
    obtain ⟨sb, rfl⟩ := ok.pre b hb
    simp only [feature, List.drop_left]
    refine featAux_mono 4 ?_
    rw [blt_iff, bcmp_append_left] at hab
    rw [hab]; simp
  have hp1 : ks.Pairwise (fun a b =>
      ((fun x => decide (x < f)) ∘ fun k => feature k P.length) b = true →
      ((fun x => decide (x < f)) ∘ fun k => feature k P.length) a = true) := by
    refine List.Pairwise.imp_of_mem ?_ ok.sorted
    intro a b ha hb hab
    have := hmono ha hb hab
    simp only [Function.comp, decide_eq_true_eq]; omega
  have hp2 : ks.Pairwise (fun a b =>
      ((fun x => decide (x ≤ f)) ∘ fun k => feature k P.length) b = true →
      ((fun x => decide (x ≤ f)) ∘ fun k => feature k P.length) a = true) := by
    refine List.Pairwise.imp_of_mem ?_ ok.sorted
    intro a b ha hb hab
    have := hmono ha hb hab
    simp only [Function.comp, decide_eq_true_eq]; omega
  obtain ⟨t1, _⟩ := take_drop_countP _ ks hp1
  obtain ⟨_, d2⟩ := take_drop_countP _ ks hp2
  have hcount : ks.countP ((fun x => decide (x < f)) ∘ fun k => feature k P.length) ≤
      ks.countP ((fun x => decide (x ≤ f)) ∘ fun k => feature k P.length) := by
    refine List.countP_mono_left ?_
    intro x _ hx
    simp only [Function.comp, decide_eq_true_eq] at hx ⊢; omega
  have hspec := bsearch_spec ok.sorted ok.pre u _ _ _ rfl hcount List.countP_le_length
    (by
      intro k hk
      have hk' := t1 k hk
      simp only [Function.comp, decide_eq_true_eq] at hk'
      exact lt_of_feature_lt (ok.pre k (List.mem_of_mem_take hk)) (List.prefix_append _ _) hk')
    (by
      intro k hk
      have hk' := d2 k hk
      simp only [Function.comp, decide_eq_false_iff_not, Nat.not_le] at hk'
      exact lt_of_feature_lt (List.prefix_append _ _) (ok.pre k (List.mem_of_mem_drop hk)) hk')
  simp only [searchCore, List.drop_left]
  rw [hlt, hle]
  exact hspec

/-- **Correctness of the feature search.** For a node satisfying the invariant
and a valid hint (`P.take q` is a prefix of the probe; `q = 0` always is), the
search returns the lower bound of the probe among the node's keys, reports
equality exactly, and reports exactly whether the probe carries the prefix. -/
theorem search_spec {lanes : List Nat} {q : Nat} (ok : NodeOk ks P lanes) (hq : P.take q <+: key) :
    (search ks P.length lanes key q).idx = lb ks key ∧
      ((search ks P.length lanes key q).eq = true ↔ ks[lb ks key]? = some key) ∧
      ((search ks P.length lanes key q).prefixOk = true ↔ P <+: key) ∧
      ((search ks P.length lanes key q).prefixOk = true →
        (search ks P.length lanes key q).feat = feature key P.length) := by
  have core : P <+: key →
      (searchCore ks P.length lanes key).idx = lb ks key ∧
      ((searchCore ks P.length lanes key).eq = true ↔ ks[lb ks key]? = some key) ∧
      ((searchCore ks P.length lanes key).prefixOk = true ↔ P <+: key) ∧
      ((searchCore ks P.length lanes key).prefixOk = true →
        (searchCore ks P.length lanes key).feat = feature key P.length) := by
    intro hkey
    obtain ⟨h1, h2⟩ := searchCore_spec ok hkey
    exact ⟨h1, h2, by simp [searchCore, hkey], by simp [searchCore]⟩
  unfold search
  by_cases hqp : q < P.length
  · simp only [hqp, ite_true]
    -- A non-empty prefix means a non-empty node.
    have hne : ks ≠ [] := by
      intro h
      have := ok.empty h
      subst this; simp at hqp
    obtain ⟨k0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨s0, hk0⟩ := ok.pre k0 (by simp)
    obtain ⟨x, hx⟩ := hq
    -- `P = T ++ R` with `T` the part the hint vouches for.
    have hPsplit : P = P.take q ++ P.drop q := (List.take_append_drop q P).symm
    have hTlen : (P.take q).length = q := by rw [List.length_take]; omega
    have hRlen : (P.drop q).length = P.length - q := List.length_drop
    have e1 : (key.take P.length).drop q = x.take (P.drop q).length := by
      have hTle : (P.take q).length ≤ P.length := by rw [hTlen]; omega
      rw [← hx, List.take_append, hTlen, List.take_of_length_le hTle, hRlen]
      have hdl := List.drop_left (l₁ := P.take q) (l₂ := x.take (P.length - q))
      rw [hTlen] at hdl
      exact hdl
    have e2 : (((k0 :: rest).headD []).take P.length).drop q = P.drop q := by
      simp only [List.headD_cons]
      rw [← hk0, List.take_left]
    rw [e1, e2]
    have hall : ∀ k ∈ k0 :: rest, ∀ s, k = P ++ s → bcmp key k = bcmp x (P.drop q ++ s) := by
      intro k _ s hs
      rw [hs, ← hx]
      conv => lhs; rhs; rw [hPsplit]
      rw [List.append_assoc, bcmp_append_left]
    cases hc : bcmp (x.take (P.drop q).length) (P.drop q) with
    | lt =>
      simp only
      have hlt : ∀ k ∈ k0 :: rest, key ≺ k := by
        intro k hk
        obtain ⟨s, hs⟩ := ok.pre k hk
        rw [blt_iff, hall k hk s hs.symm]
        exact bcmp_lt_of_take_lt hc s
      have hlb : lb (k0 :: rest) key = 0 :=
        lb_eq_zero_of_all_not_lt (fun k hk => Key.lt_asymm (hlt k hk))
      refine ⟨hlb.symm, ?_, ?_, by simp⟩
      · simp only [Bool.false_eq_true, false_iff, hlb]
        intro h
        simp at h
        exact Key.lt_irrefl key (h ▸ hlt k0 (by simp))
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨u, hu⟩
        have : x = P.drop q ++ u := by
          have h' : P.take q ++ x = P.take q ++ (P.drop q ++ u) := by
            rw [hx, ← List.append_assoc, List.take_append_drop, hu]
          exact List.append_cancel_left h'
        rw [this, List.take_left] at hc
        simp at hc
    | gt =>
      simp only
      have hgt : ∀ k ∈ k0 :: rest, k ≺ key := by
        intro k hk
        obtain ⟨s, hs⟩ := ok.pre k hk
        rw [blt_iff]
        apply bcmp_gt_iff.mp
        rw [hall k hk s hs.symm]
        exact bcmp_gt_of_take_gt hc s
      have hlb : lb (k0 :: rest) key = (k0 :: rest).length := lb_eq_length_of_all_lt hgt
      refine ⟨hlb.symm, ?_, ?_, by simp⟩
      · simp [hlb]
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨u, hu⟩
        have : x = P.drop q ++ u := by
          have h' : P.take q ++ x = P.take q ++ (P.drop q ++ u) := by
            rw [hx, ← List.append_assoc, List.take_append_drop, hu]
          exact List.append_cancel_left h'
        rw [this, List.take_left] at hc
        simp at hc
    | eq =>
      simp only
      apply core
      obtain ⟨y, hy⟩ := isPrefix_of_take_eq hc
      exact ⟨y, by rw [← hx, ← hy, ← List.append_assoc, List.take_append_drop]⟩
  · simp only [hqp, ite_false]
    apply core
    have : P.take q = P := List.take_of_length_le (by omega)
    exact this ▸ hq

end

/-! ## Hints for the descent

After searching an inner node, `child_hint` derives how many leading bytes of
the probe are already known to agree with the chosen anchor, by looking at how
many leading feature bytes coincide. Because a child's prefix is a prefix of
its anchor, that number is a valid hint for searching the child.
-/

/-- The four feature bytes: the bytes of `s`, zero-padded to length 4. -/
def pad4 (s : Bytes) : Bytes := (s ++ [0, 0, 0, 0]).take 4

/-- The model of `child_hint`. `same` in the Rust code, computed there as
`leading_zeros(f ^ g) / 8`, is the number of leading feature bytes that agree:
`lcp (pad4 _) (pad4 _)`. -/
def childHint (p : Nat) (prefixOk : Bool) (key anchor : Bytes) (q : Nat) : Nat :=
  if prefixOk then
    p + min (lcp (pad4 (key.drop p)) (pad4 (anchor.drop p))) (key.length - p)
  else min q p

theorem lcp_take_le (a b : Bytes) (n : Nat) : lcp (a.take n) (b.take n) ≤ lcp a b := by
  induction a generalizing b n with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      cases n with
      | zero => simp [lcp]
      | succ n =>
        simp only [List.take_succ_cons]
        unfold lcp
        by_cases h : x = y
        · simp only [h, ite_true]; have := ih ys n; omega
        · simp [h]

/-- Agreement on padded bytes implies agreement on real bytes, as long as only
real bytes of the probe are counted. -/
theorem take_isPrefix_of_le_lcp (z z' : Bytes) :
    ∀ (m : Nat) (u s : Bytes), m ≤ lcp (u ++ z) (s ++ z') → m ≤ u.length → s.take m <+: u := by
  intro m
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro u s h hu
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases s with
      | nil => simp
      | cons b s' =>
        simp only [List.cons_append] at h
        unfold lcp at h
        by_cases hab : a = b
        · simp only [hab, ite_true] at h
          subst hab
          simp only [List.take_succ_cons, List.prefix_cons_inj]
          exact ih u' s' (by omega) (by simpa using hu)
        · simp [hab] at h

/-- **The hint is sound**: the first `childHint …` bytes of the anchor (or the
whole anchor, if it is shorter) are a prefix of the probe. -/
theorem childHint_valid {P key anchor : Bytes} {q : Nat} {prefixOk : Bool}
    (ha : P <+: anchor) (hq : P.take q <+: key) (hok : prefixOk = true → P <+: key) :
    anchor.take (childHint P.length prefixOk key anchor q) <+: key := by
  obtain ⟨s, rfl⟩ := ha
  unfold childHint
  cases prefixOk with
  | true =>
    obtain ⟨u, rfl⟩ := hok rfl
    simp only [ite_true, List.drop_left, List.length_append, Nat.add_sub_cancel_left]
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.prefix_append_right_inj]
    refine take_isPrefix_of_le_lcp [0, 0, 0, 0] [0, 0, 0, 0] _ u s ?_ (Nat.min_le_right _ _)
    exact Nat.le_trans (Nat.min_le_left _ _) (lcp_take_le _ _ 4)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [List.take_append_of_le_length (Nat.min_le_right _ _)]
    refine List.IsPrefix.trans ?_ hq
    refine List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _) ?_
    simp only [List.length_take]; omega

/-- A hint that is valid for an anchor is valid for any node whose prefix is a
prefix of that anchor — in particular for the child the anchor belongs to. -/
theorem hint_valid_for_child {Pc key anchor : Bytes} {h : Nat} (hc : Pc <+: anchor)
    (hv : anchor.take h <+: key) : Pc.take h <+: key := by
  obtain ⟨s, rfl⟩ := hc
  refine List.IsPrefix.trans ?_ hv
  rw [List.take_append]
  exact List.prefix_append _ _

end FbTree
