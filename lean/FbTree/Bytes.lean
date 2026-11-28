import FbTree.Order

/-!
# Byte strings

Keys of the Rust implementation are `&[u8]`, ordered by `<[u8] as Ord>::cmp`:
lexicographic on unsigned bytes, a proper prefix being smaller. `bcmp` is that
comparison; this file proves it is a strict total order and establishes the
prefix lemmas the feature search rests on.
-/

namespace FbTree

/-- A key: a string of bytes. -/
abbrev Bytes := List UInt8

/-- Three-way lexicographic comparison, the model of `<[u8] as Ord>::cmp`. -/
def bcmp : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else bcmp as bs

@[simp] theorem bcmp_nil_nil : bcmp [] [] = .eq := rfl
@[simp] theorem bcmp_nil_cons (b : UInt8) (bs : Bytes) : bcmp [] (b :: bs) = .lt := rfl
@[simp] theorem bcmp_cons_nil (a : UInt8) (as : Bytes) : bcmp (a :: as) [] = .gt := rfl

theorem bcmp_cons_cons (a b : UInt8) (as bs : Bytes) :
    bcmp (a :: as) (b :: bs) = if a < b then .lt else if b < a then .gt else bcmp as bs := rfl

theorem u8_lt_irrefl (a : UInt8) : ¬ a < a := by
  rw [UInt8.lt_iff_toNat_lt]; omega

theorem u8_lt_asymm {a b : UInt8} (h : a < b) : ¬ b < a := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

theorem u8_lt_trans {a b c : UInt8} (h₁ : a < b) (h₂ : b < c) : a < c := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

theorem u8_eq_of_not_lt {a b : UInt8} (h₁ : ¬ a < b) (h₂ : ¬ b < a) : a = b := by
  rw [UInt8.lt_iff_toNat_lt] at *
  exact UInt8.toNat_inj.mp (by omega)

@[simp] theorem bcmp_self (a : Bytes) : bcmp a a = .eq := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [bcmp_cons_cons, ih]

theorem bcmp_eq_iff {a b : Bytes} : bcmp a b = .eq ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        rw [bcmp_cons_cons] at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · next h1 h2 => rw [u8_eq_of_not_lt h1 h2, ih h]
  · rintro rfl; exact bcmp_self a

/-- Swapping the arguments swaps the outcome. -/
theorem bcmp_gt_iff {a b : Bytes} : bcmp a b = .gt ↔ bcmp b a = .lt := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      rw [bcmp_cons_cons, bcmp_cons_cons]
      by_cases h1 : x < y
      · simp [h1, u8_lt_asymm h1]
      · by_cases h2 : y < x
        · simp [h1, h2]
        · simp [h1, h2, ih]

theorem bcmp_trans {a b c : Bytes} (h₁ : bcmp a b = .lt) (h₂ : bcmp b c = .lt) : bcmp a c = .lt := by
  induction a generalizing b c with
  | nil =>
    cases c with
    | nil => cases b <;> simp at h₁ h₂
    | cons z zs => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h₁
    | cons y ys =>
      cases c with
      | nil => simp at h₂
      | cons z zs =>
        rw [bcmp_cons_cons] at h₁ h₂ ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · simp [u8_lt_trans hxy hyz]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at h₂
            · have : y = z := u8_eq_of_not_lt hyz hzy
              subst this; simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at h₁
          · have : x = y := u8_eq_of_not_lt hxy hyx
            subst this
            by_cases hyz : x < z
            · simp [hyz]
            · by_cases hzy : z < x
              · simp [hyz, hzy] at h₂
              · simp only [hxy, hyz, hzy, ite_false] at h₁ h₂ ⊢
                exact ih h₁ h₂

theorem bcmp_total (a b : Bytes) : bcmp a b = .lt ∨ a = b ∨ bcmp b a = .lt := by
  cases h : bcmp a b with
  | lt => exact Or.inl rfl
  | eq => exact Or.inr (Or.inl (bcmp_eq_iff.mp h))
  | gt => exact Or.inr (Or.inr (bcmp_gt_iff.mp h))

/-- Byte strings under `bcmp` are keys. -/
instance : Key Bytes where
  lt a b := bcmp a b = .lt
  lt_irrefl a h := by simp at h
  lt_trans := bcmp_trans
  lt_total := bcmp_total
  decLt _ _ := inferInstance
  decEq := inferInstance

theorem blt_iff {a b : Bytes} : a ≺ b ↔ bcmp a b = .lt := Iff.rfl

/-! ## Prefixes -/

/-- A shared prefix does not influence the comparison. -/
@[simp] theorem bcmp_append_left (p a b : Bytes) : bcmp (p ++ a) (p ++ b) = bcmp a b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [bcmp_cons_cons, ih]

/-- If the first `r.length` bytes of `x` are below `r`, then `x` is below every
extension of `r`. This covers both a differing byte and `x` being a proper
prefix of `r`. -/
theorem bcmp_lt_of_take_lt {x r : Bytes} (h : bcmp (x.take r.length) r = .lt) (s : Bytes) :
    bcmp x (r ++ s) = .lt := by
  induction r generalizing x with
  | nil => cases x <;> simp at h
  | cons y ys ih =>
    cases x with
    | nil => rfl
    | cons z zs =>
      simp only [List.length_cons, List.take_succ_cons, bcmp_cons_cons, List.cons_append] at h ⊢
      by_cases h1 : z < y
      · simp [h1]
      · by_cases h2 : y < z
        · simp [h1, h2] at h
        · simp only [h1, h2, ite_false] at h ⊢
          exact ih h

/-- If the first `r.length` bytes of `x` are above `r`, then `x` is above every
extension of `r`. -/
theorem bcmp_gt_of_take_gt {x r : Bytes} (h : bcmp (x.take r.length) r = .gt) (s : Bytes) :
    bcmp x (r ++ s) = .gt := by
  induction r generalizing x with
  | nil => cases x <;> simp at h
  | cons y ys ih =>
    cases x with
    | nil => simp at h
    | cons z zs =>
      simp only [List.length_cons, List.take_succ_cons, bcmp_cons_cons, List.cons_append] at h ⊢
      by_cases h1 : z < y
      · simp [h1] at h
      · by_cases h2 : y < z
        · simp [h1, h2]
        · simp only [h1, h2, ite_false] at h ⊢
          exact ih h

/-- If the first `r.length` bytes of `x` equal `r`, then `r` is a prefix of `x`. -/
theorem isPrefix_of_take_eq {x r : Bytes} (h : bcmp (x.take r.length) r = .eq) : r <+: x := by
  rw [bcmp_eq_iff] at h
  exact h ▸ List.take_prefix _ _

/-- **Sandwich lemma.** A key lying between two keys that share a prefix shares
that prefix too. This is why a key inserted strictly inside a node can never
invalidate the node's common prefix, and why only the two ends need a check. -/
theorem isPrefix_of_between {p a b k : Bytes} (ha : p <+: a) (hb : p <+: b)
    (hak : ¬ k ≺ a) (hkb : ¬ b ≺ k) : p <+: k := by
  obtain ⟨sa, rfl⟩ := ha
  obtain ⟨sb, rfl⟩ := hb
  cases h : bcmp (k.take p.length) p with
  | lt => exact absurd (bcmp_lt_of_take_lt h sa) hak
  | gt => exact absurd (bcmp_gt_iff.mp (bcmp_gt_of_take_gt h sb)) hkb
  | eq => exact isPrefix_of_take_eq h

/-- Length of the longest common prefix, the model of `lcp` in `node.rs`. -/
def lcp : Bytes → Bytes → Nat
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0
  | _, _ => 0

theorem take_lcp_isPrefix_left (a b : Bytes) : a.take (lcp a b) <+: a := List.take_prefix _ _

theorem take_lcp_isPrefix_right (a b : Bytes) : a.take (lcp a b) <+: b := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      unfold lcp
      split
      · next h => subst h; simpa using ih ys
      · simp

theorem lcp_le_left (a b : Bytes) : lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      unfold lcp
      split
      · have := ih ys; simp; omega
      · simp

/-- Shrinking a node prefix `p` to its first `lcp k k₀` bytes, where `k₀` is
any key of the node, makes it a prefix of the new key `k` while it stays a
prefix of `k₀` (`shrink_prefix_for` in `node.rs`). -/
theorem shrink_prefix_valid {p k k₀ : Bytes} (h₀ : p <+: k₀) :
    (p.take (lcp k k₀) <+: k) ∧ (p.take (lcp k k₀) <+: k₀) := by
  have hp : p.take (lcp k k₀) <+: k₀ := (List.take_prefix _ _).trans h₀
  refine ⟨?_, hp⟩
  have hk : k.take (lcp k k₀) <+: k₀ := take_lcp_isPrefix_right k k₀
  have hlen : (p.take (lcp k k₀)).length ≤ (k.take (lcp k k₀)).length := by
    have := lcp_le_left k k₀
    simp only [List.length_take]; omega
  exact (List.prefix_of_prefix_length_le hp hk hlen).trans (List.take_prefix _ _)

end FbTree
