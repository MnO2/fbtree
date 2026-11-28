import FbTree.Tree

/-!
# Well-formedness and routing

`WF` is the structural invariant of a node. It is the model-level counterpart
of what `check_invariants` verifies on the Rust tree: bounded node size, keys
in strictly increasing order, exact anchors, exact subtree sizes, no empty
children.

The second half proves the *routing lemmas*: with exact anchors, the lower
bound of `k` among the anchors of an inner node identifies the one child that
can contain `k`.
-/

namespace FbTree

open Tree

variable {α : Type}

/-- The keys below a list of slots, in order. -/
def flat (h : Nat) (ss : List (Slot α (Tree α h))) : List α :=
  ss.flatMap (fun s => toList h s.child)

theorem toList_succ (h : Nat) (t : Tree α (h + 1)) : toList (h + 1) t = flat h t := rfl

@[simp] theorem flat_nil (h : Nat) : flat h ([] : List (Slot α (Tree α h))) = [] := rfl

@[simp] theorem flat_cons (h : Nat) (s : Slot α (Tree α h)) (ss : List (Slot α (Tree α h))) :
    flat h (s :: ss) = toList h s.child ++ flat h ss := by
  simp [flat]

@[simp] theorem flat_append (h : Nat) (a b : List (Slot α (Tree α h))) :
    flat h (a ++ b) = flat h a ++ flat h b := by
  simp [flat]

theorem mem_flat {h : Nat} {ss : List (Slot α (Tree α h))} {x : α} :
    x ∈ flat h ss ↔ ∃ s ∈ ss, x ∈ toList h s.child := by
  simp [flat, List.mem_flatMap]

variable [Key α]

/-- The structural invariant of a node of height `h`. -/
def WF (P : Params) : (h : Nat) → Tree α h → Prop
  | 0, t => List.length (α := α) t ≤ P.B ∧ Sorted (toList 0 t)
  | h + 1, t =>
    List.length (α := Slot α (Tree α h)) t ≤ P.B ∧ Sorted (toList (h + 1) t) ∧
      ∀ s, List.Mem s (t : List (Slot α (Tree α h))) →
        WF P h s.child ∧ (toList h s.child).getLast? = some s.anchor ∧
          s.size = (toList h s.child).length

/-- A slot is good if its child is well-formed and non-empty, its anchor is the
child's greatest key and its size is the child's number of keys. -/
def Good (P : Params) (h : Nat) (s : Slot α (Tree α h)) : Prop :=
  WF P h s.child ∧ (toList h s.child).getLast? = some s.anchor ∧ s.size = (toList h s.child).length

theorem wf_zero {P : Params} {l : List α} : WF P 0 (l : Tree α 0) ↔ l.length ≤ P.B ∧ Sorted l :=
  Iff.rfl

theorem wf_succ {P : Params} {h : Nat} {ss : List (Slot α (Tree α h))} :
    WF P (h + 1) (ss : Tree α (h + 1)) ↔
      ss.length ≤ P.B ∧ Sorted (flat h ss) ∧ ∀ s ∈ ss, Good P h s :=
  Iff.rfl

theorem WF.sorted {P : Params} : ∀ {h : Nat} {t : Tree α h}, WF P h t → Sorted (toList h t)
  | 0, _, hw => hw.2
  | _ + 1, _, hw => hw.2.1

theorem Good.ne_nil {P : Params} {h : Nat} {s : Slot α (Tree α h)} (hg : Good P h s) :
    toList h s.child ≠ [] := by
  intro e
  have := hg.2.1
  rw [e] at this
  simp at this

theorem Good.anchor_mem {P : Params} {h : Nat} {s : Slot α (Tree α h)} (hg : Good P h s) :
    s.anchor ∈ toList h s.child :=
  List.mem_of_getLast? hg.2.1

/-- Every key of a good slot is at most its anchor. -/
theorem Good.le_anchor {P : Params} {h : Nat} {s : Slot α (Tree α h)} (hg : Good P h s) {x : α}
    (hx : x ∈ toList h s.child) : x = s.anchor ∨ x ≺ s.anchor :=
  hg.1.sorted.le_getLast hg.2.1 hx

theorem flat_ne_nil {P : Params} {h : Nat} {ss : List (Slot α (Tree α h))} (hne : ss ≠ [])
    (hg : ∀ s ∈ ss, Good P h s) : flat h ss ≠ [] := by
  obtain ⟨s, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  intro e
  rw [flat_cons, List.append_eq_nil_iff] at e
  exact (hg s (by simp)).ne_nil e.1

/-- The stored sizes add up to the number of keys. -/
theorem sum_sizes {P : Params} {h : Nat} {ss : List (Slot α (Tree α h))} (hg : ∀ s ∈ ss, Good P h s) :
    (ss.map (·.size)).sum = (flat h ss).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [flat_cons, List.length_append, List.map_cons, List.sum_cons, (hg s (by simp)).2.2,
      ih (fun s' hs' => hg s' (by simp [hs']))]

/-- `size` reads the number of keys off the node. -/
theorem size_eq {P : Params} : ∀ {h : Nat} {t : Tree α h}, WF P h t → size h t = (toList h t).length
  | 0, _, _ => rfl
  | _ + 1, _, hw => sum_sizes hw.2.2

/-- `maxKey` reads the greatest key off the node. -/
theorem maxKey_eq {P : Params} :
    ∀ {h : Nat} {t : Tree α h}, WF P h t → maxKey h t = (toList h t).getLast?
  | 0, _, _ => rfl
  | h + 1, t, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    have hg : ∀ s ∈ ss, Good P h s := (wf_succ.mp hw).2.2
    show (ss.getLast?).map (·.anchor) = (flat h ss).getLast?
    cases hl : ss.getLast? with
    | none =>
      have : ss = [] := List.getLast?_eq_none_iff.mp hl
      simp [this]
    | some s =>
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
      have hs : Good P h s := hg s (by rw [hys]; simp)
      rw [hys, flat_append, flat_cons, flat_nil, List.append_nil, List.getLast?_append, hs.2.1]
      rfl

/-- The slot built for a well-formed, non-empty child is good. -/
theorem mkSlot_good [Inhabited α] {P : Params} {h : Nat} {c : Tree α h} (hw : WF P h c)
    (hne : toList h c ≠ []) : Good P h (mkSlot h c) := by
  refine ⟨hw, ?_, size_eq hw⟩
  show (toList h c).getLast? = some ((maxKey h c).getD default)
  rw [maxKey_eq hw]
  cases hl : (toList h c).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
  | some m => rfl

/-- A node is empty iff it stores no key. -/
theorem nodeLen_eq_zero_iff {P : Params} :
    ∀ {h : Nat} {t : Tree α h}, WF P h t → (nodeLen h t = 0 ↔ toList h t = [])
  | 0, _, _ => List.length_eq_zero_iff
  | h + 1, t, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    have hg : ∀ s ∈ ss, Good P h s := (wf_succ.mp hw).2.2
    show ss.length = 0 ↔ flat h ss = []
    constructor
    · intro h0
      have : ss = [] := List.length_eq_zero_iff.mp h0
      simp [this]
    · intro hf
      cases ss with
      | nil => rfl
      | cons s rest => exact absurd hf (flat_ne_nil (by simp) hg)

omit [Key α] in
theorem toList_append : ∀ (h : Nat) (a b : Tree α h),
    toList h (append h a b) = toList h a ++ toList h b
  | 0, _, _ => rfl
  | h + 1, a, b => flat_append h a b

omit [Key α] in
theorem nodeLen_append : ∀ (h : Nat) (a b : Tree α h),
    nodeLen h (append h a b) = nodeLen h a + nodeLen h b
  | 0, a, b => List.length_append (as := (a : List α)) (bs := (b : List α))
  | h + 1, a, b =>
    List.length_append (as := (a : List (Slot α (Tree α h)))) (bs := (b : List (Slot α (Tree α h))))

/-- Concatenating two well-formed siblings gives a well-formed node, provided
the result is small enough and the keys stay sorted. -/
theorem append_wf {P : Params} :
    ∀ {h : Nat} {a b : Tree α h}, WF P h a → WF P h b → nodeLen h a + nodeLen h b ≤ P.B →
      Sorted (toList h a ++ toList h b) → WF P h (append h a b)
  | 0, a, b, _, _, hlen, hs => by
    have h1 : nodeLen 0 (append 0 a b) ≤ P.B := by rw [nodeLen_append]; exact hlen
    have h2 : Sorted (toList 0 (append 0 a b)) := by rw [toList_append]; exact hs
    exact ⟨h1, h2⟩
  | h + 1, a, b, ha, hb, hlen, hs => by
    have h1 : nodeLen (h + 1) (append (h + 1) a b) ≤ P.B := by rw [nodeLen_append]; exact hlen
    have h2 : Sorted (toList (h + 1) (append (h + 1) a b)) := by rw [toList_append]; exact hs
    refine ⟨h1, h2, ?_⟩
    intro s hsm
    rcases (@List.mem_append (Slot α (Tree α h)) s a b).mp hsm with h3 | h3
    · exact ha.2.2 s h3
    · exact hb.2.2 s h3

/-! ## Routing -/

section Routing

variable {P : Params} {h : Nat} {ss : List (Slot α (Tree α h))}

/-- Every key in the children before the anchor lower bound is below `k`. -/
theorem lt_of_mem_flat_take (hg : ∀ s ∈ ss, Good P h s) (k : α) {i : Nat}
    (hi : i ≤ lb (anchors ss) k) : ∀ x ∈ flat h (ss.take i), x ≺ k := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_flat.mp hx
  have hs' : s ∈ ss.take (lb (anchors ss) k) := (List.take_prefix_take_left hi).subset hs
  have hsg : Good P h s := hg s (List.mem_of_mem_take hs)
  have hak : s.anchor ≺ k := by
    apply lt_of_mem_take_lb (anchors ss) k
    show s.anchor ∈ (ss.map (·.anchor)).take _
    rw [← List.map_take]
    exact List.mem_map_of_mem hs'
  rcases hsg.le_anchor hxs with rfl | hlt
  · exact hak
  · exact Key.lt_trans hlt hak

/-- The child at the anchor lower bound contains a key that is not below `k`
(namely its anchor). -/
theorem exists_not_lt_of_route (hg : ∀ s ∈ ss, Good P h s) (k : α) {s : Slot α (Tree α h)}
    (hs : ss[lb (anchors ss) k]? = some s) : ∃ x ∈ toList h s.child, ¬ x ≺ k := by
  have hsg : Good P h s := hg s (List.mem_of_getElem? hs)
  refine ⟨s.anchor, hsg.anchor_mem, ?_⟩
  apply not_lt_of_getElem?_lb (anchors ss) k
  show (ss.map (·.anchor))[_]? = some s.anchor
  rw [List.getElem?_map, hs]; rfl

/-- If there is no child at the anchor lower bound, all keys are below `k`. -/
theorem all_lt_of_route_none (hg : ∀ s ∈ ss, Good P h s) (k : α)
    (hs : ss[lb (anchors ss) k]? = none) : ∀ x ∈ flat h ss, x ≺ k := by
  have hlen : ss.length ≤ lb (anchors ss) k := List.getElem?_eq_none_iff.mp hs
  have := lt_of_mem_flat_take hg k (Nat.le_refl _)
  rwa [List.take_of_length_le hlen] at this

omit [Key α] in
/-- Splitting an inner node around child `i`. -/
theorem split_at {i : Nat} {s : Slot α (Tree α h)} (hs : ss[i]? = some s) :
    ss = ss.take i ++ s :: ss.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

omit [Key α] in
theorem flat_split_at {i : Nat} {s : Slot α (Tree α h)} (hs : ss[i]? = some s) :
    flat h ss = flat h (ss.take i) ++ (toList h s.child ++ flat h (ss.drop (i + 1))) := by
  conv => lhs; rw [split_at hs]
  rw [flat_append, flat_cons]

/-- With the anchor lower bound pointing at child `s`, a key can only be in
that child. -/
theorem mem_flat_iff_of_route (hsorted : Sorted (flat h ss)) (hg : ∀ s ∈ ss, Good P h s) (k : α)
    {s : Slot α (Tree α h)} (hs : ss[lb (anchors ss) k]? = some s) :
    k ∈ flat h ss ↔ k ∈ toList h s.child := by
  have hA := lt_of_mem_flat_take hg k (Nat.le_refl (lb (anchors ss) k))
  obtain ⟨x, hxC, hxk⟩ := exists_not_lt_of_route hg k hs
  rw [flat_split_at hs] at hsorted ⊢
  simp only [List.mem_append]
  constructor
  · rintro (hk | hk | hk)
    · exact absurd (hA k hk) (Key.lt_irrefl k)
    · exact hk
    · exact absurd (hsorted.of_append_right.lt_of_append hxC hk) hxk
  · exact fun hk => Or.inr (Or.inl hk)

end Routing

end FbTree
