/-!
# Sorted lists as the specification

The abstract state of an fbtree is a strictly sorted list of keys. This file
defines the four specification-level operations on such lists

* `lb l k`   – lower bound: how many leading elements are `< k`,
* `hit l k`  – is `k` the element at the lower bound,
* `ins l k`  – insert `k` unless present,
* `del l k`  – delete `k` if present,

and proves the facts the tree proofs need. Each operation comes with a pair of
"locality" lemmas describing how it distributes over `a ++ b`; these are what
justify descending into a single child of an inner node.
-/

namespace FbTree

/-- A decidable strict total order. Keys of the tree are of such a type.

The relation is a field of its own (written `a ≺ b`) rather than an `LT`
instance, so that instantiating it for `List UInt8` cannot be confused with
the lexicographic order that Lean's core library already puts on lists. -/
class Key (α : Type) where
  /-- The strict order on keys, written `a ≺ b`. -/
  lt : α → α → Prop
  lt_irrefl : ∀ a : α, ¬ lt a a
  lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c
  lt_total : ∀ a b : α, lt a b ∨ a = b ∨ lt b a
  decLt : ∀ a b : α, Decidable (lt a b)
  decEq : DecidableEq α

attribute [instance_reducible, instance] Key.decLt Key.decEq

@[inherit_doc] scoped infix:50 " ≺ " => Key.lt

variable {α : Type} [Key α]

theorem Key.lt_asymm {a b : α} (h : a ≺ b) : ¬ b ≺ a :=
  fun h' => Key.lt_irrefl a (Key.lt_trans h h')

theorem Key.ne_of_lt {a b : α} (h : a ≺ b) : a ≠ b :=
  fun e => Key.lt_irrefl a (e ▸ h)

/-- `¬ b ≺ k` and `b ≺ c` give `¬ c ≺ k`. -/
theorem Key.not_lt_of_not_lt_of_lt {k b c : α} (h₁ : ¬ b ≺ k) (h₂ : b ≺ c) : ¬ c ≺ k :=
  fun h => h₁ (Key.lt_trans h₂ h)

/-- Strictly increasing lists. -/
abbrev Sorted (l : List α) : Prop := l.Pairwise (· ≺ ·)

/-! ## Lower bound -/

/-- Number of leading elements of `l` that are `≺ k`. On a sorted list this is
the rank of `k`. -/
def lb : List α → α → Nat
  | [], _ => 0
  | x :: xs, k => if x ≺ k then lb xs k + 1 else 0

@[simp] theorem lb_nil (k : α) : lb ([] : List α) k = 0 := rfl

theorem lb_cons (x : α) (xs : List α) (k : α) :
    lb (x :: xs) k = if x ≺ k then lb xs k + 1 else 0 := rfl

theorem lb_le_length (l : List α) (k : α) : lb l k ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [lb_cons]; split <;> simp <;> omega

/-- Everything before the lower bound is `≺ k`. -/
theorem lt_of_mem_take_lb (l : List α) (k : α) : ∀ x ∈ l.take (lb l k), x ≺ k := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rw [lb_cons] at hx
    split at hx
    · next hy =>
      simp only [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact ih x hx
    · simp at hx

/-- The element at the lower bound, if any, is not `≺ k`. -/
theorem not_lt_of_getElem?_lb (l : List α) (k : α) {x : α} (h : l[lb l k]? = some x) : ¬ x ≺ k := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [lb_cons] at h
    split at h
    · simpa using ih (by simpa using h)
    · next hy => simp at h; exact h ▸ hy

theorem lb_eq_length_of_all_lt {l : List α} {k : α} (h : ∀ x ∈ l, x ≺ k) : lb l k = l.length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≺ k := h y (by simp)
    rw [lb_cons, ite_eq_left hy, ih (fun x hx => h x (by simp [hx]))]; rfl

theorem lb_eq_zero_of_all_not_lt {l : List α} {k : α} (h : ∀ x ∈ l, ¬ x ≺ k) : lb l k = 0 := by
  cases l with
  | nil => rfl
  | cons y ys => rw [lb_cons, ite_eq_right (h y (by simp))]

/-- If the lower bound is the whole list, everything is `≺ k`. -/
theorem all_lt_of_lb_eq_length {l : List α} {k : α} (h : lb l k = l.length) : ∀ x ∈ l, x ≺ k := by
  intro x hx
  have := lt_of_mem_take_lb l k x
  rw [h, List.take_length] at this
  exact this hx

theorem lb_append_left {a : List α} {k : α} (h : ∀ x ∈ a, x ≺ k) (b : List α) :
    lb (a ++ b) k = a.length + lb b k := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    have hy : y ≺ k := h y (by simp)
    rw [List.cons_append, lb_cons, ite_eq_left hy, ih (fun x hx => h x (by simp [hx]))]
    simp; omega

theorem lb_append_right {a : List α} {k : α} (h : ∃ x ∈ a, ¬ x ≺ k) (b : List α) :
    lb (a ++ b) k = lb a k := by
  induction a with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.cons_append, lb_cons, lb_cons]
    split
    · next hy =>
      obtain ⟨x, hx, hxk⟩ := h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hy hxk
      · rw [ih ⟨x, hx, hxk⟩]
    · rfl

theorem lb_lt_length_of_exists {a : List α} {k : α} (h : ∃ x ∈ a, ¬ x ≺ k) : lb a k < a.length := by
  have hle := lb_le_length a k
  rcases Nat.lt_or_ge (lb a k) a.length with h' | h'
  · exact h'
  · obtain ⟨x, hx, hxk⟩ := h
    exact absurd (all_lt_of_lb_eq_length (by omega) x hx) hxk

/-! ## Facts about sorted lists -/

theorem Sorted.of_append_left {a b : List α} (h : Sorted (a ++ b)) : Sorted a :=
  (List.pairwise_append.mp h).1

theorem Sorted.of_append_right {a b : List α} (h : Sorted (a ++ b)) : Sorted b :=
  (List.pairwise_append.mp h).2.1

theorem Sorted.lt_of_append {a b : List α} (h : Sorted (a ++ b)) {x y : α} (hx : x ∈ a) (hy : y ∈ b) :
    x ≺ y :=
  (List.pairwise_append.mp h).2.2 x hx y hy

/-- In a sorted list every element is the last one or below it. -/
theorem Sorted.le_getLast {l : List α} (h : Sorted l) {m x : α} (hm : l.getLast? = some m)
    (hx : x ∈ l) : x = m ∨ x ≺ m := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp at hm hx
      exact Or.inl (hx.trans hm)
    | cons z zs =>
      have hm' : (z :: zs).getLast? = some m := by simpa [List.getLast?_cons_cons] using hm
      have hs : Sorted (z :: zs) := (List.pairwise_cons.mp h).2
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hmem : m ∈ z :: zs := List.mem_of_getLast? hm'
        exact Or.inr ((List.pairwise_cons.mp h).1 m hmem)
      · exact ih hs hm' (by simpa using hx)

/-- On a sorted list, `k` is a member iff it sits at its lower bound. -/
theorem Sorted.getElem?_lb_iff_mem {l : List α} (h : Sorted l) (k : α) :
    l[lb l k]? = some k ↔ k ∈ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hs : Sorted ys := (List.pairwise_cons.mp h).2
    have hlt : ∀ x ∈ ys, y ≺ x := (List.pairwise_cons.mp h).1
    rw [lb_cons]
    split
    · next hy =>
      simp only [List.getElem?_cons_succ, List.mem_cons]
      rw [ih hs]
      constructor
      · exact Or.inr
      · rintro (rfl | hk)
        · exact absurd hy (Key.lt_irrefl _)
        · exact hk
    · next hy =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.mem_cons]
      constructor
      · intro e; exact Or.inl e.symm
      · rintro (rfl | hk)
        · rfl
        · exact absurd (hlt k hk) hy

/-- On a sorted list the lower bound counts the elements `≺ k`. -/
theorem Sorted.lb_eq_countP {l : List α} (h : Sorted l) (k : α) :
    lb l k = l.countP (fun x => decide (x ≺ k)) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hs : Sorted ys := (List.pairwise_cons.mp h).2
    have hlt : ∀ x ∈ ys, y ≺ x := (List.pairwise_cons.mp h).1
    rw [lb_cons, List.countP_cons]
    split
    · next hy => simp [hy, ih hs]
    · next hy =>
      have : ys.countP (fun x => decide (x ≺ k)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simpa using Key.not_lt_of_not_lt_of_lt hy (hlt x hx)
      simp [hy, this]

/-! ## Insertion -/

/-- Insert `k` into a sorted list, unless it is already there. -/
def ins : List α → α → List α
  | [], k => [k]
  | x :: xs, k => if x ≺ k then x :: ins xs k else if x = k then x :: xs else k :: x :: xs

theorem ins_cons (x : α) (xs : List α) (k : α) :
    ins (x :: xs) k = if x ≺ k then x :: ins xs k else if x = k then x :: xs else k :: x :: xs := rfl

theorem mem_ins {l : List α} {k x : α} : x ∈ ins l k ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    rw [ins_cons]
    split
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
    · split
      · next hyk =>
        simp only [List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact Or.inl (h.trans hyk.symm)
          · exact h
      · simp

theorem sorted_ins {l : List α} (h : Sorted l) (k : α) : Sorted (ins l k) := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    have hs : Sorted ys := (List.pairwise_cons.mp h).2
    have hlt : ∀ x ∈ ys, y ≺ x := (List.pairwise_cons.mp h).1
    rw [ins_cons]
    split
    · next hy =>
      refine List.pairwise_cons.mpr ⟨?_, ih hs⟩
      intro x hx
      rcases mem_ins.mp hx with rfl | hx
      · exact hy
      · exact hlt x hx
    · next hy =>
      split
      · exact h
      · next hne =>
        have hky : k ≺ y := by
          rcases Key.lt_total y k with h1 | h1 | h1
          · exact absurd h1 hy
          · exact absurd h1 hne
          · exact h1
        refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hky
        · exact Key.lt_trans hky (hlt x hx)

/-- `ins` when the key is absent: splice at the lower bound. -/
theorem ins_of_not_hit {l : List α} {k : α} (h : l[lb l k]? ≠ some k) :
    ins l k = l.take (lb l k) ++ k :: l.drop (lb l k) := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    rw [lb_cons] at h ⊢
    rw [ins_cons]
    split
    · next hy =>
      rw [ite_eq_left hy] at h
      simp only [List.getElem?_cons_succ] at h
      simp [ih h]
    · next hy =>
      rw [ite_eq_right hy] at h
      simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq] at h
      simp [h]

/-- `ins` when the key is present: nothing changes. -/
theorem ins_of_hit {l : List α} {k : α} (h : l[lb l k]? = some k) : ins l k = l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [lb_cons] at h
    rw [ins_cons]
    split
    · next hy =>
      rw [ite_eq_left hy] at h
      simp only [List.getElem?_cons_succ] at h
      rw [ih h]
    · next hy =>
      rw [ite_eq_right hy] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp [h]

theorem ins_append_left {a : List α} {k : α} (h : ∀ x ∈ a, x ≺ k) (b : List α) :
    ins (a ++ b) k = a ++ ins b k := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≺ k := h y (by simp)
    rw [List.cons_append, ins_cons, ite_eq_left hy, ih (fun x hx => h x (by simp [hx]))]; rfl

theorem ins_append_right {a : List α} {k : α} (h : ∃ x ∈ a, ¬ x ≺ k) (b : List α) :
    ins (a ++ b) k = ins a k ++ b := by
  induction a with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.cons_append, ins_cons, ins_cons]
    split
    · next hy =>
      obtain ⟨x, hx, hxk⟩ := h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hy hxk
      · rw [ih ⟨x, hx, hxk⟩]; rfl
    · split <;> rfl

/-! ## Deletion -/

/-- Delete `k` from a sorted list, if it is there. -/
def del : List α → α → List α
  | [], _ => []
  | x :: xs, k => if x ≺ k then x :: del xs k else if x = k then xs else x :: xs

theorem del_cons (x : α) (xs : List α) (k : α) :
    del (x :: xs) k = if x ≺ k then x :: del xs k else if x = k then xs else x :: xs := rfl

theorem mem_of_mem_del {l : List α} {k x : α} (h : x ∈ del l k) : x ∈ l := by
  induction l with
  | nil => simp [del] at h
  | cons y ys ih =>
    rw [del_cons] at h
    split at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)
    · split at h
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem mem_del {l : List α} (h : Sorted l) {k x : α} : x ∈ del l k ↔ x ≠ k ∧ x ∈ l := by
  induction l with
  | nil => simp [del]
  | cons y ys ih =>
    have hs : Sorted ys := (List.pairwise_cons.mp h).2
    have hlt : ∀ x ∈ ys, y ≺ x := (List.pairwise_cons.mp h).1
    rw [del_cons]
    split
    · next hy =>
      simp only [List.mem_cons, ih hs]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Key.ne_of_lt hy, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
    · next hy =>
      split
      · next hyk =>
        subst hyk
        simp only [List.mem_cons]
        constructor
        · intro hx
          exact ⟨fun e => Key.lt_irrefl _ (e ▸ hlt x hx), Or.inr hx⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd h2 h1
          · exact h2
      · next hne =>
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact ⟨hne, Or.inl rfl⟩
          · refine ⟨?_, Or.inr hx⟩
            rintro rfl
            exact hy (hlt _ hx)
        · exact fun h => h.2

theorem del_sublist (l : List α) (k : α) : (del l k).Sublist l := by
  induction l with
  | nil => simp [del]
  | cons y ys ih =>
    rw [del_cons]
    split
    · exact ih.cons_cons y
    · split
      · exact List.sublist_cons_self y ys
      · exact List.Sublist.refl _

theorem sorted_del {l : List α} (h : Sorted l) (k : α) : Sorted (del l k) :=
  h.sublist (del_sublist l k)

theorem del_of_hit {l : List α} {k : α} (h : l[lb l k]? = some k) :
    del l k = l.eraseIdx (lb l k) := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [lb_cons] at h ⊢
    rw [del_cons]
    split
    · next hy =>
      rw [ite_eq_left hy] at h
      simp only [List.getElem?_cons_succ] at h
      simp [ih h]
    · next hy =>
      rw [ite_eq_right hy] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp [h]

theorem del_of_not_hit {l : List α} {k : α} (h : l[lb l k]? ≠ some k) : del l k = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [lb_cons] at h
    rw [del_cons]
    split
    · next hy =>
      rw [ite_eq_left hy] at h
      simp only [List.getElem?_cons_succ] at h
      rw [ih h]
    · next hy =>
      rw [ite_eq_right hy] at h
      simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq] at h
      simp [h]

theorem length_del_of_hit {l : List α} {k : α} (h : l[lb l k]? = some k) :
    (del l k).length + 1 = l.length := by
  have hlt : lb l k < l.length := by
    rcases Nat.lt_or_ge (lb l k) l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; simp at h
  rw [del_of_hit h, List.length_eraseIdx_of_lt hlt]; omega

theorem del_append_left {a : List α} {k : α} (h : ∀ x ∈ a, x ≺ k) (b : List α) :
    del (a ++ b) k = a ++ del b k := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≺ k := h y (by simp)
    rw [List.cons_append, del_cons, ite_eq_left hy, ih (fun x hx => h x (by simp [hx]))]; rfl

theorem del_append_right {a : List α} {k : α} (h : ∃ x ∈ a, ¬ x ≺ k) (b : List α) :
    del (a ++ b) k = del a k ++ b := by
  induction a with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.cons_append, del_cons, del_cons]
    split
    · next hy =>
      obtain ⟨x, hx, hxk⟩ := h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hy hxk
      · rw [ih ⟨x, hx, hxk⟩]; rfl
    · split <;> rfl

/-! ## Hits distribute over append -/

theorem getElem?_lb_append_left {a : List α} {k : α} (h : ∀ x ∈ a, x ≺ k) (b : List α) :
    (a ++ b)[lb (a ++ b) k]? = b[lb b k]? := by
  rw [lb_append_left h, List.getElem?_append_right (by omega)]
  congr 1; omega

theorem getElem?_lb_append_right {a : List α} {k : α} (h : ∃ x ∈ a, ¬ x ≺ k) (b : List α) :
    (a ++ b)[lb (a ++ b) k]? = a[lb a k]? := by
  rw [lb_append_right h, List.getElem?_append_left (lb_lt_length_of_exists h)]

end FbTree
