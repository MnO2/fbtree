import FbTree.Basic

/-!
# Correctness of the read-only operations

On a well-formed tree, `member`, `rank` and `get?` agree with the
corresponding operations on the sorted list of keys.
-/

namespace FbTree

open Tree

variable {α : Type} [Key α] {P : Params}

/-- **Lookup is correct**: `member` decides membership in the key list. -/
theorem member_iff : ∀ (h : Nat) (t : Tree α h) (k : α), WF P h t →
    (member h t k = true ↔ k ∈ toList h t)
  | 0, t, k, hw => by
    revert hw; revert t
    intro (l : List α) hw
    show decide (l[lb l k]? = some k) = true ↔ k ∈ l
    rw [decide_eq_true_eq]
    exact (wf_zero.mp hw).2.getElem?_lb_iff_mem k
  | h + 1, t, k, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    obtain ⟨_, hsorted, hg⟩ := wf_succ.mp hw
    show (match ss[lb (anchors ss) k]? with
      | none => false
      | some s => member h s.child k) = true ↔ k ∈ flat h ss
    cases hs : ss[lb (anchors ss) k]? with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hk
      exact Key.lt_irrefl k (all_lt_of_route_none hg k hs k hk)
    | some s =>
      simp only
      rw [member_iff h s.child k (hg s (List.mem_of_getElem? hs)).1,
        mem_flat_iff_of_route hsorted hg k hs]

/-- **Rank is correct**: `rank` is the lower bound in the key list. -/
theorem rank_eq : ∀ (h : Nat) (t : Tree α h) (k : α), WF P h t → rank h t k = lb (toList h t) k
  | 0, _, _, _ => rfl
  | h + 1, t, k, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    obtain ⟨_, _, hg⟩ := wf_succ.mp hw
    show ((ss.take (lb (anchors ss) k)).map (·.size)).sum +
      (match ss[lb (anchors ss) k]? with
        | none => 0
        | some s => rank h s.child k) = lb (flat h ss) k
    have hA := lt_of_mem_flat_take hg k (Nat.le_refl (lb (anchors ss) k))
    rw [sum_sizes (P := P) (fun s hs => hg s (List.mem_of_mem_take hs))]
    cases hs : ss[lb (anchors ss) k]? with
    | none =>
      simp only [Nat.add_zero]
      have hlen : ss.length ≤ lb (anchors ss) k := List.getElem?_eq_none_iff.mp hs
      rw [List.take_of_length_le hlen] at hA ⊢
      exact (lb_eq_length_of_all_lt hA).symm
    | some s =>
      simp only
      rw [rank_eq h s.child k (hg s (List.mem_of_getElem? hs)).1, flat_split_at hs,
        lb_append_left hA, lb_append_right (exists_not_lt_of_route hg k hs)]

/-- `findRank` locates the child holding rank `r`. -/
theorem findRank_spec {h : Nat} : ∀ (ss : List (Slot α (Tree α h))) (r : Nat),
    (∀ s ∈ ss, Good P h s) →
      (findRank ss r = none → (flat h ss)[r]? = none) ∧
      (∀ s r', findRank ss r = some (s, r') →
        s ∈ ss ∧ (flat h ss)[r]? = (toList h s.child)[r']?)
  | [], r, _ => by simp [findRank]
  | s :: ss, r, hg => by
    have hsz : s.size = (toList h s.child).length := (hg s (by simp)).2.2
    have ih := findRank_spec ss (r - s.size) (fun s' hs' => hg s' (by simp [hs']))
    unfold findRank
    by_cases hr : r < s.size
    · simp only [hr, ite_true, reduceCtorEq, false_imp_iff, Option.some.injEq, Prod.mk.injEq,
        and_imp, true_and]
      rintro s' r' rfl rfl
      refine ⟨by simp, ?_⟩
      rw [flat_cons, List.getElem?_append_left (by omega)]
    · simp only [hr, ite_false]
      have hget : (flat h (s :: ss))[r]? = (flat h ss)[r - s.size]? := by
        rw [flat_cons, List.getElem?_append_right (by omega), hsz]
      refine ⟨fun hn => hget ▸ ih.1 hn, ?_⟩
      intro s' r' hf
      obtain ⟨h1, h2⟩ := ih.2 s' r' hf
      exact ⟨by simp [h1], hget ▸ h2⟩

/-- **Select is correct**: `get?` indexes the key list. -/
theorem get?_eq : ∀ (h : Nat) (t : Tree α h) (r : Nat), WF P h t → get? h t r = (toList h t)[r]?
  | 0, _, _, _ => rfl
  | h + 1, t, r, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    obtain ⟨_, _, hg⟩ := wf_succ.mp hw
    show (match findRank ss r with
      | none => none
      | some (s, r') => get? h s.child r') = (flat h ss)[r]?
    obtain ⟨hnone, hsome⟩ := findRank_spec ss r hg
    cases hf : findRank ss r with
    | none => exact (hnone hf).symm
    | some p =>
      obtain ⟨s, r'⟩ := p
      obtain ⟨hmem, hget⟩ := hsome s r' hf
      simp only
      rw [get?_eq h s.child r' (hg s hmem).1, hget]

end FbTree
