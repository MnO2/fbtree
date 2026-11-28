import FbTree.Basic

/-!
# Correctness of deletion

`delete_spec`: on a well-formed node, `delete` either reports that the key is
absent, or returns a well-formed node (possibly empty) whose keys are exactly
`del` of the old keys.

The work is in `fixup_spec`: after a child lost a key, dropping it, merging it
with a sibling or just refreshing its slot all preserve the key sequence and
the invariant.
-/

namespace FbTree

open Tree

variable {α : Type} [Key α] [Inhabited α] {P : Params}

section Fixup

variable {h : Nat} {ss : List (Slot α (Tree α h))} {i : Nat} {c : Tree α h}

/-- What every repair of an inner node has to establish: the keys are those of
the children before `i`, then those of `c`, then those of the children after
`i`; the node is not overfull; all slots are good. -/
def Repaired (P : Params) (h : Nat) (ss : List (Slot α (Tree α h))) (i : Nat) (c : Tree α h)
    (r : List (Slot α (Tree α h))) : Prop :=
  flat h r = flat h (ss.take i) ++ (toList h c ++ flat h (ss.drop (i + 1))) ∧
    r.length ≤ P.B ∧ ∀ s ∈ r, Good P h s

omit [Inhabited α] in
/-- Dropping an emptied child. -/
theorem repaired_drop (hi : i < ss.length) (hlen : ss.length ≤ P.B) (hg : ∀ s ∈ ss, Good P h s)
    (hc : toList h c = []) : Repaired P h ss i c (ss.take i ++ ss.drop (i + 1)) := by
  refine ⟨by rw [flat_append, hc, List.nil_append], ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hg s (List.mem_of_mem_take hs)
    · exact hg s (List.mem_of_mem_drop hs)

/-- Refreshing the slot of a non-empty child. -/
theorem repaired_refresh (hi : i < ss.length) (hlen : ss.length ≤ P.B)
    (hg : ∀ s ∈ ss, Good P h s) (hw : WF P h c) (hc : toList h c ≠ []) :
    Repaired P h ss i c (ss.take i ++ mkSlot h c :: ss.drop (i + 1)) := by
  refine ⟨by rw [flat_append, flat_cons]; rfl, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  · intro s hs
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs
    · exact hg s (List.mem_of_mem_take hs)
    · exact mkSlot_good hw hc
    · exact hg s (List.mem_of_mem_drop hs)

/-- Merging the child into its left sibling. -/
theorem repaired_mergeLeft (hP : P.Valid) (hi : i < ss.length) (hlen : ss.length ≤ P.B)
    (hg : ∀ s ∈ ss, Good P h s) (hw : WF P h c)
    (hsorted : Sorted (flat h (ss.take i) ++ (toList h c ++ flat h (ss.drop (i + 1)))))
    {r : List (Slot α (Tree α h))} (hr : mergeLeft? P h ss i c = some r) : Repaired P h ss i c r := by
  unfold mergeLeft? at hr
  by_cases hpos : 0 < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [hpos, ite_true, Nat.add_sub_cancel] at hr
    have hj : j < ss.length := by omega
    have hl : ss[j]? = some ss[j] := List.getElem?_eq_getElem hj
    rw [hl] at hr
    simp only at hr
    by_cases hfit : nodeLen h ss[j].child + nodeLen h c ≤ P.mergeMax
    · simp only [hfit, ite_true, Option.some.injEq] at hr
      subst hr
      have hlg : Good P h ss[j] := hg _ (List.getElem_mem hj)
      -- the children before `i` are those before `j`, then the left sibling
      have htake : flat h (ss.take (j + 1)) = flat h (ss.take j) ++ toList h ss[j].child := by
        rw [List.take_add_one, hl, flat_append]
        simp
      rw [htake] at hsorted
      have hmid : Sorted (toList h ss[j].child ++ toList h c) := by
        have h1 := hsorted.of_append_left.of_append_right
        have h2 : Sorted (toList h ss[j].child ++ (toList h c ++ flat h (ss.drop (j + 1 + 1)))) := by
          rw [List.append_assoc] at hsorted
          exact hsorted.of_append_right
        rw [← List.append_assoc] at h2
        exact h2.of_append_left
      have hwm : WF P h (append h ss[j].child c) :=
        append_wf hlg.1 hw (Nat.le_trans hfit hP.merge_le) hmid
      have hne : toList h (append h ss[j].child c) ≠ [] := by
        rw [toList_append]
        intro e
        exact hlg.ne_nil (List.append_eq_nil_iff.mp e).1
      refine ⟨?_, ?_, ?_⟩
      · rw [flat_append, flat_cons, htake]
        show _ ++ (toList h (append h ss[j].child c) ++ _) = _
        rw [toList_append]
        simp only [List.append_assoc]
      · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
      · intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hs | rfl | hs
        · exact hg s (List.mem_of_mem_take hs)
        · exact mkSlot_good hwm hne
        · exact hg s (List.mem_of_mem_drop hs)
    · simp [hfit] at hr
  · simp [hpos] at hr

/-- Merging the right sibling into the child. -/
theorem repaired_mergeRight (hP : P.Valid) (hlen : ss.length ≤ P.B)
    (hg : ∀ s ∈ ss, Good P h s) (hw : WF P h c) (hc : toList h c ≠ [])
    (hsorted : Sorted (flat h (ss.take i) ++ (toList h c ++ flat h (ss.drop (i + 1)))))
    {r : List (Slot α (Tree α h))} (hr : mergeRight? P h ss i c = some r) : Repaired P h ss i c r := by
  unfold mergeRight? at hr
  cases hn : ss[i + 1]? with
  | none => simp [hn] at hr
  | some rs =>
    rw [hn] at hr
    simp only at hr
    by_cases hfit : nodeLen h c + nodeLen h rs.child ≤ P.mergeMax
    · simp only [hfit, ite_true, Option.some.injEq] at hr
      subst hr
      obtain ⟨hi1, hrs⟩ := List.getElem?_eq_some_iff.mp hn
      have hrg : Good P h rs := hg _ (List.mem_of_getElem? hn)
      have hdrop : flat h (ss.drop (i + 1)) = toList h rs.child ++ flat h (ss.drop (i + 2)) := by
        rw [List.drop_eq_getElem_cons hi1, flat_cons, hrs]
      rw [hdrop] at hsorted
      have hmid : Sorted (toList h c ++ toList h rs.child) := by
        have h1 := hsorted.of_append_right
        rw [← List.append_assoc] at h1
        exact h1.of_append_left
      have hwm : WF P h (append h c rs.child) :=
        append_wf hw hrg.1 (Nat.le_trans hfit hP.merge_le) hmid
      have hne : toList h (append h c rs.child) ≠ [] := by
        rw [toList_append]
        intro e
        exact hc (List.append_eq_nil_iff.mp e).1
      refine ⟨?_, ?_, ?_⟩
      · rw [flat_append, flat_cons, hdrop]
        show _ ++ (toList h (append h c rs.child) ++ _) = _
        rw [toList_append]
        simp only [List.append_assoc]
      · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
      · intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hs | rfl | hs
        · exact hg s (List.mem_of_mem_take hs)
        · exact mkSlot_good hwm hne
        · exact hg s (List.mem_of_mem_drop hs)
    · simp [hfit] at hr

/-- **`fixup` is correct**, whichever of its branches is taken. -/
theorem fixup_spec (hP : P.Valid) (hi : i < ss.length) (hlen : ss.length ≤ P.B)
    (hg : ∀ s ∈ ss, Good P h s) (hw : WF P h c)
    (hsorted : Sorted (flat h (ss.take i) ++ (toList h c ++ flat h (ss.drop (i + 1))))) :
    Repaired P h ss i c (fixup P h ss i c) := by
  unfold fixup
  by_cases h0 : nodeLen h c = 0
  · simp only [h0, ite_true]
    exact repaired_drop hi hlen hg ((nodeLen_eq_zero_iff hw).mp h0)
  · have hc : toList h c ≠ [] := fun e => h0 ((nodeLen_eq_zero_iff hw).mpr e)
    simp only [h0, ite_false]
    by_cases hsmall : nodeLen h c < P.minFill
    · simp only [hsmall, ite_true]
      cases hl : mergeLeft? P h ss i c with
      | some r => exact repaired_mergeLeft hP hi hlen hg hw hsorted hl
      | none =>
        cases hr : mergeRight? P h ss i c with
        | some r => exact repaired_mergeRight hP hlen hg hw hc hsorted hr
        | none => exact repaired_refresh hi hlen hg hw hc
    · simp only [hsmall, ite_false]
      exact repaired_refresh hi hlen hg hw hc

end Fixup

omit [Inhabited α] in
/-- Deletion from a leaf is correct. -/
theorem deleteLeaf_spec {l : List α} (k : α) (hw : WF P 0 (l : Tree α 0)) :
    (deleteLeaf l k = none → k ∉ l) ∧
    (∀ c, deleteLeaf l k = some c → c = del l k ∧ WF P 0 (c : Tree α 0)) := by
  obtain ⟨hlen, hsorted⟩ := wf_zero.mp hw
  unfold deleteLeaf
  by_cases hhit : l[lb l k]? = some k
  · simp only [hhit, ite_true, reduceCtorEq, false_imp_iff, Option.some.injEq, true_and]
    rintro c rfl
    have hd := del_of_hit hhit
    refine ⟨hd.symm, wf_zero.mpr ⟨?_, hd ▸ sorted_del hsorted k⟩⟩
    have := length_del_of_hit hhit
    rw [← hd]; omega
  · simp only [hhit, ite_false, true_imp_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
    exact fun hk => hhit ((hsorted.getElem?_lb_iff_mem k).mpr hk)

/-- **Deletion is correct.** -/
theorem delete_spec (hP : P.Valid) : ∀ (h : Nat) (t : Tree α h) (k : α), WF P h t →
    (delete P h t k = none → k ∉ toList h t) ∧
    (∀ c, delete P h t k = some c → toList h c = del (toList h t) k ∧ WF P h c)
  | 0, t, k, hw => deleteLeaf_spec k hw
  | h + 1, t, k, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    obtain ⟨hlen, hsorted, hg⟩ := wf_succ.mp hw
    show (_ = none → k ∉ flat h ss) ∧ (∀ c : List (Slot α (Tree α h)), _ = some c →
      flat h c = del (flat h ss) k ∧ WF P (h + 1) (c : Tree α (h + 1)))
    cases hs : ss[lb (anchors ss) k]? with
    | none =>
      have hdef : delete P (h + 1) (ss : Tree α (h + 1)) k = none := by
        show (match ss[lb (anchors ss) k]? with
          | none => none
          | some s =>
            match delete P h s.child k with
            | none => none
            | some c => some (fixup P h ss (lb (anchors ss) k) c)) = none
        rw [hs]
      rw [hdef]
      refine ⟨fun _ hk => ?_, fun c hc => (by cases hc)⟩
      exact Key.lt_irrefl k (all_lt_of_route_none hg k hs k hk)
    | some s =>
      have hdef : delete P (h + 1) (ss : Tree α (h + 1)) k =
          match delete P h s.child k with
          | none => none
          | some c => some (fixup P h ss (lb (anchors ss) k) c) := by
        show (match ss[lb (anchors ss) k]? with
          | none => none
          | some s =>
            match delete P h s.child k with
            | none => none
            | some c => some (fixup P h ss (lb (anchors ss) k) c)) = _
        rw [hs]
        dsimp only
        cases delete P h s.child k <;> rfl
      rw [hdef]
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hs
      have hsg : Good P h s := hg s (List.mem_of_getElem? hs)
      have ih := delete_spec hP h s.child k hsg.1
      have hA := lt_of_mem_flat_take hg k (Nat.le_refl (lb (anchors ss) k))
      have hdel : del (flat h ss) k = flat h (ss.take (lb (anchors ss) k)) ++
          (del (toList h s.child) k ++ flat h (ss.drop (lb (anchors ss) k + 1))) := by
        rw [flat_split_at hs, del_append_left hA, del_append_right (exists_not_lt_of_route hg k hs)]
      cases hd : delete P h s.child k with
      | none =>
        refine ⟨fun _ hk => ?_, fun c hc => (by cases hc)⟩
        exact ih.1 hd ((mem_flat_iff_of_route hsorted hg k hs).mp hk)
      | some c =>
        obtain ⟨hc1, hc2⟩ := ih.2 c hd
        refine ⟨fun hn => (by cases hn), fun r hr => ?_⟩
        obtain rfl := Option.some.inj hr
        have hsorted' : Sorted (flat h (ss.take (lb (anchors ss) k)) ++
            (toList h c ++ flat h (ss.drop (lb (anchors ss) k + 1)))) := by
          rw [hc1, ← hdel]
          exact sorted_del hsorted k
        obtain ⟨hf, hl, hgood⟩ := fixup_spec hP hi hlen hg hc2 hsorted'
        have hflat : flat h (fixup P h ss (lb (anchors ss) k) c) = del (flat h ss) k := by
          rw [hf, hc1, hdel]
        exact ⟨hflat, wf_succ.mpr ⟨hl, hflat ▸ sorted_del hsorted k, hgood⟩⟩

end FbTree
