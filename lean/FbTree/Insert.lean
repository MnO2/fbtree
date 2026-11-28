import FbTree.Basic

/-!
# Correctness of insertion

`insert_spec`: on a well-formed node, `insert` either reports that the key is
present, or returns one or two well-formed, non-empty nodes whose keys are
exactly `ins` of the old keys.
-/

namespace FbTree

open Tree

variable {α : Type} [Key α] {P : Params}

theorem splitPoint_bounds (f b : Bool) {n : Nat} (hn : 1 ≤ n) :
    1 ≤ splitPoint f b n ∧ splitPoint f b n ≤ n := by
  unfold splitPoint
  split
  · omega
  · split <;> omega

/-- Both halves of a split are non-empty and fit in a node. -/
theorem split_lengths {β : Type} {l : List β} {B sp : Nat} (hl : l.length = B + 1) (h1 : 1 ≤ sp)
    (h2 : sp ≤ B) :
    (l.take sp).length ≤ B ∧ (l.drop sp).length ≤ B ∧ l.take sp ≠ [] ∧ l.drop sp ≠ [] := by
  have ht : (l.take sp).length = sp := by rw [List.length_take]; omega
  have hd : (l.drop sp).length = B + 1 - sp := by rw [List.length_drop]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro e; rw [e] at ht; simp at ht; omega
  · intro e; rw [e] at hd; simp at hd; omega

/-- Insertion into a leaf is correct. -/
theorem insertLeaf_spec (hP : P.Valid) {l : List α} (k : α) (first last : Bool)
    (hw : WF P 0 (l : Tree α 0)) :
    (insertLeaf P l k first last = none → k ∈ l) ∧
    (∀ cs, insertLeaf P l k first last = some cs →
      cs.flatMap id = ins l k ∧ (∀ c ∈ cs, WF P 0 (c : Tree α 0) ∧ c ≠ []) ∧
        (cs.length = 1 ∨ cs.length = 2)) := by
  obtain ⟨hlen, hsorted⟩ := wf_zero.mp hw
  unfold insertLeaf
  by_cases hhit : l[lb l k]? = some k
  · simp only [hhit, ite_true, true_imp_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
    exact (hsorted.getElem?_lb_iff_mem k).mp hhit
  · have hl' : l.take (lb l k) ++ k :: l.drop (lb l k) = ins l k := (ins_of_not_hit hhit).symm
    have hlen' : (ins l k).length = l.length + 1 := by
      have := lb_le_length l k
      rw [← hl']; simp; omega
    have hs' : Sorted (ins l k) := sorted_ins hsorted k
    simp only [hhit, ite_false, hl']
    by_cases hfit : (ins l k).length ≤ P.B
    · simp only [hfit, ite_true, reduceCtorEq, false_imp_iff, Option.some.injEq, true_and]
      rintro cs rfl
      refine ⟨by simp, ?_, Or.inl rfl⟩
      intro c hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨wf_zero.mpr ⟨hfit, hs'⟩, ?_⟩
      intro e; rw [e] at hlen'; simp at hlen'
    · simp only [hfit, ite_false, reduceCtorEq, false_imp_iff, Option.some.injEq, true_and]
      rintro cs rfl
      have hB : l.length = P.B := by omega
      obtain ⟨hs1, hs2⟩ := splitPoint_bounds (first && lb l k == 0) (last && lb l k == l.length)
        (n := l.length) (by have := hP.two_le; omega)
      obtain ⟨h1, h2, h3, h4⟩ := split_lengths (l := ins l k) (B := P.B) (by omega) hs1 (by omega)
      refine ⟨by simp, ?_, Or.inr rfl⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨wf_zero.mpr ⟨h1, hs'.sublist (List.take_sublist _ _)⟩, h3⟩
      · exact ⟨wf_zero.mpr ⟨h2, hs'.sublist (List.drop_sublist _ _)⟩, h4⟩

variable [Inhabited α]

omit [Key α] in
theorem flat_map_mkSlot (h : Nat) (cs : List (Tree α h)) :
    flat h (cs.map (mkSlot h)) = cs.flatMap (toList h) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, flat_cons, ih, List.flatMap_cons]; rfl

/-- Replacing a child by the result of an insertion, and splitting on
overflow, is correct. -/
theorem absorb_spec {h : Nat} {ss : List (Slot α (Tree α h))} {i : Nat}
    (hi : i < ss.length) (hlen : ss.length ≤ P.B) (hg : ∀ s ∈ ss, Good P h s)
    {cs : List (Tree α h)} (hcs : ∀ c ∈ cs, WF P h c ∧ toList h c ≠ [])
    (hcl : cs.length = 1 ∨ cs.length = 2)
    (hsorted : Sorted (flat h (ss.take i) ++ (cs.flatMap (toList h) ++ flat h (ss.drop (i + 1)))))
    (f b : Bool) :
    (absorb P h ss i cs f b).flatMap (flat h) =
        flat h (ss.take i) ++ (cs.flatMap (toList h) ++ flat h (ss.drop (i + 1))) ∧
      (∀ n ∈ absorb P h ss i cs f b, WF P (h + 1) (n : Tree α (h + 1)) ∧ flat h n ≠ []) ∧
      ((absorb P h ss i cs f b).length = 1 ∨ (absorb P h ss i cs f b).length = 2) := by
  -- the node after the replacement, before any split
  let ss' := ss.take i ++ cs.map (mkSlot h) ++ ss.drop (i + 1)
  have hflat : flat h ss' =
      flat h (ss.take i) ++ (cs.flatMap (toList h) ++ flat h (ss.drop (i + 1))) := by
    show flat h (ss.take i ++ cs.map (mkSlot h) ++ ss.drop (i + 1)) = _
    rw [flat_append, flat_append, flat_map_mkSlot, List.append_assoc]
  have hgood : ∀ s ∈ ss', Good P h s := by
    intro s hs
    have hs' : s ∈ ss.take i ++ cs.map (mkSlot h) ++ ss.drop (i + 1) := hs
    simp only [List.mem_append, List.mem_map] at hs'
    rcases hs' with (hs' | ⟨c, hc, rfl⟩) | hs'
    · exact hg s (List.mem_of_mem_take hs')
    · exact mkSlot_good (hcs c hc).1 (hcs c hc).2
    · exact hg s (List.mem_of_mem_drop hs')
  have hlen' : ss'.length = ss.length - 1 + cs.length := by
    show (ss.take i ++ cs.map (mkSlot h) ++ ss.drop (i + 1)).length = _
    simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
    omega
  have hsorted' : Sorted (flat h ss') := hflat ▸ hsorted
  have hcsne : cs ≠ [] := by
    intro e; rw [e] at hcl; simp at hcl
  have hne' : ss' ≠ [] := by
    intro e
    have : ss'.length = 0 := by rw [e]; rfl
    have : 0 < cs.length := List.length_pos_iff.mpr hcsne
    omega
  have hunfold : absorb P h ss i cs f b =
      if ss'.length ≤ P.B then [ss']
      else [ss'.take (splitPoint f b ss.length), ss'.drop (splitPoint f b ss.length)] := rfl
  rw [hunfold]
  by_cases hfit : ss'.length ≤ P.B
  · simp only [hfit, ite_true]
    refine ⟨by simp [hflat], ?_, Or.inl rfl⟩
    intro n hn
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨wf_succ.mpr ⟨hfit, hsorted', hgood⟩, flat_ne_nil hne' hgood⟩
  · simp only [hfit, ite_false]
    have hB : ss.length = P.B := by omega
    obtain ⟨hs1, hs2⟩ := splitPoint_bounds f b (n := ss.length) (by omega)
    obtain ⟨h1, h2, h3, h4⟩ :=
      split_lengths (l := ss') (B := P.B) (sp := splitPoint f b ss.length) (by omega) hs1 (by omega)
    have hcat : flat h (ss'.take (splitPoint f b ss.length)) ++
        flat h (ss'.drop (splitPoint f b ss.length)) = flat h ss' := by
      rw [← flat_append, List.take_append_drop]
    refine ⟨by simp [hcat, hflat], ?_, Or.inr rfl⟩
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    have hsplit : Sorted (flat h (ss'.take (splitPoint f b ss.length)) ++
        flat h (ss'.drop (splitPoint f b ss.length))) := hcat ▸ hsorted'
    rcases hn with rfl | rfl
    · have hg1 : ∀ s ∈ ss'.take (splitPoint f b ss.length), Good P h s :=
        fun s hs => hgood s (List.mem_of_mem_take hs)
      exact ⟨wf_succ.mpr ⟨h1, hsplit.of_append_left, hg1⟩, flat_ne_nil h3 hg1⟩
    · have hg2 : ∀ s ∈ ss'.drop (splitPoint f b ss.length), Good P h s :=
        fun s hs => hgood s (List.mem_of_mem_drop hs)
      exact ⟨wf_succ.mpr ⟨h2, hsplit.of_append_right, hg2⟩, flat_ne_nil h4 hg2⟩

omit [Inhabited α] in
/-- Inserting below the routed child inserts into the whole key list. -/
theorem ins_flat_route {h : Nat} {ss : List (Slot α (Tree α h))} (hg : ∀ s ∈ ss, Good P h s) (k : α)
    {s : Slot α (Tree α h)} (hs : ss[route ss k]? = some s) :
    ins (flat h ss) k =
      flat h (ss.take (route ss k)) ++
        (ins (toList h s.child) k ++ flat h (ss.drop (route ss k + 1))) := by
  have hlt : route ss k < ss.length := (List.getElem?_eq_some_iff.mp hs).1
  by_cases hj : lb (anchors ss) k < ss.length
  · have hr : route ss k = lb (anchors ss) k := by simp [route, hj]
    rw [hr] at hs ⊢
    rw [flat_split_at hs, ins_append_left (lt_of_mem_flat_take hg k (Nat.le_refl _)),
      ins_append_right (exists_not_lt_of_route hg k hs)]
  · have hr : route ss k = ss.length - 1 := by simp [route, hj]
    have hall : ∀ x ∈ flat h ss, x ≺ k := by
      have := lt_of_mem_flat_take hg k (Nat.le_refl (lb (anchors ss) k))
      rwa [List.take_of_length_le (by omega)] at this
    have hdrop : ss.drop (route ss k + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    have hsplit := flat_split_at hs
    rw [hdrop, flat_nil, List.append_nil] at hsplit ⊢
    have hA : ∀ x ∈ flat h (ss.take (route ss k)), x ≺ k := by
      intro x hx
      apply hall
      rw [hsplit]; exact List.mem_append_left _ hx
    rw [hsplit, ins_append_left hA]

/-- **Insertion is correct.** -/
theorem insert_spec (hP : P.Valid) : ∀ (h : Nat) (t : Tree α h) (k : α) (first last : Bool),
    WF P h t → (0 < h → toList h t ≠ []) →
      (insert P h t k first last = none → k ∈ toList h t) ∧
      (∀ cs, insert P h t k first last = some cs →
        cs.flatMap (toList h) = ins (toList h t) k ∧ (∀ c ∈ cs, WF P h c ∧ toList h c ≠ []) ∧
          (cs.length = 1 ∨ cs.length = 2))
  | 0, t, k, first, last, hw, _ => insertLeaf_spec hP k first last hw
  | h + 1, t, k, first, last, hw, hne => by
    revert hw hne; revert t
    intro (ss : List (Slot α (Tree α h))) hw hne
    obtain ⟨hlen, hsorted, hg⟩ := wf_succ.mp hw
    have hne' : ss ≠ [] := by
      rintro rfl
      exact hne (by omega) rfl
    have hpos : 0 < ss.length := List.length_pos_iff.mpr hne'
    have hri : route ss k < ss.length := by
      unfold route
      simp only
      split <;> omega
    have hs : ss[route ss k]? = some ss[route ss k] := List.getElem?_eq_getElem hri
    have hsg : Good P h ss[route ss k] := hg _ (List.getElem_mem hri)
    have hins := ins_flat_route hg k hs
    have ih := insert_spec hP h ss[route ss k].child k (first && route ss k == 0)
      (last && route ss k + 1 == ss.length) hsg.1 (fun _ => hsg.ne_nil)
    have hdef : insert P (h + 1) (ss : Tree α (h + 1)) k first last =
        match insert P h ss[route ss k].child k (first && route ss k == 0)
          (last && route ss k + 1 == ss.length) with
        | none => none
        | some cs => some (absorb P h ss (route ss k) cs (first && route ss k == 0)
            (last && route ss k + 1 == ss.length)) := by
      show (match ss[route ss k]? with
        | none => none
        | some s =>
          match insert P h s.child k (first && route ss k == 0)
            (last && route ss k + 1 == ss.length) with
          | none => none
          | some cs => some (absorb P h ss (route ss k) cs (first && route ss k == 0)
              (last && route ss k + 1 == ss.length))) = _
      rw [hs]
      dsimp only
      cases insert P h ss[route ss k].child k (first && route ss k == 0)
        (last && route ss k + 1 == ss.length) <;> rfl
    rw [hdef]
    show (_ = none → k ∈ flat h ss) ∧ (∀ cs : List (List (Slot α (Tree α h))), _ = some cs →
      cs.flatMap (flat h) = ins (flat h ss) k ∧ _ ∧ _)
    cases hi : insert P h ss[route ss k].child k (first && route ss k == 0)
      (last && route ss k + 1 == ss.length) with
    | none =>
      refine ⟨fun _ => ?_, fun ns hns => (by cases hns)⟩
      rw [flat_split_at hs]
      exact List.mem_append_right _ (List.mem_append_left _ (ih.1 hi))
    | some cs =>
      obtain ⟨h1, h2, h3⟩ := ih.2 cs hi
      refine ⟨fun hc => (by cases hc), fun ns hns => ?_⟩
      obtain rfl := Option.some.inj hns
      rw [hins, ← h1]
      refine absorb_spec hri hlen hg h2 h3 ?_ _ _
      rw [h1, ← hins]
      exact sorted_ins hsorted k

end FbTree
