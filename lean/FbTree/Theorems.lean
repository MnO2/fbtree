import FbTree.Lookup
import FbTree.Insert
import FbTree.Delete

/-!
# Main theorems

The statements a user of the tree cares about, for whole trees (`Model`):

* the invariant `Model.WF` holds for the empty tree and is preserved by
  `insert` and `delete`;
* the keys are always strictly sorted;
* `insert` / `delete` act on the key list as set insertion / removal;
* `member`, `rank` and `get?` answer according to the key list.

`Model.run_spec` packages this for arbitrary operation sequences.
-/

namespace FbTree

open Tree

variable {α : Type} [Key α] [Inhabited α] {P : Params}

/-- The constants the Rust crate derives from a fanout `B ≥ 2` are valid. -/
theorem Params.ofFanout_valid {B : Nat} (hB : 2 ≤ B) : (Params.ofFanout B).Valid :=
  ⟨hB, Nat.sub_le _ _⟩

/-- The invariant of a whole tree: the root node is well-formed, and an inner
root is never empty (the empty tree is an empty leaf). -/
structure Model.WF (P : Params) (m : Model α) : Prop where
  /-- The root node is well-formed. -/
  wf : FbTree.WF P m.height m.root
  /-- An inner root holds at least one key. -/
  root : 0 < m.height → m.toList ≠ []

namespace Model

omit [Inhabited α] in
/-- The empty tree is well-formed. -/
theorem wf_empty : (empty : Model α).WF P :=
  ⟨wf_zero.mpr ⟨Nat.zero_le _, List.Pairwise.nil⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩

omit [Inhabited α] in
/-- The keys of a well-formed tree are strictly increasing. -/
theorem sorted {m : Model α} (hm : m.WF P) : Sorted m.toList := hm.wf.sorted

/-- Building the new root after an insertion is correct. -/
theorem ofNodes_spec (hP : P.Valid) {h : Nat} (m : Model α) {cs : List (Tree α h)}
    (hcs : ∀ c ∈ cs, FbTree.WF P h c ∧ Tree.toList h c ≠ [])
    (hcl : cs.length = 1 ∨ cs.length = 2) (hsorted : Sorted (cs.flatMap (Tree.toList h))) :
    (ofNodes h m cs).toList = cs.flatMap (Tree.toList h) ∧ (ofNodes h m cs).WF P := by
  cases cs with
  | nil => simp at hcl
  | cons a t =>
    cases t with
    | nil =>
      have ha := hcs a (by simp)
      refine ⟨?_, ⟨ha.1, fun _ => ha.2⟩⟩
      show Tree.toList h a = [a].flatMap (Tree.toList h)
      simp
    | cons b t' =>
      cases t' with
      | nil =>
        have ha := hcs a (by simp)
        have hb := hcs b (by simp)
        have hflat : flat h [mkSlot h a, mkSlot h b] = [a, b].flatMap (Tree.toList h) :=
          flat_map_mkSlot h [a, b]
        refine ⟨hflat, ⟨?_, fun _ => ?_⟩⟩
        · refine wf_succ.mpr ⟨hP.two_le, hflat ▸ hsorted, ?_⟩
          intro s hs
          cases hs with
          | head => exact mkSlot_good ha.1 ha.2
          | tail _ hs2 =>
            cases hs2 with
            | head => exact mkSlot_good hb.1 hb.2
            | tail _ hs3 => cases hs3
        · show flat h [mkSlot h a, mkSlot h b] ≠ []
          rw [hflat]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          intro e
          exact ha.2 (List.append_eq_nil_iff.mp e).1
      | cons c t'' => simp at hcl

/-- **Insertion is correct**: the key list becomes `ins` of the old one and the
invariant is preserved. -/
theorem insert_spec (hP : P.Valid) {m : Model α} (hm : m.WF P) (k : α) :
    (m.insert P k).toList = ins m.toList k ∧ (m.insert P k).WF P := by
  obtain ⟨hnone, hsome⟩ := FbTree.insert_spec hP m.height m.root k true true hm.wf hm.root
  unfold Model.insert
  cases hi : Tree.insert P m.height m.root k true true with
  | none =>
    refine ⟨?_, hm⟩
    exact (ins_of_hit ((hm.wf.sorted.getElem?_lb_iff_mem k).mpr (hnone hi))).symm
  | some cs =>
    obtain ⟨h1, h2, h3⟩ := hsome cs hi
    obtain ⟨o1, o2⟩ := ofNodes_spec hP m h2 h3 (h1 ▸ sorted_ins hm.wf.sorted k)
    exact ⟨o1.trans h1, o2⟩

omit [Inhabited α] in
/-- Root normalisation keeps the keys and establishes the invariant. -/
theorem collapse_spec : ∀ (h : Nat) (t : Tree α h), FbTree.WF P h t →
    (collapse h t).toList = Tree.toList h t ∧ (collapse h t).WF P
  | 0, _, hw => ⟨rfl, hw, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | h + 1, t, hw => by
    revert hw; revert t
    intro (ss : List (Slot α (Tree α h))) hw
    obtain ⟨_, _, hg⟩ := wf_succ.mp hw
    cases ss with
    | nil => exact ⟨rfl, wf_empty⟩
    | cons s rest =>
      cases rest with
      | nil =>
        obtain ⟨c1, c2⟩ := collapse_spec h s.child (hg s (by simp)).1
        refine ⟨?_, c2⟩
        show (collapse h s.child).toList = flat h [s]
        rw [c1]; simp
      | cons s2 rest' =>
        exact ⟨rfl, hw, fun _ => flat_ne_nil (List.cons_ne_nil _ _) hg⟩

/-- **Deletion is correct**: the key list becomes `del` of the old one and the
invariant is preserved. -/
theorem delete_spec (hP : P.Valid) {m : Model α} (hm : m.WF P) (k : α) :
    (m.delete P k).toList = del m.toList k ∧ (m.delete P k).WF P := by
  obtain ⟨hnone, hsome⟩ := FbTree.delete_spec hP m.height m.root k hm.wf
  unfold Model.delete
  cases hd : Tree.delete P m.height m.root k with
  | none =>
    refine ⟨?_, hm⟩
    have hk := hnone hd
    exact (del_of_not_hit fun hh => hk ((hm.wf.sorted.getElem?_lb_iff_mem k).mp hh)).symm
  | some t =>
    obtain ⟨h1, h2⟩ := hsome t hd
    obtain ⟨c1, c2⟩ := collapse_spec m.height t h2
    exact ⟨c1.trans h1, c2⟩

/-! ## Set-level statements -/

/-- After `insert k` the tree contains `k` and everything it contained. -/
theorem mem_insert (hP : P.Valid) {m : Model α} (hm : m.WF P) {k x : α} :
    x ∈ (m.insert P k).toList ↔ x = k ∨ x ∈ m.toList := by
  rw [(insert_spec hP hm k).1]; exact mem_ins

/-- After `delete k` the tree contains everything it contained except `k`. -/
theorem mem_delete (hP : P.Valid) {m : Model α} (hm : m.WF P) {k x : α} :
    x ∈ (m.delete P k).toList ↔ x ≠ k ∧ x ∈ m.toList := by
  rw [(delete_spec hP hm k).1]; exact mem_del hm.wf.sorted

omit [Inhabited α] in
/-- `member` decides membership. -/
theorem member_iff {m : Model α} (hm : m.WF P) (k : α) : m.member k = true ↔ k ∈ m.toList :=
  FbTree.member_iff m.height m.root k hm.wf

omit [Inhabited α] in
/-- `rank k` is the number of keys strictly below `k`. -/
theorem rank_eq {m : Model α} (hm : m.WF P) (k : α) :
    m.rank k = m.toList.countP (fun x => decide (x ≺ k)) := by
  have h := FbTree.rank_eq m.height m.root k hm.wf
  rw [hm.wf.sorted.lb_eq_countP] at h
  exact h

omit [Inhabited α] in
/-- `get? r` is the `r`-th smallest key. -/
theorem get?_eq {m : Model α} (hm : m.WF P) (r : Nat) : m.get? r = m.toList[r]? :=
  FbTree.get?_eq m.height m.root r hm.wf

/-! ## Arbitrary operation sequences -/

end Model

/-- A mutating operation. -/
inductive Op (α : Type) where
  /-- Insert a key. -/
  | insert (k : α)
  /-- Delete a key. -/
  | delete (k : α)

namespace Model

/-- Applies one operation to the tree. -/
def step (P : Params) (m : Model α) : Op α → Model α
  | .insert k => m.insert P k
  | .delete k => m.delete P k

omit [Inhabited α] in
/-- Applies one operation to the specification (a sorted list). -/
def specStep (l : List α) : Op α → List α
  | .insert k => ins l k
  | .delete k => del l k

/-- **End-to-end correctness.** Starting from the empty tree, after any
sequence of insertions and deletions the tree is well-formed (hence sorted,
with exact anchors and sizes), and it holds exactly the keys the specification
holds. -/
theorem run_spec (hP : P.Valid) (ops : List (Op α)) :
    (ops.foldl (step P) empty).toList = ops.foldl specStep [] ∧
      (ops.foldl (step P) empty).WF P := by
  suffices h : ∀ (ops : List (Op α)) (m : Model α), m.WF P →
      (ops.foldl (step P) m).toList = ops.foldl specStep m.toList ∧
        (ops.foldl (step P) m).WF P from h ops empty wf_empty
  intro ops
  induction ops with
  | nil => exact fun m hm => ⟨rfl, hm⟩
  | cons op ops ih =>
    intro m hm
    simp only [List.foldl_cons]
    cases op with
    | insert k =>
      obtain ⟨h1, h2⟩ := insert_spec hP hm k
      have := ih (m.insert P k) h2
      rw [h1] at this
      exact this
    | delete k =>
      obtain ⟨h1, h2⟩ := delete_spec hP hm k
      have := ih (m.delete P k) h2
      rw [h1] at this
      exact this

end Model

end FbTree
