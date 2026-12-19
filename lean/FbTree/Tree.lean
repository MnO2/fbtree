import FbTree.Order

/-!
# The tree model

A purely functional model of the B+ tree in `src/map.rs`. It makes the same
structural decisions as the Rust code — where to descend, where to split, when
to merge, when to collapse the root — so that the two can be compared shape for
shape (see `Main.lean` and `tests/conformance.rs`).

What the model abstracts away: values (it is a set of keys), raw memory, the
leaf chain, and the per-node prefix/feature metadata. The latter only serves to
compute the lower bound `lb` within a node faster; `FbTree.Search` proves that
computation equal to `lb`, which is what the model uses directly.
-/

namespace FbTree

/-- One child slot of an inner node: the child, its *anchor* (greatest key of
the subtree) and the number of keys in the subtree. -/
structure Slot (α β : Type) where
  /-- Greatest key stored below `child`. -/
  anchor : α
  /-- Number of keys stored below `child`. -/
  size : Nat
  /-- The child node. -/
  child : β

/-- A node of height `h`: a leaf (`h = 0`) is a list of keys, an inner node a
list of slots whose children have height `h - 1`. All leaves of a tree are at
the same depth by construction. -/
def Tree (α : Type) : Nat → Type
  | 0 => List α
  | h + 1 => List (Slot α (Tree α h))

/-- Tuning constants of the tree (`B`, `MIN_FILL`, `MERGE_MAX` in `node.rs`). -/
structure Params where
  /-- Maximum number of keys / children per node. -/
  B : Nat
  /-- A child below this size tries to merge with a sibling. -/
  minFill : Nat
  /-- Maximum size of a merged node. -/
  mergeMax : Nat

/-- The constants used by the Rust crate for a given fanout. -/
def Params.ofFanout (B : Nat) : Params := ⟨B, B / 2, B - B / 8⟩

/-- Sanity conditions on the constants. -/
structure Params.Valid (P : Params) : Prop where
  /-- A node can hold at least two keys (needed to grow a new root). -/
  two_le : 2 ≤ P.B
  /-- Merging never overfills a node. -/
  merge_le : P.mergeMax ≤ P.B

/-- Where to cut a full node of `n` items that receives one more: how many of
the `n + 1` items stay on the left (`split_point` in `node.rs`). -/
def splitPoint (atFront atBack : Bool) (n : Nat) : Nat :=
  if atBack then n else if atFront then n / 8 + 1 else (n + 1) / 2

namespace Tree

variable {α : Type}

/-- Number of keys (leaf) or children (inner node) of the node itself. -/
def nodeLen : (h : Nat) → Tree α h → Nat
  | 0, t => List.length (α := α) t
  | h + 1, t => List.length (α := Slot α (Tree α h)) t

/-- The keys of the subtree in order: the abstraction function. -/
def toList : (h : Nat) → Tree α h → List α
  | 0, t => t
  | h + 1, t => List.flatMap (fun s : Slot α (Tree α h) => toList h s.child) t

/-- Greatest key of a node, read off the node itself in `O(1)`. -/
def maxKey : (h : Nat) → Tree α h → Option α
  | 0, t => List.getLast? (α := α) t
  | h + 1, t => (List.getLast? (α := Slot α (Tree α h)) t).map (·.anchor)

/-- Number of keys of a subtree, read off the node itself. -/
def size : (h : Nat) → Tree α h → Nat
  | 0, t => List.length (α := α) t
  | h + 1, t => (List.map (fun s : Slot α (Tree α h) => s.size) t).sum

/-- Concatenation of two sibling nodes (`append_node` in `node.rs`). -/
def append : (h : Nat) → Tree α h → Tree α h → Tree α h
  | 0, a, b =>
    let x : List α := a
    let y : List α := b
    x ++ y
  | h + 1, a, b =>
    let x : List (Slot α (Tree α h)) := a
    let y : List (Slot α (Tree α h)) := b
    x ++ y

/-- The slot describing child `c`. -/
def mkSlot [Inhabited α] (h : Nat) (c : Tree α h) : Slot α (Tree α h) :=
  ⟨(maxKey h c).getD default, size h c, c⟩

/-- The anchors of an inner node. -/
def anchors {β : Type} (t : List (Slot α β)) : List α := t.map (·.anchor)

variable [Key α]

/-- Membership test (`find` in `map.rs`). -/
def member : (h : Nat) → Tree α h → α → Bool
  | 0, t, k =>
    let l : List α := t
    decide (l[lb l k]? = some k)
  | h + 1, t, k =>
    let ss : List (Slot α (Tree α h)) := t
    match ss[lb (anchors ss) k]? with
    | none => false
    | some s => member h s.child k

/-- Number of keys strictly below `k` (`seek` / `rank` in `map.rs`). -/
def rank : (h : Nat) → Tree α h → α → Nat
  | 0, t, k => lb (t : List α) k
  | h + 1, t, k =>
    let ss : List (Slot α (Tree α h)) := t
    let i := lb (anchors ss) k
    ((ss.take i).map (·.size)).sum +
      match ss[i]? with
      | none => 0
      | some s => rank h s.child k

/-- Finds the slot containing rank `r` and the rank within it. -/
def findRank {β : Type} : List (Slot α β) → Nat → Option (Slot α β × Nat)
  | [], _ => none
  | s :: ss, r => if r < s.size then some (s, r) else findRank ss (r - s.size)

/-- The key with rank `r` (`seek_rank` / `get_by_rank` in `map.rs`). -/
def get? : (h : Nat) → Tree α h → Nat → Option α
  | 0, t, r =>
    let l : List α := t
    l[r]?
  | h + 1, t, r =>
    match findRank (t : List (Slot α (Tree α h))) r with
    | none => none
    | some (s, r') => get? h s.child r'

variable [Inhabited α]

/-- Insertion into a leaf (`leaf_insert` in `map.rs`). `none` if `k` is
present, otherwise the one or two leaves replacing this one. -/
def insertLeaf (P : Params) (l : List α) (k : α) (first last : Bool) : Option (List (List α)) :=
  let i := lb l k
  if l[i]? = some k then none
  else
    let l' := l.take i ++ k :: l.drop i
    if l'.length ≤ P.B then some [l']
    else
      let s := splitPoint (first && i == 0) (last && i == l.length) l.length
      some [l'.take s, l'.drop s]

/-- The child an insertion of `k` descends into: the first child whose anchor
is not below `k`, or the last child if `k` is above every anchor. -/
def route {β : Type} (ss : List (Slot α β)) (k : α) : Nat :=
  let j := lb (anchors ss) k
  if j < ss.length then j else ss.length - 1

/-- Replaces child `i` of an inner node by the nodes `cs` an insertion
returned, splitting the node if it overflows (`inner_absorb_split`). -/
def absorb (P : Params) (h : Nat) (ss : List (Slot α (Tree α h))) (i : Nat) (cs : List (Tree α h))
    (atFront atBack : Bool) : List (List (Slot α (Tree α h))) :=
  let ss' := ss.take i ++ cs.map (mkSlot h) ++ ss.drop (i + 1)
  if ss'.length ≤ P.B then [ss']
  else
    let sp := splitPoint atFront atBack ss.length
    [ss'.take sp, ss'.drop sp]

/-- Insertion into a subtree (`insert_rec` in `map.rs`). Returns `none` if the
key is already present; otherwise the one or two nodes replacing this one.
`first` / `last` say whether the node lies on the leftmost / rightmost spine. -/
def insert (P : Params) : (h : Nat) → Tree α h → α → Bool → Bool → Option (List (Tree α h))
  | 0, t, k, first, last => insertLeaf P t k first last
  | h + 1, t, k, first, last =>
    let ss : List (Slot α (Tree α h)) := t
    let i := route ss k
    match ss[i]? with
    | none => none
    | some s =>
      let cf := first && i == 0
      let cl := last && i + 1 == ss.length
      match insert P h s.child k cf cl with
      | none => none
      | some cs => some (absorb P h ss i cs cf cl)

/-- Merge child `c` (at index `i`) into its left sibling, if it fits. -/
def mergeLeft? (P : Params) (h : Nat) (ss : List (Slot α (Tree α h))) (i : Nat) (c : Tree α h) :
    Option (List (Slot α (Tree α h))) :=
  if 0 < i then
    match ss[i - 1]? with
    | some l =>
      if nodeLen h l.child + nodeLen h c ≤ P.mergeMax then
        some (ss.take (i - 1) ++ mkSlot h (append h l.child c) :: ss.drop (i + 1))
      else none
    | none => none
  else none

/-- Merge the right sibling of child `c` (at index `i`) into it, if it fits. -/
def mergeRight? (P : Params) (h : Nat) (ss : List (Slot α (Tree α h))) (i : Nat) (c : Tree α h) :
    Option (List (Slot α (Tree α h))) :=
  match ss[i + 1]? with
  | some r =>
    if nodeLen h c + nodeLen h r.child ≤ P.mergeMax then
      some (ss.take i ++ mkSlot h (append h c r.child) :: ss.drop (i + 2))
    else none
  | none => none

/-- Repairs an inner node after child `i` was replaced by `c`, which lost a
key (`fixup` in `map.rs`): drop it if empty, merge it with a sibling if it is
small and fits (left sibling first), otherwise just refresh its slot. -/
def fixup (P : Params) (h : Nat) (ss : List (Slot α (Tree α h))) (i : Nat) (c : Tree α h) :
    List (Slot α (Tree α h)) :=
  let refresh := ss.take i ++ mkSlot h c :: ss.drop (i + 1)
  if nodeLen h c = 0 then ss.take i ++ ss.drop (i + 1)
  else if nodeLen h c < P.minFill then
    match mergeLeft? P h ss i c with
    | some r => r
    | none =>
      match mergeRight? P h ss i c with
      | some r => r
      | none => refresh
  else refresh

/-- Deletion from a leaf. `none` if `k` is absent. -/
def deleteLeaf (l : List α) (k : α) : Option (List α) :=
  let i := lb l k
  if l[i]? = some k then some (l.eraseIdx i) else none

/-- Deletion from a subtree (`remove_rec` in `map.rs`). Returns `none` if the
key is absent; otherwise the node replacing this one (possibly empty). -/
def delete (P : Params) : (h : Nat) → Tree α h → α → Option (Tree α h)
  | 0, t, k => deleteLeaf t k
  | h + 1, t, k =>
    let ss : List (Slot α (Tree α h)) := t
    let i := lb (anchors ss) k
    match ss[i]? with
    | none => none
    | some s =>
      match delete P h s.child k with
      | none => none
      | some c => some (fixup P h ss i c)

end Tree

/-- A whole tree: a root node of some height. The empty tree is an empty leaf. -/
structure Model (α : Type) where
  /-- Height of the root (0 for a leaf). -/
  height : Nat
  /-- The root node. -/
  root : Tree α height

namespace Model

variable {α : Type}

/-- The empty tree. -/
def empty : Model α := ⟨0, ([] : List α)⟩

/-- The keys in order. -/
def toList (m : Model α) : List α := Tree.toList m.height m.root

variable [Key α]

/-- Membership. -/
def member (m : Model α) (k : α) : Bool := Tree.member m.height m.root k

/-- Number of keys strictly below `k`. -/
def rank (m : Model α) (k : α) : Nat := Tree.rank m.height m.root k

/-- The key with rank `r`. -/
def get? (m : Model α) (r : Nat) : Option α := Tree.get? m.height m.root r

variable [Inhabited α]

/-- Builds the root from the nodes returned by an insertion: one node stays
the root, two nodes get a new root above them. -/
def ofNodes (h : Nat) (m : Model α) : List (Tree α h) → Model α
  | [r] => ⟨h, r⟩
  | [l, r] => ⟨h + 1, ([Tree.mkSlot h l, Tree.mkSlot h r] : List (Slot α (Tree α h)))⟩
  | _ => m

/-- Insertion (`FbTreeMap::insert`). -/
def insert (P : Params) (m : Model α) (k : α) : Model α :=
  match Tree.insert P m.height m.root k true true with
  | none => m
  | some cs => ofNodes m.height m cs

/-- Root normalisation after a deletion: an empty root becomes the empty
tree, an inner root with a single child is replaced by that child. -/
def collapse : (h : Nat) → Tree α h → Model α
  | 0, t => ⟨0, t⟩
  | h + 1, t =>
    match (t : List (Slot α (Tree α h))) with
    | [] => empty
    | [s] => collapse h s.child
    | ss => ⟨h + 1, ss⟩

/-- Deletion (`FbTreeMap::remove`). -/
def delete (P : Params) (m : Model α) (k : α) : Model α :=
  match Tree.delete P m.height m.root k with
  | none => m
  | some t => collapse m.height t

end Model

end FbTree
