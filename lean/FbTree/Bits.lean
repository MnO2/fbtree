import FbTree.Search
import Std.Tactic.BVDecide

/-!
# The XOR trick in `child_hint`

`child_hint` in `node.rs` counts how many leading bytes two features share with

```text
let x = f ^ g;
let same = if x == 0 { 4 } else { x.leading_zeros() / 8 };
```

The model (`childHint` in `FbTree.Search`) uses `lcp` on the four feature bytes
instead. This file proves the two agree.

Unlike the rest of the development, `same_bits` is proved by `bv_decide`, i.e.
by a SAT solver whose certificate is checked by compiled Lean code. It
therefore depends on one extra axiom (`Lean.ofReduceBool`-style trust in the
Lean compiler), which `#print axioms` reports. Nothing else depends on it.
-/

namespace FbTree

/-- The bit-level fact: for two big-endian 32-bit words, `clz (f ^ g) / 8`
(or 4 if they are equal) is the number of leading bytes they share. -/
theorem same_bits (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 8) :
    (if (a0 ++ a1 ++ a2 ++ a3) ^^^ (b0 ++ b1 ++ b2 ++ b3) = 0#32 then 4#32
      else ((a0 ++ a1 ++ a2 ++ a3) ^^^ (b0 ++ b1 ++ b2 ++ b3)).clz / 8#32) =
    (if a0 ≠ b0 then 0#32 else if a1 ≠ b1 then 1#32 else if a2 ≠ b2 then 2#32
      else if a3 ≠ b3 then 3#32 else 4#32) := by
  bv_decide

/-- `lcp` on two 4-byte strings, spelled out. -/
theorem lcp_four (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    lcp [a0, a1, a2, a3] [b0, b1, b2, b3] =
      if a0 ≠ b0 then 0 else if a1 ≠ b1 then 1 else if a2 ≠ b2 then 2 else if a3 ≠ b3 then 3
      else 4 := by
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    by_cases h3 : a3 = b3 <;> simp [lcp, h0, h1, h2, h3]

/-- **The XOR trick computes `lcp`.** With `f` and `g` the big-endian words
made of the feature bytes, the Rust expression for `same` equals the `lcp` the
model uses. -/
theorem xor_clz_eq_lcp (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    let f := a0.toBitVec ++ a1.toBitVec ++ a2.toBitVec ++ a3.toBitVec
    let g := b0.toBitVec ++ b1.toBitVec ++ b2.toBitVec ++ b3.toBitVec
    (if f ^^^ g = 0#32 then 4 else ((f ^^^ g).clz / 8#32).toNat) =
      lcp [a0, a1, a2, a3] [b0, b1, b2, b3] := by
  intro f g
  have h := same_bits a0.toBitVec a1.toBitVec a2.toBitVec a3.toBitVec
    b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
  have e0 : (a0.toBitVec ≠ b0.toBitVec) ↔ a0 ≠ b0 := not_congr UInt8.toBitVec_inj
  have e1 : (a1.toBitVec ≠ b1.toBitVec) ↔ a1 ≠ b1 := not_congr UInt8.toBitVec_inj
  have e2 : (a2.toBitVec ≠ b2.toBitVec) ↔ a2 ≠ b2 := not_congr UInt8.toBitVec_inj
  have e3 : (a3.toBitVec ≠ b3.toBitVec) ↔ a3 ≠ b3 := not_congr UInt8.toBitVec_inj
  rw [lcp_four]
  have key : (if f ^^^ g = 0#32 then 4 else ((f ^^^ g).clz / 8#32).toNat) =
      (if f ^^^ g = 0#32 then 4#32 else (f ^^^ g).clz / 8#32).toNat := by
    split <;> rfl
  rw [key]
  refine (congrArg BitVec.toNat h).trans ?_
  simp only [e0, e1, e2, e3]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    by_cases h3 : a3 = b3 <;> simp [h0, h1, h2, h3]

end FbTree
