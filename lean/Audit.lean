import FbTree

/-!
# Axiom audit

Run with `lake env lean Audit.lean`. Every theorem below must report only the
three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`) —
in particular no `sorryAx`. The single exception is `xor_clz_eq_lcp`, which is
proved by `bv_decide` and therefore also trusts the Lean compiler.
-/

open FbTree

/-- The Rust crate's constants (`B = 60`) are valid parameters. -/
theorem rust_params_valid : (Params.ofFanout 60).Valid := Params.ofFanout_valid (by decide)

/-- End-to-end correctness, instantiated for byte-string keys and the fanout
the Rust crate uses. -/
theorem rust_run_spec (ops : List (Op Bytes)) :
    (ops.foldl (Model.step (Params.ofFanout 60)) Model.empty).toList = ops.foldl Model.specStep [] ∧
      (ops.foldl (Model.step (Params.ofFanout 60)) Model.empty).WF (Params.ofFanout 60) :=
  Model.run_spec rust_params_valid ops

-- the tree
#print axioms rust_run_spec
#print axioms Model.insert_spec
#print axioms Model.delete_spec
#print axioms Model.mem_insert
#print axioms Model.mem_delete
#print axioms Model.member_iff
#print axioms Model.rank_eq
#print axioms Model.get?_eq
#print axioms Model.sorted
-- the feature search
#print axioms search_spec
#print axioms childHint_valid
#print axioms hint_valid_for_child
#print axioms isPrefix_of_between
#print axioms shrink_prefix_valid
#print axioms featAux_mono
-- the bit trick (bv_decide)
#print axioms xor_clz_eq_lcp
