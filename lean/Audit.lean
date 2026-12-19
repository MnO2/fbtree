import Lean
import FbTree

/-!
# Axiom audit

Run with `lake env lean Audit.lean`. For every theorem below it prints the
axioms the theorem depends on, and it **fails** unless these are among the three
standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). A `sorry`,
a custom axiom or a theorem that no longer exists is therefore an error. The
single exception is `xor_clz_eq_lcp`, which is proved by `bv_decide` and
therefore also trusts the Lean compiler.
-/

/-- `#audit thm` prints the axioms `thm` depends on and fails if there is one
besides the three standard ones. `#audit thm allowing tac` also accepts the
axioms that the tactic `tac` generated. -/
syntax "#audit " ident (" allowing " ident)? : command

open Lean Elab Command in
elab_rules : command
  | `(#audit $thm $[allowing $tac]?) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
    let axioms := (← collectAxioms name).toList
    let allowed (a : Name) : Bool :=
      [``propext, ``Classical.choice, ``Quot.sound].contains a ||
        tac.any fun t => a.components.contains t.getId
    let bad := axioms.filter (!allowed ·)
    unless bad.isEmpty do
      throwErrorAt thm "'{name}' depends on axioms that are not allowed: {bad}"
    logInfoAt thm m!"'{name}' depends on axioms: {axioms}"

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
#audit rust_run_spec
#audit Model.insert_spec
#audit Model.delete_spec
#audit Model.mem_insert
#audit Model.mem_delete
#audit Model.member_iff
#audit Model.rank_eq
#audit Model.get?_eq
#audit Model.sorted
-- the feature search
#audit search_spec
#audit childHint_valid
#audit hint_valid_for_child
#audit isPrefix_of_between
#audit shrink_prefix_valid
#audit featAux_mono
-- the bit trick (bv_decide)
#audit xor_clz_eq_lcp allowing bv_decide
