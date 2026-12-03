import Midnight.SHA256.Semantics.SourceRelocationRules
import Midnight.SHA256.Semantics.LinearNormalization
import Midnight.SHA256.Semantics.WitnessCheckpointModel
import Lean

/-! The `cbv` setup of the 24-byte checkpoint checks (`WitnessCheckpointChecks`), for the multi-block
stages: `multiblock_checkpoint_reduction in` elaborates one declaration under it, and
`multiblock_unfold` opens a round or schedule stage of the current namespace down to its gadgets. -/
namespace Midnight.SHA256.MultiBlock.CheckpointReduction
open Halo2 Lean Elab Command

elab "multiblock_checkpoint_reduction" " in " declaration:command : command => do
  elabCommand (← `(command| section))
  try
    elabCommand (← `(command| attribute [local cbv_opaque] WitnessCircuit.blockFromBytes WitnessCircuit.constant
        BLS12_381.instFieldScalarField ZMod.instField ZMod.commRing
        Midnight.SHA256.activation Midnight.SHA256.byteRangeRows Midnight.SHA256.spreadRows
        List.map List.append Nat.add WitnessErasure.regionOperation Chips.Relocation.regionOperation))
    elabCommand (← `(command| attribute [local cbv_eval] Semantics.LinearNormalization.blockFromBytes_eq
        Semantics.LinearNormalization.constant_eq
        List.map_cons List.map_nil WitnessErasure.activation
        Semantics.SourceRelocation.Rules.nat_add_assoc Semantics.SourceRelocation.Rules.nat_add_zero
        Semantics.SourceRelocation.Rules.map_append Semantics.SourceRelocation.Rules.nil_append
        Semantics.SourceRelocation.Rules.cons_append Semantics.SourceRelocation.Rules.append_nil
        Semantics.SourceRelocation.Rules.erase_apply Semantics.SourceRelocation.Rules.relocate_apply
        Semantics.SourceRelocation.Rules.activation_relocate Semantics.SourceRelocation.Rules.assigned_eq
        Semantics.SourceRelocation.Rules.nat_add_left_eq Semantics.SourceRelocation.Rules.nat_add_self_eq
        Semantics.SourceRelocation.Rules.nat_self_add_eq))
    elabCommand declaration
  finally
    elabCommand (← `(command| end))

/-- `multiblock_unfold stage` unfolds the stage's operations and action, and for round and
schedule stages the gadgets below them. -/
elab "multiblock_unfold " stage:ident : tactic => do
  let .str .anonymous name := stage.getId | throwError "expected a stage name"
  let ns ← getCurrNamespace
  let ops := Lean.mkIdentFrom stage (.str ns (name ++ "Operations"))
  let act := Lean.mkIdentFrom stage (.str ns (name ++ "Action"))
  let tactic : Lean.TSyntax `tactic ← do
    if (name.splitOn "round").length > 1 then
      `(tactic| dsimp only [$ops:ident, $act:ident,
        Midnight.SHA256.Semantics.WitnessCheckpointModel.operations,
        Midnight.SHA256.WitnessCircuit.compressionRound, Midnight.SHA256.WitnessCircuit.majority,
        Midnight.SHA256.WitnessCircuit.choice, Midnight.SHA256.WitnessCircuit.prepareA,
        Midnight.SHA256.WitnessCircuit.prepareE, Midnight.SHA256.WitnessCircuit.prepare,
        Midnight.SHA256.WitnessCircuit.bigSigma0, Midnight.SHA256.WitnessCircuit.bigSigma1,
        Midnight.SHA256.WitnessCircuit.sigma0, Midnight.SHA256.WitnessCircuit.sigma1,
        Midnight.SHA256.WitnessCircuit.sigma, Midnight.SHA256.WitnessCircuit.spread111110,
        Midnight.SHA256.WitnessCircuit.plainAndSpread, Midnight.SHA256.WitnessCircuit.scopy,
        Midnight.SHA256.WitnessCircuit.sa])
    else if (name.splitOn "expand").length > 1 then
      `(tactic| dsimp only [$ops:ident, $act:ident,
        Midnight.SHA256.Semantics.WitnessCheckpointModel.operations,
        Midnight.SHA256.WitnessCircuit.sigma0, Midnight.SHA256.WitnessCircuit.sigma1,
        Midnight.SHA256.WitnessCircuit.sigma, Midnight.SHA256.WitnessCircuit.spread111110,
        Midnight.SHA256.WitnessCircuit.plainAndSpread, Midnight.SHA256.WitnessCircuit.scopy,
        Midnight.SHA256.WitnessCircuit.sa])
    else
      `(tactic| skip)
  Lean.Elab.Tactic.evalTactic tactic

end Midnight.SHA256.MultiBlock.CheckpointReduction
