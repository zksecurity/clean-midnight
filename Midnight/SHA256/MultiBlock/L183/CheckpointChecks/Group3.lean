import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.CheckpointReduction

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint Semantics.WitnessCheckpointModel

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
attribute [local cbv_opaque] WitnessCircuit.blockFromBytes WitnessCircuit.constant
  BLS12_381.instFieldScalarField ZMod.instField ZMod.commRing
  Midnight.SHA256.activation Midnight.SHA256.byteRangeRows Midnight.SHA256.spreadRows
  List.map List.append Nat.add WitnessErasure.regionOperation Chips.Relocation.regionOperation
attribute [local cbv_eval] Semantics.LinearNormalization.blockFromBytes_eq
  Semantics.LinearNormalization.constant_eq List.map_cons List.map_nil WitnessErasure.activation
  Semantics.SourceRelocation.Rules.nat_add_assoc Semantics.SourceRelocation.Rules.nat_add_zero
  Semantics.SourceRelocation.Rules.map_append Semantics.SourceRelocation.Rules.nil_append
  Semantics.SourceRelocation.Rules.cons_append Semantics.SourceRelocation.Rules.append_nil
  Semantics.SourceRelocation.Rules.erase_apply Semantics.SourceRelocation.Rules.relocate_apply
  Semantics.SourceRelocation.Rules.activation_relocate Semantics.SourceRelocation.Rules.assigned_eq
  Semantics.SourceRelocation.Rules.nat_add_left_eq Semantics.SourceRelocation.Rules.nat_add_self_eq
  Semantics.SourceRelocation.Rules.nat_self_add_eq

-- group 3
theorem b0round7Returns (offset : Nat) :
    Returns (b0round7Action offset) (b0round6After offset) (b0round7Output offset) (b0round7After offset) := by
  multiblock_unfold b0round7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round7Checked (offset : Nat) :
    Checked id (b0round7Action offset) (b0round6After offset) (b0round7Output offset) (b0round7After offset)
      (b0round7Operations offset) := checked _ _ _ _ (b0round7Returns offset)

theorem b0round8Returns (offset : Nat) :
    Returns (b0round8Action offset) (b0round7After offset) (b0round8Output offset) (b0round8After offset) := by
  multiblock_unfold b0round8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round8Checked (offset : Nat) :
    Checked id (b0round8Action offset) (b0round7After offset) (b0round8Output offset) (b0round8After offset)
      (b0round8Operations offset) := checked _ _ _ _ (b0round8Returns offset)

theorem b0round9Returns (offset : Nat) :
    Returns (b0round9Action offset) (b0round8After offset) (b0round9Output offset) (b0round9After offset) := by
  multiblock_unfold b0round9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round9Checked (offset : Nat) :
    Checked id (b0round9Action offset) (b0round8After offset) (b0round9Output offset) (b0round9After offset)
      (b0round9Operations offset) := checked _ _ _ _ (b0round9Returns offset)

theorem b0round10Returns (offset : Nat) :
    Returns (b0round10Action offset) (b0round9After offset) (b0round10Output offset) (b0round10After offset) := by
  multiblock_unfold b0round10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round10Checked (offset : Nat) :
    Checked id (b0round10Action offset) (b0round9After offset) (b0round10Output offset) (b0round10After offset)
      (b0round10Operations offset) := checked _ _ _ _ (b0round10Returns offset)

theorem b0round11Returns (offset : Nat) :
    Returns (b0round11Action offset) (b0round10After offset) (b0round11Output offset) (b0round11After offset) := by
  multiblock_unfold b0round11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round11Checked (offset : Nat) :
    Checked id (b0round11Action offset) (b0round10After offset) (b0round11Output offset) (b0round11After offset)
      (b0round11Operations offset) := checked _ _ _ _ (b0round11Returns offset)

theorem b0round12Returns (offset : Nat) :
    Returns (b0round12Action offset) (b0round11After offset) (b0round12Output offset) (b0round12After offset) := by
  multiblock_unfold b0round12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round12Checked (offset : Nat) :
    Checked id (b0round12Action offset) (b0round11After offset) (b0round12Output offset) (b0round12After offset)
      (b0round12Operations offset) := checked _ _ _ _ (b0round12Returns offset)

theorem b0round13Returns (offset : Nat) :
    Returns (b0round13Action offset) (b0round12After offset) (b0round13Output offset) (b0round13After offset) := by
  multiblock_unfold b0round13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round13Checked (offset : Nat) :
    Checked id (b0round13Action offset) (b0round12After offset) (b0round13Output offset) (b0round13After offset)
      (b0round13Operations offset) := checked _ _ _ _ (b0round13Returns offset)

theorem b0round14Returns (offset : Nat) :
    Returns (b0round14Action offset) (b0round13After offset) (b0round14Output offset) (b0round14After offset) := by
  multiblock_unfold b0round14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round14Checked (offset : Nat) :
    Checked id (b0round14Action offset) (b0round13After offset) (b0round14Output offset) (b0round14After offset)
      (b0round14Operations offset) := checked _ _ _ _ (b0round14Returns offset)

theorem b0round15Returns (offset : Nat) :
    Returns (b0round15Action offset) (b0round14After offset) (b0round15Output offset) (b0round15After offset) := by
  multiblock_unfold b0round15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round15Checked (offset : Nat) :
    Checked id (b0round15Action offset) (b0round14After offset) (b0round15Output offset) (b0round15After offset)
      (b0round15Operations offset) := checked _ _ _ _ (b0round15Returns offset)

theorem b0round16Returns (offset : Nat) :
    Returns (b0round16Action offset) (b0round15After offset) (b0round16Output offset) (b0round16After offset) := by
  multiblock_unfold b0round16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round16Checked (offset : Nat) :
    Checked id (b0round16Action offset) (b0round15After offset) (b0round16Output offset) (b0round16After offset)
      (b0round16Operations offset) := checked _ _ _ _ (b0round16Returns offset)

theorem b0round17Returns (offset : Nat) :
    Returns (b0round17Action offset) (b0round16After offset) (b0round17Output offset) (b0round17After offset) := by
  multiblock_unfold b0round17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round17Checked (offset : Nat) :
    Checked id (b0round17Action offset) (b0round16After offset) (b0round17Output offset) (b0round17After offset)
      (b0round17Operations offset) := checked _ _ _ _ (b0round17Returns offset)

theorem b0round18Returns (offset : Nat) :
    Returns (b0round18Action offset) (b0round17After offset) (b0round18Output offset) (b0round18After offset) := by
  multiblock_unfold b0round18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round18Checked (offset : Nat) :
    Checked id (b0round18Action offset) (b0round17After offset) (b0round18Output offset) (b0round18After offset)
      (b0round18Operations offset) := checked _ _ _ _ (b0round18Returns offset)

theorem b0round19Returns (offset : Nat) :
    Returns (b0round19Action offset) (b0round18After offset) (b0round19Output offset) (b0round19After offset) := by
  multiblock_unfold b0round19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round19Checked (offset : Nat) :
    Checked id (b0round19Action offset) (b0round18After offset) (b0round19Output offset) (b0round19After offset)
      (b0round19Operations offset) := checked _ _ _ _ (b0round19Returns offset)

theorem b0round20Returns (offset : Nat) :
    Returns (b0round20Action offset) (b0round19After offset) (b0round20Output offset) (b0round20After offset) := by
  multiblock_unfold b0round20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round20Checked (offset : Nat) :
    Checked id (b0round20Action offset) (b0round19After offset) (b0round20Output offset) (b0round20After offset)
      (b0round20Operations offset) := checked _ _ _ _ (b0round20Returns offset)

theorem b0round21Returns (offset : Nat) :
    Returns (b0round21Action offset) (b0round20After offset) (b0round21Output offset) (b0round21After offset) := by
  multiblock_unfold b0round21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round21Checked (offset : Nat) :
    Checked id (b0round21Action offset) (b0round20After offset) (b0round21Output offset) (b0round21After offset)
      (b0round21Operations offset) := checked _ _ _ _ (b0round21Returns offset)

theorem b0round22Returns (offset : Nat) :
    Returns (b0round22Action offset) (b0round21After offset) (b0round22Output offset) (b0round22After offset) := by
  multiblock_unfold b0round22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round22Checked (offset : Nat) :
    Checked id (b0round22Action offset) (b0round21After offset) (b0round22Output offset) (b0round22After offset)
      (b0round22Operations offset) := checked _ _ _ _ (b0round22Returns offset)

theorem b0round23Returns (offset : Nat) :
    Returns (b0round23Action offset) (b0round22After offset) (b0round23Output offset) (b0round23After offset) := by
  multiblock_unfold b0round23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round23Checked (offset : Nat) :
    Checked id (b0round23Action offset) (b0round22After offset) (b0round23Output offset) (b0round23After offset)
      (b0round23Operations offset) := checked _ _ _ _ (b0round23Returns offset)

theorem b0round24Returns (offset : Nat) :
    Returns (b0round24Action offset) (b0round23After offset) (b0round24Output offset) (b0round24After offset) := by
  multiblock_unfold b0round24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round24Checked (offset : Nat) :
    Checked id (b0round24Action offset) (b0round23After offset) (b0round24Output offset) (b0round24After offset)
      (b0round24Operations offset) := checked _ _ _ _ (b0round24Returns offset)

theorem b0round25Returns (offset : Nat) :
    Returns (b0round25Action offset) (b0round24After offset) (b0round25Output offset) (b0round25After offset) := by
  multiblock_unfold b0round25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round25Checked (offset : Nat) :
    Checked id (b0round25Action offset) (b0round24After offset) (b0round25Output offset) (b0round25After offset)
      (b0round25Operations offset) := checked _ _ _ _ (b0round25Returns offset)

theorem b0round26Returns (offset : Nat) :
    Returns (b0round26Action offset) (b0round25After offset) (b0round26Output offset) (b0round26After offset) := by
  multiblock_unfold b0round26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round26Checked (offset : Nat) :
    Checked id (b0round26Action offset) (b0round25After offset) (b0round26Output offset) (b0round26After offset)
      (b0round26Operations offset) := checked _ _ _ _ (b0round26Returns offset)

theorem b0round27Returns (offset : Nat) :
    Returns (b0round27Action offset) (b0round26After offset) (b0round27Output offset) (b0round27After offset) := by
  multiblock_unfold b0round27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round27Checked (offset : Nat) :
    Checked id (b0round27Action offset) (b0round26After offset) (b0round27Output offset) (b0round27After offset)
      (b0round27Operations offset) := checked _ _ _ _ (b0round27Returns offset)

theorem b0round28Returns (offset : Nat) :
    Returns (b0round28Action offset) (b0round27After offset) (b0round28Output offset) (b0round28After offset) := by
  multiblock_unfold b0round28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round28Checked (offset : Nat) :
    Checked id (b0round28Action offset) (b0round27After offset) (b0round28Output offset) (b0round28After offset)
      (b0round28Operations offset) := checked _ _ _ _ (b0round28Returns offset)

theorem b0round29Returns (offset : Nat) :
    Returns (b0round29Action offset) (b0round28After offset) (b0round29Output offset) (b0round29After offset) := by
  multiblock_unfold b0round29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round29Checked (offset : Nat) :
    Checked id (b0round29Action offset) (b0round28After offset) (b0round29Output offset) (b0round29After offset)
      (b0round29Operations offset) := checked _ _ _ _ (b0round29Returns offset)

theorem b0round30Returns (offset : Nat) :
    Returns (b0round30Action offset) (b0round29After offset) (b0round30Output offset) (b0round30After offset) := by
  multiblock_unfold b0round30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round30Checked (offset : Nat) :
    Checked id (b0round30Action offset) (b0round29After offset) (b0round30Output offset) (b0round30After offset)
      (b0round30Operations offset) := checked _ _ _ _ (b0round30Returns offset)

theorem b0round31Returns (offset : Nat) :
    Returns (b0round31Action offset) (b0round30After offset) (b0round31Output offset) (b0round31After offset) := by
  multiblock_unfold b0round31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round31Checked (offset : Nat) :
    Checked id (b0round31Action offset) (b0round30After offset) (b0round31Output offset) (b0round31After offset)
      (b0round31Operations offset) := checked _ _ _ _ (b0round31Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
