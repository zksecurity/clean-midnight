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

-- group 8
theorem b1round2Returns (offset : Nat) :
    Returns (b1round2Action offset) (b1round1After offset) (b1round2Output offset) (b1round2After offset) := by
  multiblock_unfold b1round2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round2Checked (offset : Nat) :
    Checked id (b1round2Action offset) (b1round1After offset) (b1round2Output offset) (b1round2After offset)
      (b1round2Operations offset) := checked _ _ _ _ (b1round2Returns offset)

theorem b1round3Returns (offset : Nat) :
    Returns (b1round3Action offset) (b1round2After offset) (b1round3Output offset) (b1round3After offset) := by
  multiblock_unfold b1round3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round3Checked (offset : Nat) :
    Checked id (b1round3Action offset) (b1round2After offset) (b1round3Output offset) (b1round3After offset)
      (b1round3Operations offset) := checked _ _ _ _ (b1round3Returns offset)

theorem b1round4Returns (offset : Nat) :
    Returns (b1round4Action offset) (b1round3After offset) (b1round4Output offset) (b1round4After offset) := by
  multiblock_unfold b1round4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round4Checked (offset : Nat) :
    Checked id (b1round4Action offset) (b1round3After offset) (b1round4Output offset) (b1round4After offset)
      (b1round4Operations offset) := checked _ _ _ _ (b1round4Returns offset)

theorem b1round5Returns (offset : Nat) :
    Returns (b1round5Action offset) (b1round4After offset) (b1round5Output offset) (b1round5After offset) := by
  multiblock_unfold b1round5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round5Checked (offset : Nat) :
    Checked id (b1round5Action offset) (b1round4After offset) (b1round5Output offset) (b1round5After offset)
      (b1round5Operations offset) := checked _ _ _ _ (b1round5Returns offset)

theorem b1round6Returns (offset : Nat) :
    Returns (b1round6Action offset) (b1round5After offset) (b1round6Output offset) (b1round6After offset) := by
  multiblock_unfold b1round6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round6Checked (offset : Nat) :
    Checked id (b1round6Action offset) (b1round5After offset) (b1round6Output offset) (b1round6After offset)
      (b1round6Operations offset) := checked _ _ _ _ (b1round6Returns offset)

theorem b1round7Returns (offset : Nat) :
    Returns (b1round7Action offset) (b1round6After offset) (b1round7Output offset) (b1round7After offset) := by
  multiblock_unfold b1round7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round7Checked (offset : Nat) :
    Checked id (b1round7Action offset) (b1round6After offset) (b1round7Output offset) (b1round7After offset)
      (b1round7Operations offset) := checked _ _ _ _ (b1round7Returns offset)

theorem b1round8Returns (offset : Nat) :
    Returns (b1round8Action offset) (b1round7After offset) (b1round8Output offset) (b1round8After offset) := by
  multiblock_unfold b1round8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round8Checked (offset : Nat) :
    Checked id (b1round8Action offset) (b1round7After offset) (b1round8Output offset) (b1round8After offset)
      (b1round8Operations offset) := checked _ _ _ _ (b1round8Returns offset)

theorem b1round9Returns (offset : Nat) :
    Returns (b1round9Action offset) (b1round8After offset) (b1round9Output offset) (b1round9After offset) := by
  multiblock_unfold b1round9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round9Checked (offset : Nat) :
    Checked id (b1round9Action offset) (b1round8After offset) (b1round9Output offset) (b1round9After offset)
      (b1round9Operations offset) := checked _ _ _ _ (b1round9Returns offset)

theorem b1round10Returns (offset : Nat) :
    Returns (b1round10Action offset) (b1round9After offset) (b1round10Output offset) (b1round10After offset) := by
  multiblock_unfold b1round10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round10Checked (offset : Nat) :
    Checked id (b1round10Action offset) (b1round9After offset) (b1round10Output offset) (b1round10After offset)
      (b1round10Operations offset) := checked _ _ _ _ (b1round10Returns offset)

theorem b1round11Returns (offset : Nat) :
    Returns (b1round11Action offset) (b1round10After offset) (b1round11Output offset) (b1round11After offset) := by
  multiblock_unfold b1round11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round11Checked (offset : Nat) :
    Checked id (b1round11Action offset) (b1round10After offset) (b1round11Output offset) (b1round11After offset)
      (b1round11Operations offset) := checked _ _ _ _ (b1round11Returns offset)

theorem b1round12Returns (offset : Nat) :
    Returns (b1round12Action offset) (b1round11After offset) (b1round12Output offset) (b1round12After offset) := by
  multiblock_unfold b1round12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round12Checked (offset : Nat) :
    Checked id (b1round12Action offset) (b1round11After offset) (b1round12Output offset) (b1round12After offset)
      (b1round12Operations offset) := checked _ _ _ _ (b1round12Returns offset)

theorem b1round13Returns (offset : Nat) :
    Returns (b1round13Action offset) (b1round12After offset) (b1round13Output offset) (b1round13After offset) := by
  multiblock_unfold b1round13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round13Checked (offset : Nat) :
    Checked id (b1round13Action offset) (b1round12After offset) (b1round13Output offset) (b1round13After offset)
      (b1round13Operations offset) := checked _ _ _ _ (b1round13Returns offset)

theorem b1round14Returns (offset : Nat) :
    Returns (b1round14Action offset) (b1round13After offset) (b1round14Output offset) (b1round14After offset) := by
  multiblock_unfold b1round14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round14Checked (offset : Nat) :
    Checked id (b1round14Action offset) (b1round13After offset) (b1round14Output offset) (b1round14After offset)
      (b1round14Operations offset) := checked _ _ _ _ (b1round14Returns offset)

theorem b1round15Returns (offset : Nat) :
    Returns (b1round15Action offset) (b1round14After offset) (b1round15Output offset) (b1round15After offset) := by
  multiblock_unfold b1round15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round15Checked (offset : Nat) :
    Checked id (b1round15Action offset) (b1round14After offset) (b1round15Output offset) (b1round15After offset)
      (b1round15Operations offset) := checked _ _ _ _ (b1round15Returns offset)

theorem b1round16Returns (offset : Nat) :
    Returns (b1round16Action offset) (b1round15After offset) (b1round16Output offset) (b1round16After offset) := by
  multiblock_unfold b1round16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round16Checked (offset : Nat) :
    Checked id (b1round16Action offset) (b1round15After offset) (b1round16Output offset) (b1round16After offset)
      (b1round16Operations offset) := checked _ _ _ _ (b1round16Returns offset)

theorem b1round17Returns (offset : Nat) :
    Returns (b1round17Action offset) (b1round16After offset) (b1round17Output offset) (b1round17After offset) := by
  multiblock_unfold b1round17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round17Checked (offset : Nat) :
    Checked id (b1round17Action offset) (b1round16After offset) (b1round17Output offset) (b1round17After offset)
      (b1round17Operations offset) := checked _ _ _ _ (b1round17Returns offset)

theorem b1round18Returns (offset : Nat) :
    Returns (b1round18Action offset) (b1round17After offset) (b1round18Output offset) (b1round18After offset) := by
  multiblock_unfold b1round18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round18Checked (offset : Nat) :
    Checked id (b1round18Action offset) (b1round17After offset) (b1round18Output offset) (b1round18After offset)
      (b1round18Operations offset) := checked _ _ _ _ (b1round18Returns offset)

theorem b1round19Returns (offset : Nat) :
    Returns (b1round19Action offset) (b1round18After offset) (b1round19Output offset) (b1round19After offset) := by
  multiblock_unfold b1round19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round19Checked (offset : Nat) :
    Checked id (b1round19Action offset) (b1round18After offset) (b1round19Output offset) (b1round19After offset)
      (b1round19Operations offset) := checked _ _ _ _ (b1round19Returns offset)

theorem b1round20Returns (offset : Nat) :
    Returns (b1round20Action offset) (b1round19After offset) (b1round20Output offset) (b1round20After offset) := by
  multiblock_unfold b1round20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round20Checked (offset : Nat) :
    Checked id (b1round20Action offset) (b1round19After offset) (b1round20Output offset) (b1round20After offset)
      (b1round20Operations offset) := checked _ _ _ _ (b1round20Returns offset)

theorem b1round21Returns (offset : Nat) :
    Returns (b1round21Action offset) (b1round20After offset) (b1round21Output offset) (b1round21After offset) := by
  multiblock_unfold b1round21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round21Checked (offset : Nat) :
    Checked id (b1round21Action offset) (b1round20After offset) (b1round21Output offset) (b1round21After offset)
      (b1round21Operations offset) := checked _ _ _ _ (b1round21Returns offset)

theorem b1round22Returns (offset : Nat) :
    Returns (b1round22Action offset) (b1round21After offset) (b1round22Output offset) (b1round22After offset) := by
  multiblock_unfold b1round22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round22Checked (offset : Nat) :
    Checked id (b1round22Action offset) (b1round21After offset) (b1round22Output offset) (b1round22After offset)
      (b1round22Operations offset) := checked _ _ _ _ (b1round22Returns offset)

theorem b1round23Returns (offset : Nat) :
    Returns (b1round23Action offset) (b1round22After offset) (b1round23Output offset) (b1round23After offset) := by
  multiblock_unfold b1round23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round23Checked (offset : Nat) :
    Checked id (b1round23Action offset) (b1round22After offset) (b1round23Output offset) (b1round23After offset)
      (b1round23Operations offset) := checked _ _ _ _ (b1round23Returns offset)

theorem b1round24Returns (offset : Nat) :
    Returns (b1round24Action offset) (b1round23After offset) (b1round24Output offset) (b1round24After offset) := by
  multiblock_unfold b1round24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round24Checked (offset : Nat) :
    Checked id (b1round24Action offset) (b1round23After offset) (b1round24Output offset) (b1round24After offset)
      (b1round24Operations offset) := checked _ _ _ _ (b1round24Returns offset)

theorem b1round25Returns (offset : Nat) :
    Returns (b1round25Action offset) (b1round24After offset) (b1round25Output offset) (b1round25After offset) := by
  multiblock_unfold b1round25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round25Checked (offset : Nat) :
    Checked id (b1round25Action offset) (b1round24After offset) (b1round25Output offset) (b1round25After offset)
      (b1round25Operations offset) := checked _ _ _ _ (b1round25Returns offset)

theorem b1round26Returns (offset : Nat) :
    Returns (b1round26Action offset) (b1round25After offset) (b1round26Output offset) (b1round26After offset) := by
  multiblock_unfold b1round26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round26Checked (offset : Nat) :
    Checked id (b1round26Action offset) (b1round25After offset) (b1round26Output offset) (b1round26After offset)
      (b1round26Operations offset) := checked _ _ _ _ (b1round26Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
