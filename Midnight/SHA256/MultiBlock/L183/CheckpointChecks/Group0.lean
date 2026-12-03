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

-- group 0
theorem inputReturns (offset : Nat) :
    Returns (inputAction offset) (beginCursor offset) (inputOutput offset) (inputAfter offset) := by
  multiblock_unfold input
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem inputChecked (offset : Nat) :
    Checked id (inputAction offset) (beginCursor offset) (inputOutput offset) (inputAfter offset)
      (inputOperations offset) := checked _ _ _ _ (inputReturns offset)

theorem initialReturns (offset : Nat) :
    Returns (initialAction offset) (inputAfter offset) (initialOutput offset) (initialAfter offset) := by
  multiblock_unfold initial
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem initialChecked (offset : Nat) :
    Checked id (initialAction offset) (inputAfter offset) (initialOutput offset) (initialAfter offset)
      (initialOperations offset) := checked _ _ _ _ (initialReturns offset)

theorem paddingReturns (offset : Nat) :
    Returns (paddingAction offset) (initialAfter offset) (paddingOutput offset) (paddingAfter offset) := by
  multiblock_unfold padding
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem paddingChecked (offset : Nat) :
    Checked id (paddingAction offset) (initialAfter offset) (paddingOutput offset) (paddingAfter offset)
      (paddingOperations offset) := checked _ _ _ _ (paddingReturns offset)

theorem b0packingReturns (offset : Nat) :
    Returns (b0packingAction offset) (paddingAfter offset) (b0packingOutput offset) (b0packingAfter offset) := by
  multiblock_unfold b0packing
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0packingChecked (offset : Nat) :
    Checked id (b0packingAction offset) (paddingAfter offset) (b0packingOutput offset) (b0packingAfter offset)
      (b0packingOperations offset) := checked _ _ _ _ (b0packingReturns offset)

theorem b0prepare0Returns (offset : Nat) :
    Returns (b0prepare0Action offset) (b0packingAfter offset) (b0prepare0Output offset) (b0prepare0After offset) := by
  multiblock_unfold b0prepare0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare0Checked (offset : Nat) :
    Checked id (b0prepare0Action offset) (b0packingAfter offset) (b0prepare0Output offset) (b0prepare0After offset)
      (b0prepare0Operations offset) := checked _ _ _ _ (b0prepare0Returns offset)

theorem b0prepare1Returns (offset : Nat) :
    Returns (b0prepare1Action offset) (b0prepare0After offset) (b0prepare1Output offset) (b0prepare1After offset) := by
  multiblock_unfold b0prepare1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare1Checked (offset : Nat) :
    Checked id (b0prepare1Action offset) (b0prepare0After offset) (b0prepare1Output offset) (b0prepare1After offset)
      (b0prepare1Operations offset) := checked _ _ _ _ (b0prepare1Returns offset)

theorem b0prepare2Returns (offset : Nat) :
    Returns (b0prepare2Action offset) (b0prepare1After offset) (b0prepare2Output offset) (b0prepare2After offset) := by
  multiblock_unfold b0prepare2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare2Checked (offset : Nat) :
    Checked id (b0prepare2Action offset) (b0prepare1After offset) (b0prepare2Output offset) (b0prepare2After offset)
      (b0prepare2Operations offset) := checked _ _ _ _ (b0prepare2Returns offset)

theorem b0prepare3Returns (offset : Nat) :
    Returns (b0prepare3Action offset) (b0prepare2After offset) (b0prepare3Output offset) (b0prepare3After offset) := by
  multiblock_unfold b0prepare3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare3Checked (offset : Nat) :
    Checked id (b0prepare3Action offset) (b0prepare2After offset) (b0prepare3Output offset) (b0prepare3After offset)
      (b0prepare3Operations offset) := checked _ _ _ _ (b0prepare3Returns offset)

theorem b0prepare4Returns (offset : Nat) :
    Returns (b0prepare4Action offset) (b0prepare3After offset) (b0prepare4Output offset) (b0prepare4After offset) := by
  multiblock_unfold b0prepare4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare4Checked (offset : Nat) :
    Checked id (b0prepare4Action offset) (b0prepare3After offset) (b0prepare4Output offset) (b0prepare4After offset)
      (b0prepare4Operations offset) := checked _ _ _ _ (b0prepare4Returns offset)

theorem b0prepare5Returns (offset : Nat) :
    Returns (b0prepare5Action offset) (b0prepare4After offset) (b0prepare5Output offset) (b0prepare5After offset) := by
  multiblock_unfold b0prepare5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare5Checked (offset : Nat) :
    Checked id (b0prepare5Action offset) (b0prepare4After offset) (b0prepare5Output offset) (b0prepare5After offset)
      (b0prepare5Operations offset) := checked _ _ _ _ (b0prepare5Returns offset)

theorem b0prepare6Returns (offset : Nat) :
    Returns (b0prepare6Action offset) (b0prepare5After offset) (b0prepare6Output offset) (b0prepare6After offset) := by
  multiblock_unfold b0prepare6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare6Checked (offset : Nat) :
    Checked id (b0prepare6Action offset) (b0prepare5After offset) (b0prepare6Output offset) (b0prepare6After offset)
      (b0prepare6Operations offset) := checked _ _ _ _ (b0prepare6Returns offset)

theorem b0prepare7Returns (offset : Nat) :
    Returns (b0prepare7Action offset) (b0prepare6After offset) (b0prepare7Output offset) (b0prepare7After offset) := by
  multiblock_unfold b0prepare7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare7Checked (offset : Nat) :
    Checked id (b0prepare7Action offset) (b0prepare6After offset) (b0prepare7Output offset) (b0prepare7After offset)
      (b0prepare7Operations offset) := checked _ _ _ _ (b0prepare7Returns offset)

theorem b0prepare8Returns (offset : Nat) :
    Returns (b0prepare8Action offset) (b0prepare7After offset) (b0prepare8Output offset) (b0prepare8After offset) := by
  multiblock_unfold b0prepare8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare8Checked (offset : Nat) :
    Checked id (b0prepare8Action offset) (b0prepare7After offset) (b0prepare8Output offset) (b0prepare8After offset)
      (b0prepare8Operations offset) := checked _ _ _ _ (b0prepare8Returns offset)

theorem b0prepare9Returns (offset : Nat) :
    Returns (b0prepare9Action offset) (b0prepare8After offset) (b0prepare9Output offset) (b0prepare9After offset) := by
  multiblock_unfold b0prepare9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare9Checked (offset : Nat) :
    Checked id (b0prepare9Action offset) (b0prepare8After offset) (b0prepare9Output offset) (b0prepare9After offset)
      (b0prepare9Operations offset) := checked _ _ _ _ (b0prepare9Returns offset)

theorem b0prepare10Returns (offset : Nat) :
    Returns (b0prepare10Action offset) (b0prepare9After offset) (b0prepare10Output offset) (b0prepare10After offset) := by
  multiblock_unfold b0prepare10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare10Checked (offset : Nat) :
    Checked id (b0prepare10Action offset) (b0prepare9After offset) (b0prepare10Output offset) (b0prepare10After offset)
      (b0prepare10Operations offset) := checked _ _ _ _ (b0prepare10Returns offset)

theorem b0prepare11Returns (offset : Nat) :
    Returns (b0prepare11Action offset) (b0prepare10After offset) (b0prepare11Output offset) (b0prepare11After offset) := by
  multiblock_unfold b0prepare11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare11Checked (offset : Nat) :
    Checked id (b0prepare11Action offset) (b0prepare10After offset) (b0prepare11Output offset) (b0prepare11After offset)
      (b0prepare11Operations offset) := checked _ _ _ _ (b0prepare11Returns offset)

theorem b0prepare12Returns (offset : Nat) :
    Returns (b0prepare12Action offset) (b0prepare11After offset) (b0prepare12Output offset) (b0prepare12After offset) := by
  multiblock_unfold b0prepare12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare12Checked (offset : Nat) :
    Checked id (b0prepare12Action offset) (b0prepare11After offset) (b0prepare12Output offset) (b0prepare12After offset)
      (b0prepare12Operations offset) := checked _ _ _ _ (b0prepare12Returns offset)

theorem b0prepare13Returns (offset : Nat) :
    Returns (b0prepare13Action offset) (b0prepare12After offset) (b0prepare13Output offset) (b0prepare13After offset) := by
  multiblock_unfold b0prepare13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare13Checked (offset : Nat) :
    Checked id (b0prepare13Action offset) (b0prepare12After offset) (b0prepare13Output offset) (b0prepare13After offset)
      (b0prepare13Operations offset) := checked _ _ _ _ (b0prepare13Returns offset)

theorem b0prepare14Returns (offset : Nat) :
    Returns (b0prepare14Action offset) (b0prepare13After offset) (b0prepare14Output offset) (b0prepare14After offset) := by
  multiblock_unfold b0prepare14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare14Checked (offset : Nat) :
    Checked id (b0prepare14Action offset) (b0prepare13After offset) (b0prepare14Output offset) (b0prepare14After offset)
      (b0prepare14Operations offset) := checked _ _ _ _ (b0prepare14Returns offset)

theorem b0prepare15Returns (offset : Nat) :
    Returns (b0prepare15Action offset) (b0prepare14After offset) (b0prepare15Output offset) (b0prepare15After offset) := by
  multiblock_unfold b0prepare15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0prepare15Checked (offset : Nat) :
    Checked id (b0prepare15Action offset) (b0prepare14After offset) (b0prepare15Output offset) (b0prepare15After offset)
      (b0prepare15Operations offset) := checked _ _ _ _ (b0prepare15Returns offset)

theorem b0expand16Returns (offset : Nat) :
    Returns (b0expand16Action offset) (b0prepare15After offset) (b0expand16Output offset) (b0expand16After offset) := by
  multiblock_unfold b0expand16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand16Checked (offset : Nat) :
    Checked id (b0expand16Action offset) (b0prepare15After offset) (b0expand16Output offset) (b0expand16After offset)
      (b0expand16Operations offset) := checked _ _ _ _ (b0expand16Returns offset)

theorem b0expand17Returns (offset : Nat) :
    Returns (b0expand17Action offset) (b0expand16After offset) (b0expand17Output offset) (b0expand17After offset) := by
  multiblock_unfold b0expand17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand17Checked (offset : Nat) :
    Checked id (b0expand17Action offset) (b0expand16After offset) (b0expand17Output offset) (b0expand17After offset)
      (b0expand17Operations offset) := checked _ _ _ _ (b0expand17Returns offset)

theorem b0expand18Returns (offset : Nat) :
    Returns (b0expand18Action offset) (b0expand17After offset) (b0expand18Output offset) (b0expand18After offset) := by
  multiblock_unfold b0expand18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand18Checked (offset : Nat) :
    Checked id (b0expand18Action offset) (b0expand17After offset) (b0expand18Output offset) (b0expand18After offset)
      (b0expand18Operations offset) := checked _ _ _ _ (b0expand18Returns offset)

theorem b0expand19Returns (offset : Nat) :
    Returns (b0expand19Action offset) (b0expand18After offset) (b0expand19Output offset) (b0expand19After offset) := by
  multiblock_unfold b0expand19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand19Checked (offset : Nat) :
    Checked id (b0expand19Action offset) (b0expand18After offset) (b0expand19Output offset) (b0expand19After offset)
      (b0expand19Operations offset) := checked _ _ _ _ (b0expand19Returns offset)

theorem b0expand20Returns (offset : Nat) :
    Returns (b0expand20Action offset) (b0expand19After offset) (b0expand20Output offset) (b0expand20After offset) := by
  multiblock_unfold b0expand20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand20Checked (offset : Nat) :
    Checked id (b0expand20Action offset) (b0expand19After offset) (b0expand20Output offset) (b0expand20After offset)
      (b0expand20Operations offset) := checked _ _ _ _ (b0expand20Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
