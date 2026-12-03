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

-- group 5
theorem b0round57Returns (offset : Nat) :
    Returns (b0round57Action offset) (b0round56After offset) (b0round57Output offset) (b0round57After offset) := by
  multiblock_unfold b0round57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round57Checked (offset : Nat) :
    Checked id (b0round57Action offset) (b0round56After offset) (b0round57Output offset) (b0round57After offset)
      (b0round57Operations offset) := checked _ _ _ _ (b0round57Returns offset)

theorem b0round58Returns (offset : Nat) :
    Returns (b0round58Action offset) (b0round57After offset) (b0round58Output offset) (b0round58After offset) := by
  multiblock_unfold b0round58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round58Checked (offset : Nat) :
    Checked id (b0round58Action offset) (b0round57After offset) (b0round58Output offset) (b0round58After offset)
      (b0round58Operations offset) := checked _ _ _ _ (b0round58Returns offset)

theorem b0round59Returns (offset : Nat) :
    Returns (b0round59Action offset) (b0round58After offset) (b0round59Output offset) (b0round59After offset) := by
  multiblock_unfold b0round59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round59Checked (offset : Nat) :
    Checked id (b0round59Action offset) (b0round58After offset) (b0round59Output offset) (b0round59After offset)
      (b0round59Operations offset) := checked _ _ _ _ (b0round59Returns offset)

theorem b0round60Returns (offset : Nat) :
    Returns (b0round60Action offset) (b0round59After offset) (b0round60Output offset) (b0round60After offset) := by
  multiblock_unfold b0round60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round60Checked (offset : Nat) :
    Checked id (b0round60Action offset) (b0round59After offset) (b0round60Output offset) (b0round60After offset)
      (b0round60Operations offset) := checked _ _ _ _ (b0round60Returns offset)

theorem b0round61Returns (offset : Nat) :
    Returns (b0round61Action offset) (b0round60After offset) (b0round61Output offset) (b0round61After offset) := by
  multiblock_unfold b0round61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round61Checked (offset : Nat) :
    Checked id (b0round61Action offset) (b0round60After offset) (b0round61Output offset) (b0round61After offset)
      (b0round61Operations offset) := checked _ _ _ _ (b0round61Returns offset)

theorem b0round62Returns (offset : Nat) :
    Returns (b0round62Action offset) (b0round61After offset) (b0round62Output offset) (b0round62After offset) := by
  multiblock_unfold b0round62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round62Checked (offset : Nat) :
    Checked id (b0round62Action offset) (b0round61After offset) (b0round62Output offset) (b0round62After offset)
      (b0round62Operations offset) := checked _ _ _ _ (b0round62Returns offset)

theorem b0round63Returns (offset : Nat) :
    Returns (b0round63Action offset) (b0round62After offset) (b0round63Output offset) (b0round63After offset) := by
  multiblock_unfold b0round63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round63Checked (offset : Nat) :
    Checked id (b0round63Action offset) (b0round62After offset) (b0round63Output offset) (b0round63After offset)
      (b0round63Operations offset) := checked _ _ _ _ (b0round63Returns offset)

theorem b0feedforwardReturns (offset : Nat) :
    Returns (b0feedforwardAction offset) (b0round63After offset) (b0feedforwardOutput offset) (b0feedforwardAfter offset) := by
  multiblock_unfold b0feedforward
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0feedforwardChecked (offset : Nat) :
    Checked id (b0feedforwardAction offset) (b0round63After offset) (b0feedforwardOutput offset) (b0feedforwardAfter offset)
      (b0feedforwardOperations offset) := checked _ _ _ _ (b0feedforwardReturns offset)

theorem b1packingReturns (offset : Nat) :
    Returns (b1packingAction offset) (b0feedforwardAfter offset) (b1packingOutput offset) (b1packingAfter offset) := by
  multiblock_unfold b1packing
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1packingChecked (offset : Nat) :
    Checked id (b1packingAction offset) (b0feedforwardAfter offset) (b1packingOutput offset) (b1packingAfter offset)
      (b1packingOperations offset) := checked _ _ _ _ (b1packingReturns offset)

theorem b1prepare0Returns (offset : Nat) :
    Returns (b1prepare0Action offset) (b1packingAfter offset) (b1prepare0Output offset) (b1prepare0After offset) := by
  multiblock_unfold b1prepare0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare0Checked (offset : Nat) :
    Checked id (b1prepare0Action offset) (b1packingAfter offset) (b1prepare0Output offset) (b1prepare0After offset)
      (b1prepare0Operations offset) := checked _ _ _ _ (b1prepare0Returns offset)

theorem b1prepare1Returns (offset : Nat) :
    Returns (b1prepare1Action offset) (b1prepare0After offset) (b1prepare1Output offset) (b1prepare1After offset) := by
  multiblock_unfold b1prepare1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare1Checked (offset : Nat) :
    Checked id (b1prepare1Action offset) (b1prepare0After offset) (b1prepare1Output offset) (b1prepare1After offset)
      (b1prepare1Operations offset) := checked _ _ _ _ (b1prepare1Returns offset)

theorem b1prepare2Returns (offset : Nat) :
    Returns (b1prepare2Action offset) (b1prepare1After offset) (b1prepare2Output offset) (b1prepare2After offset) := by
  multiblock_unfold b1prepare2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare2Checked (offset : Nat) :
    Checked id (b1prepare2Action offset) (b1prepare1After offset) (b1prepare2Output offset) (b1prepare2After offset)
      (b1prepare2Operations offset) := checked _ _ _ _ (b1prepare2Returns offset)

theorem b1prepare3Returns (offset : Nat) :
    Returns (b1prepare3Action offset) (b1prepare2After offset) (b1prepare3Output offset) (b1prepare3After offset) := by
  multiblock_unfold b1prepare3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare3Checked (offset : Nat) :
    Checked id (b1prepare3Action offset) (b1prepare2After offset) (b1prepare3Output offset) (b1prepare3After offset)
      (b1prepare3Operations offset) := checked _ _ _ _ (b1prepare3Returns offset)

theorem b1prepare4Returns (offset : Nat) :
    Returns (b1prepare4Action offset) (b1prepare3After offset) (b1prepare4Output offset) (b1prepare4After offset) := by
  multiblock_unfold b1prepare4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare4Checked (offset : Nat) :
    Checked id (b1prepare4Action offset) (b1prepare3After offset) (b1prepare4Output offset) (b1prepare4After offset)
      (b1prepare4Operations offset) := checked _ _ _ _ (b1prepare4Returns offset)

theorem b1prepare5Returns (offset : Nat) :
    Returns (b1prepare5Action offset) (b1prepare4After offset) (b1prepare5Output offset) (b1prepare5After offset) := by
  multiblock_unfold b1prepare5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare5Checked (offset : Nat) :
    Checked id (b1prepare5Action offset) (b1prepare4After offset) (b1prepare5Output offset) (b1prepare5After offset)
      (b1prepare5Operations offset) := checked _ _ _ _ (b1prepare5Returns offset)

theorem b1prepare6Returns (offset : Nat) :
    Returns (b1prepare6Action offset) (b1prepare5After offset) (b1prepare6Output offset) (b1prepare6After offset) := by
  multiblock_unfold b1prepare6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare6Checked (offset : Nat) :
    Checked id (b1prepare6Action offset) (b1prepare5After offset) (b1prepare6Output offset) (b1prepare6After offset)
      (b1prepare6Operations offset) := checked _ _ _ _ (b1prepare6Returns offset)

theorem b1prepare7Returns (offset : Nat) :
    Returns (b1prepare7Action offset) (b1prepare6After offset) (b1prepare7Output offset) (b1prepare7After offset) := by
  multiblock_unfold b1prepare7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare7Checked (offset : Nat) :
    Checked id (b1prepare7Action offset) (b1prepare6After offset) (b1prepare7Output offset) (b1prepare7After offset)
      (b1prepare7Operations offset) := checked _ _ _ _ (b1prepare7Returns offset)

theorem b1prepare8Returns (offset : Nat) :
    Returns (b1prepare8Action offset) (b1prepare7After offset) (b1prepare8Output offset) (b1prepare8After offset) := by
  multiblock_unfold b1prepare8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare8Checked (offset : Nat) :
    Checked id (b1prepare8Action offset) (b1prepare7After offset) (b1prepare8Output offset) (b1prepare8After offset)
      (b1prepare8Operations offset) := checked _ _ _ _ (b1prepare8Returns offset)

theorem b1prepare9Returns (offset : Nat) :
    Returns (b1prepare9Action offset) (b1prepare8After offset) (b1prepare9Output offset) (b1prepare9After offset) := by
  multiblock_unfold b1prepare9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare9Checked (offset : Nat) :
    Checked id (b1prepare9Action offset) (b1prepare8After offset) (b1prepare9Output offset) (b1prepare9After offset)
      (b1prepare9Operations offset) := checked _ _ _ _ (b1prepare9Returns offset)

theorem b1prepare10Returns (offset : Nat) :
    Returns (b1prepare10Action offset) (b1prepare9After offset) (b1prepare10Output offset) (b1prepare10After offset) := by
  multiblock_unfold b1prepare10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare10Checked (offset : Nat) :
    Checked id (b1prepare10Action offset) (b1prepare9After offset) (b1prepare10Output offset) (b1prepare10After offset)
      (b1prepare10Operations offset) := checked _ _ _ _ (b1prepare10Returns offset)

theorem b1prepare11Returns (offset : Nat) :
    Returns (b1prepare11Action offset) (b1prepare10After offset) (b1prepare11Output offset) (b1prepare11After offset) := by
  multiblock_unfold b1prepare11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare11Checked (offset : Nat) :
    Checked id (b1prepare11Action offset) (b1prepare10After offset) (b1prepare11Output offset) (b1prepare11After offset)
      (b1prepare11Operations offset) := checked _ _ _ _ (b1prepare11Returns offset)

theorem b1prepare12Returns (offset : Nat) :
    Returns (b1prepare12Action offset) (b1prepare11After offset) (b1prepare12Output offset) (b1prepare12After offset) := by
  multiblock_unfold b1prepare12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare12Checked (offset : Nat) :
    Checked id (b1prepare12Action offset) (b1prepare11After offset) (b1prepare12Output offset) (b1prepare12After offset)
      (b1prepare12Operations offset) := checked _ _ _ _ (b1prepare12Returns offset)

theorem b1prepare13Returns (offset : Nat) :
    Returns (b1prepare13Action offset) (b1prepare12After offset) (b1prepare13Output offset) (b1prepare13After offset) := by
  multiblock_unfold b1prepare13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare13Checked (offset : Nat) :
    Checked id (b1prepare13Action offset) (b1prepare12After offset) (b1prepare13Output offset) (b1prepare13After offset)
      (b1prepare13Operations offset) := checked _ _ _ _ (b1prepare13Returns offset)

theorem b1prepare14Returns (offset : Nat) :
    Returns (b1prepare14Action offset) (b1prepare13After offset) (b1prepare14Output offset) (b1prepare14After offset) := by
  multiblock_unfold b1prepare14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare14Checked (offset : Nat) :
    Checked id (b1prepare14Action offset) (b1prepare13After offset) (b1prepare14Output offset) (b1prepare14After offset)
      (b1prepare14Operations offset) := checked _ _ _ _ (b1prepare14Returns offset)

theorem b1prepare15Returns (offset : Nat) :
    Returns (b1prepare15Action offset) (b1prepare14After offset) (b1prepare15Output offset) (b1prepare15After offset) := by
  multiblock_unfold b1prepare15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1prepare15Checked (offset : Nat) :
    Checked id (b1prepare15Action offset) (b1prepare14After offset) (b1prepare15Output offset) (b1prepare15After offset)
      (b1prepare15Operations offset) := checked _ _ _ _ (b1prepare15Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
