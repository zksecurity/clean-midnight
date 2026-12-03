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

-- group 10
theorem b1round52Returns (offset : Nat) :
    Returns (b1round52Action offset) (b1round51After offset) (b1round52Output offset) (b1round52After offset) := by
  multiblock_unfold b1round52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round52Checked (offset : Nat) :
    Checked id (b1round52Action offset) (b1round51After offset) (b1round52Output offset) (b1round52After offset)
      (b1round52Operations offset) := checked _ _ _ _ (b1round52Returns offset)

theorem b1round53Returns (offset : Nat) :
    Returns (b1round53Action offset) (b1round52After offset) (b1round53Output offset) (b1round53After offset) := by
  multiblock_unfold b1round53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round53Checked (offset : Nat) :
    Checked id (b1round53Action offset) (b1round52After offset) (b1round53Output offset) (b1round53After offset)
      (b1round53Operations offset) := checked _ _ _ _ (b1round53Returns offset)

theorem b1round54Returns (offset : Nat) :
    Returns (b1round54Action offset) (b1round53After offset) (b1round54Output offset) (b1round54After offset) := by
  multiblock_unfold b1round54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round54Checked (offset : Nat) :
    Checked id (b1round54Action offset) (b1round53After offset) (b1round54Output offset) (b1round54After offset)
      (b1round54Operations offset) := checked _ _ _ _ (b1round54Returns offset)

theorem b1round55Returns (offset : Nat) :
    Returns (b1round55Action offset) (b1round54After offset) (b1round55Output offset) (b1round55After offset) := by
  multiblock_unfold b1round55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round55Checked (offset : Nat) :
    Checked id (b1round55Action offset) (b1round54After offset) (b1round55Output offset) (b1round55After offset)
      (b1round55Operations offset) := checked _ _ _ _ (b1round55Returns offset)

theorem b1round56Returns (offset : Nat) :
    Returns (b1round56Action offset) (b1round55After offset) (b1round56Output offset) (b1round56After offset) := by
  multiblock_unfold b1round56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round56Checked (offset : Nat) :
    Checked id (b1round56Action offset) (b1round55After offset) (b1round56Output offset) (b1round56After offset)
      (b1round56Operations offset) := checked _ _ _ _ (b1round56Returns offset)

theorem b1round57Returns (offset : Nat) :
    Returns (b1round57Action offset) (b1round56After offset) (b1round57Output offset) (b1round57After offset) := by
  multiblock_unfold b1round57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round57Checked (offset : Nat) :
    Checked id (b1round57Action offset) (b1round56After offset) (b1round57Output offset) (b1round57After offset)
      (b1round57Operations offset) := checked _ _ _ _ (b1round57Returns offset)

theorem b1round58Returns (offset : Nat) :
    Returns (b1round58Action offset) (b1round57After offset) (b1round58Output offset) (b1round58After offset) := by
  multiblock_unfold b1round58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round58Checked (offset : Nat) :
    Checked id (b1round58Action offset) (b1round57After offset) (b1round58Output offset) (b1round58After offset)
      (b1round58Operations offset) := checked _ _ _ _ (b1round58Returns offset)

theorem b1round59Returns (offset : Nat) :
    Returns (b1round59Action offset) (b1round58After offset) (b1round59Output offset) (b1round59After offset) := by
  multiblock_unfold b1round59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round59Checked (offset : Nat) :
    Checked id (b1round59Action offset) (b1round58After offset) (b1round59Output offset) (b1round59After offset)
      (b1round59Operations offset) := checked _ _ _ _ (b1round59Returns offset)

theorem b1round60Returns (offset : Nat) :
    Returns (b1round60Action offset) (b1round59After offset) (b1round60Output offset) (b1round60After offset) := by
  multiblock_unfold b1round60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round60Checked (offset : Nat) :
    Checked id (b1round60Action offset) (b1round59After offset) (b1round60Output offset) (b1round60After offset)
      (b1round60Operations offset) := checked _ _ _ _ (b1round60Returns offset)

theorem b1round61Returns (offset : Nat) :
    Returns (b1round61Action offset) (b1round60After offset) (b1round61Output offset) (b1round61After offset) := by
  multiblock_unfold b1round61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round61Checked (offset : Nat) :
    Checked id (b1round61Action offset) (b1round60After offset) (b1round61Output offset) (b1round61After offset)
      (b1round61Operations offset) := checked _ _ _ _ (b1round61Returns offset)

theorem b1round62Returns (offset : Nat) :
    Returns (b1round62Action offset) (b1round61After offset) (b1round62Output offset) (b1round62After offset) := by
  multiblock_unfold b1round62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round62Checked (offset : Nat) :
    Checked id (b1round62Action offset) (b1round61After offset) (b1round62Output offset) (b1round62After offset)
      (b1round62Operations offset) := checked _ _ _ _ (b1round62Returns offset)

theorem b1round63Returns (offset : Nat) :
    Returns (b1round63Action offset) (b1round62After offset) (b1round63Output offset) (b1round63After offset) := by
  multiblock_unfold b1round63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round63Checked (offset : Nat) :
    Checked id (b1round63Action offset) (b1round62After offset) (b1round63Output offset) (b1round63After offset)
      (b1round63Operations offset) := checked _ _ _ _ (b1round63Returns offset)

theorem b1feedforwardReturns (offset : Nat) :
    Returns (b1feedforwardAction offset) (b1round63After offset) (b1feedforwardOutput offset) (b1feedforwardAfter offset) := by
  multiblock_unfold b1feedforward
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1feedforwardChecked (offset : Nat) :
    Checked id (b1feedforwardAction offset) (b1round63After offset) (b1feedforwardOutput offset) (b1feedforwardAfter offset)
      (b1feedforwardOperations offset) := checked _ _ _ _ (b1feedforwardReturns offset)

theorem b2packingReturns (offset : Nat) :
    Returns (b2packingAction offset) (b1feedforwardAfter offset) (b2packingOutput offset) (b2packingAfter offset) := by
  multiblock_unfold b2packing
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2packingChecked (offset : Nat) :
    Checked id (b2packingAction offset) (b1feedforwardAfter offset) (b2packingOutput offset) (b2packingAfter offset)
      (b2packingOperations offset) := checked _ _ _ _ (b2packingReturns offset)

theorem b2prepare0Returns (offset : Nat) :
    Returns (b2prepare0Action offset) (b2packingAfter offset) (b2prepare0Output offset) (b2prepare0After offset) := by
  multiblock_unfold b2prepare0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare0Checked (offset : Nat) :
    Checked id (b2prepare0Action offset) (b2packingAfter offset) (b2prepare0Output offset) (b2prepare0After offset)
      (b2prepare0Operations offset) := checked _ _ _ _ (b2prepare0Returns offset)

theorem b2prepare1Returns (offset : Nat) :
    Returns (b2prepare1Action offset) (b2prepare0After offset) (b2prepare1Output offset) (b2prepare1After offset) := by
  multiblock_unfold b2prepare1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare1Checked (offset : Nat) :
    Checked id (b2prepare1Action offset) (b2prepare0After offset) (b2prepare1Output offset) (b2prepare1After offset)
      (b2prepare1Operations offset) := checked _ _ _ _ (b2prepare1Returns offset)

theorem b2prepare2Returns (offset : Nat) :
    Returns (b2prepare2Action offset) (b2prepare1After offset) (b2prepare2Output offset) (b2prepare2After offset) := by
  multiblock_unfold b2prepare2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare2Checked (offset : Nat) :
    Checked id (b2prepare2Action offset) (b2prepare1After offset) (b2prepare2Output offset) (b2prepare2After offset)
      (b2prepare2Operations offset) := checked _ _ _ _ (b2prepare2Returns offset)

theorem b2prepare3Returns (offset : Nat) :
    Returns (b2prepare3Action offset) (b2prepare2After offset) (b2prepare3Output offset) (b2prepare3After offset) := by
  multiblock_unfold b2prepare3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare3Checked (offset : Nat) :
    Checked id (b2prepare3Action offset) (b2prepare2After offset) (b2prepare3Output offset) (b2prepare3After offset)
      (b2prepare3Operations offset) := checked _ _ _ _ (b2prepare3Returns offset)

theorem b2prepare4Returns (offset : Nat) :
    Returns (b2prepare4Action offset) (b2prepare3After offset) (b2prepare4Output offset) (b2prepare4After offset) := by
  multiblock_unfold b2prepare4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare4Checked (offset : Nat) :
    Checked id (b2prepare4Action offset) (b2prepare3After offset) (b2prepare4Output offset) (b2prepare4After offset)
      (b2prepare4Operations offset) := checked _ _ _ _ (b2prepare4Returns offset)

theorem b2prepare5Returns (offset : Nat) :
    Returns (b2prepare5Action offset) (b2prepare4After offset) (b2prepare5Output offset) (b2prepare5After offset) := by
  multiblock_unfold b2prepare5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare5Checked (offset : Nat) :
    Checked id (b2prepare5Action offset) (b2prepare4After offset) (b2prepare5Output offset) (b2prepare5After offset)
      (b2prepare5Operations offset) := checked _ _ _ _ (b2prepare5Returns offset)

theorem b2prepare6Returns (offset : Nat) :
    Returns (b2prepare6Action offset) (b2prepare5After offset) (b2prepare6Output offset) (b2prepare6After offset) := by
  multiblock_unfold b2prepare6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare6Checked (offset : Nat) :
    Checked id (b2prepare6Action offset) (b2prepare5After offset) (b2prepare6Output offset) (b2prepare6After offset)
      (b2prepare6Operations offset) := checked _ _ _ _ (b2prepare6Returns offset)

theorem b2prepare7Returns (offset : Nat) :
    Returns (b2prepare7Action offset) (b2prepare6After offset) (b2prepare7Output offset) (b2prepare7After offset) := by
  multiblock_unfold b2prepare7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare7Checked (offset : Nat) :
    Checked id (b2prepare7Action offset) (b2prepare6After offset) (b2prepare7Output offset) (b2prepare7After offset)
      (b2prepare7Operations offset) := checked _ _ _ _ (b2prepare7Returns offset)

theorem b2prepare8Returns (offset : Nat) :
    Returns (b2prepare8Action offset) (b2prepare7After offset) (b2prepare8Output offset) (b2prepare8After offset) := by
  multiblock_unfold b2prepare8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare8Checked (offset : Nat) :
    Checked id (b2prepare8Action offset) (b2prepare7After offset) (b2prepare8Output offset) (b2prepare8After offset)
      (b2prepare8Operations offset) := checked _ _ _ _ (b2prepare8Returns offset)

theorem b2prepare9Returns (offset : Nat) :
    Returns (b2prepare9Action offset) (b2prepare8After offset) (b2prepare9Output offset) (b2prepare9After offset) := by
  multiblock_unfold b2prepare9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare9Checked (offset : Nat) :
    Checked id (b2prepare9Action offset) (b2prepare8After offset) (b2prepare9Output offset) (b2prepare9After offset)
      (b2prepare9Operations offset) := checked _ _ _ _ (b2prepare9Returns offset)

theorem b2prepare10Returns (offset : Nat) :
    Returns (b2prepare10Action offset) (b2prepare9After offset) (b2prepare10Output offset) (b2prepare10After offset) := by
  multiblock_unfold b2prepare10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare10Checked (offset : Nat) :
    Checked id (b2prepare10Action offset) (b2prepare9After offset) (b2prepare10Output offset) (b2prepare10After offset)
      (b2prepare10Operations offset) := checked _ _ _ _ (b2prepare10Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
