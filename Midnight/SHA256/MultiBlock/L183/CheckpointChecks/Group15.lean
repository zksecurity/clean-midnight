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

-- group 15
theorem b2round47Returns (offset : Nat) :
    Returns (b2round47Action offset) (b2round46After offset) (b2round47Output offset) (b2round47After offset) := by
  multiblock_unfold b2round47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round47Checked (offset : Nat) :
    Checked id (b2round47Action offset) (b2round46After offset) (b2round47Output offset) (b2round47After offset)
      (b2round47Operations offset) := checked _ _ _ _ (b2round47Returns offset)

theorem b2round48Returns (offset : Nat) :
    Returns (b2round48Action offset) (b2round47After offset) (b2round48Output offset) (b2round48After offset) := by
  multiblock_unfold b2round48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round48Checked (offset : Nat) :
    Checked id (b2round48Action offset) (b2round47After offset) (b2round48Output offset) (b2round48After offset)
      (b2round48Operations offset) := checked _ _ _ _ (b2round48Returns offset)

theorem b2round49Returns (offset : Nat) :
    Returns (b2round49Action offset) (b2round48After offset) (b2round49Output offset) (b2round49After offset) := by
  multiblock_unfold b2round49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round49Checked (offset : Nat) :
    Checked id (b2round49Action offset) (b2round48After offset) (b2round49Output offset) (b2round49After offset)
      (b2round49Operations offset) := checked _ _ _ _ (b2round49Returns offset)

theorem b2round50Returns (offset : Nat) :
    Returns (b2round50Action offset) (b2round49After offset) (b2round50Output offset) (b2round50After offset) := by
  multiblock_unfold b2round50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round50Checked (offset : Nat) :
    Checked id (b2round50Action offset) (b2round49After offset) (b2round50Output offset) (b2round50After offset)
      (b2round50Operations offset) := checked _ _ _ _ (b2round50Returns offset)

theorem b2round51Returns (offset : Nat) :
    Returns (b2round51Action offset) (b2round50After offset) (b2round51Output offset) (b2round51After offset) := by
  multiblock_unfold b2round51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round51Checked (offset : Nat) :
    Checked id (b2round51Action offset) (b2round50After offset) (b2round51Output offset) (b2round51After offset)
      (b2round51Operations offset) := checked _ _ _ _ (b2round51Returns offset)

theorem b2round52Returns (offset : Nat) :
    Returns (b2round52Action offset) (b2round51After offset) (b2round52Output offset) (b2round52After offset) := by
  multiblock_unfold b2round52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round52Checked (offset : Nat) :
    Checked id (b2round52Action offset) (b2round51After offset) (b2round52Output offset) (b2round52After offset)
      (b2round52Operations offset) := checked _ _ _ _ (b2round52Returns offset)

theorem b2round53Returns (offset : Nat) :
    Returns (b2round53Action offset) (b2round52After offset) (b2round53Output offset) (b2round53After offset) := by
  multiblock_unfold b2round53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round53Checked (offset : Nat) :
    Checked id (b2round53Action offset) (b2round52After offset) (b2round53Output offset) (b2round53After offset)
      (b2round53Operations offset) := checked _ _ _ _ (b2round53Returns offset)

theorem b2round54Returns (offset : Nat) :
    Returns (b2round54Action offset) (b2round53After offset) (b2round54Output offset) (b2round54After offset) := by
  multiblock_unfold b2round54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round54Checked (offset : Nat) :
    Checked id (b2round54Action offset) (b2round53After offset) (b2round54Output offset) (b2round54After offset)
      (b2round54Operations offset) := checked _ _ _ _ (b2round54Returns offset)

theorem b2round55Returns (offset : Nat) :
    Returns (b2round55Action offset) (b2round54After offset) (b2round55Output offset) (b2round55After offset) := by
  multiblock_unfold b2round55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round55Checked (offset : Nat) :
    Checked id (b2round55Action offset) (b2round54After offset) (b2round55Output offset) (b2round55After offset)
      (b2round55Operations offset) := checked _ _ _ _ (b2round55Returns offset)

theorem b2round56Returns (offset : Nat) :
    Returns (b2round56Action offset) (b2round55After offset) (b2round56Output offset) (b2round56After offset) := by
  multiblock_unfold b2round56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round56Checked (offset : Nat) :
    Checked id (b2round56Action offset) (b2round55After offset) (b2round56Output offset) (b2round56After offset)
      (b2round56Operations offset) := checked _ _ _ _ (b2round56Returns offset)

theorem b2round57Returns (offset : Nat) :
    Returns (b2round57Action offset) (b2round56After offset) (b2round57Output offset) (b2round57After offset) := by
  multiblock_unfold b2round57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round57Checked (offset : Nat) :
    Checked id (b2round57Action offset) (b2round56After offset) (b2round57Output offset) (b2round57After offset)
      (b2round57Operations offset) := checked _ _ _ _ (b2round57Returns offset)

theorem b2round58Returns (offset : Nat) :
    Returns (b2round58Action offset) (b2round57After offset) (b2round58Output offset) (b2round58After offset) := by
  multiblock_unfold b2round58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round58Checked (offset : Nat) :
    Checked id (b2round58Action offset) (b2round57After offset) (b2round58Output offset) (b2round58After offset)
      (b2round58Operations offset) := checked _ _ _ _ (b2round58Returns offset)

theorem b2round59Returns (offset : Nat) :
    Returns (b2round59Action offset) (b2round58After offset) (b2round59Output offset) (b2round59After offset) := by
  multiblock_unfold b2round59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round59Checked (offset : Nat) :
    Checked id (b2round59Action offset) (b2round58After offset) (b2round59Output offset) (b2round59After offset)
      (b2round59Operations offset) := checked _ _ _ _ (b2round59Returns offset)

theorem b2round60Returns (offset : Nat) :
    Returns (b2round60Action offset) (b2round59After offset) (b2round60Output offset) (b2round60After offset) := by
  multiblock_unfold b2round60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round60Checked (offset : Nat) :
    Checked id (b2round60Action offset) (b2round59After offset) (b2round60Output offset) (b2round60After offset)
      (b2round60Operations offset) := checked _ _ _ _ (b2round60Returns offset)

theorem b2round61Returns (offset : Nat) :
    Returns (b2round61Action offset) (b2round60After offset) (b2round61Output offset) (b2round61After offset) := by
  multiblock_unfold b2round61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round61Checked (offset : Nat) :
    Checked id (b2round61Action offset) (b2round60After offset) (b2round61Output offset) (b2round61After offset)
      (b2round61Operations offset) := checked _ _ _ _ (b2round61Returns offset)

theorem b2round62Returns (offset : Nat) :
    Returns (b2round62Action offset) (b2round61After offset) (b2round62Output offset) (b2round62After offset) := by
  multiblock_unfold b2round62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round62Checked (offset : Nat) :
    Checked id (b2round62Action offset) (b2round61After offset) (b2round62Output offset) (b2round62After offset)
      (b2round62Operations offset) := checked _ _ _ _ (b2round62Returns offset)

theorem b2round63Returns (offset : Nat) :
    Returns (b2round63Action offset) (b2round62After offset) (b2round63Output offset) (b2round63After offset) := by
  multiblock_unfold b2round63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round63Checked (offset : Nat) :
    Checked id (b2round63Action offset) (b2round62After offset) (b2round63Output offset) (b2round63After offset)
      (b2round63Operations offset) := checked _ _ _ _ (b2round63Returns offset)

theorem b2feedforwardReturns (offset : Nat) :
    Returns (b2feedforwardAction offset) (b2round63After offset) (b2feedforwardOutput offset) (b2feedforwardAfter offset) := by
  multiblock_unfold b2feedforward
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2feedforwardChecked (offset : Nat) :
    Checked id (b2feedforwardAction offset) (b2round63After offset) (b2feedforwardOutput offset) (b2feedforwardAfter offset)
      (b2feedforwardOperations offset) := checked _ _ _ _ (b2feedforwardReturns offset)

theorem serialize0Returns (offset : Nat) :
    Returns (serialize0Action offset) (b2feedforwardAfter offset) (serialize0Output offset) (serialize0After offset) := by
  multiblock_unfold serialize0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize0Checked (offset : Nat) :
    Checked id (serialize0Action offset) (b2feedforwardAfter offset) (serialize0Output offset) (serialize0After offset)
      (serialize0Operations offset) := checked _ _ _ _ (serialize0Returns offset)

theorem serialize1Returns (offset : Nat) :
    Returns (serialize1Action offset) (serialize0After offset) (serialize1Output offset) (serialize1After offset) := by
  multiblock_unfold serialize1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize1Checked (offset : Nat) :
    Checked id (serialize1Action offset) (serialize0After offset) (serialize1Output offset) (serialize1After offset)
      (serialize1Operations offset) := checked _ _ _ _ (serialize1Returns offset)

theorem serialize2Returns (offset : Nat) :
    Returns (serialize2Action offset) (serialize1After offset) (serialize2Output offset) (serialize2After offset) := by
  multiblock_unfold serialize2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize2Checked (offset : Nat) :
    Checked id (serialize2Action offset) (serialize1After offset) (serialize2Output offset) (serialize2After offset)
      (serialize2Operations offset) := checked _ _ _ _ (serialize2Returns offset)

theorem serialize3Returns (offset : Nat) :
    Returns (serialize3Action offset) (serialize2After offset) (serialize3Output offset) (serialize3After offset) := by
  multiblock_unfold serialize3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize3Checked (offset : Nat) :
    Checked id (serialize3Action offset) (serialize2After offset) (serialize3Output offset) (serialize3After offset)
      (serialize3Operations offset) := checked _ _ _ _ (serialize3Returns offset)

theorem serialize4Returns (offset : Nat) :
    Returns (serialize4Action offset) (serialize3After offset) (serialize4Output offset) (serialize4After offset) := by
  multiblock_unfold serialize4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize4Checked (offset : Nat) :
    Checked id (serialize4Action offset) (serialize3After offset) (serialize4Output offset) (serialize4After offset)
      (serialize4Operations offset) := checked _ _ _ _ (serialize4Returns offset)

theorem serialize5Returns (offset : Nat) :
    Returns (serialize5Action offset) (serialize4After offset) (serialize5Output offset) (serialize5After offset) := by
  multiblock_unfold serialize5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize5Checked (offset : Nat) :
    Checked id (serialize5Action offset) (serialize4After offset) (serialize5Output offset) (serialize5After offset)
      (serialize5Operations offset) := checked _ _ _ _ (serialize5Returns offset)

theorem serialize6Returns (offset : Nat) :
    Returns (serialize6Action offset) (serialize5After offset) (serialize6Output offset) (serialize6After offset) := by
  multiblock_unfold serialize6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem serialize6Checked (offset : Nat) :
    Checked id (serialize6Action offset) (serialize5After offset) (serialize6Output offset) (serialize6After offset)
      (serialize6Operations offset) := checked _ _ _ _ (serialize6Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
