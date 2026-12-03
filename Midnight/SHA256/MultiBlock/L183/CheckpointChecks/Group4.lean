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

-- group 4
theorem b0round32Returns (offset : Nat) :
    Returns (b0round32Action offset) (b0round31After offset) (b0round32Output offset) (b0round32After offset) := by
  multiblock_unfold b0round32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round32Checked (offset : Nat) :
    Checked id (b0round32Action offset) (b0round31After offset) (b0round32Output offset) (b0round32After offset)
      (b0round32Operations offset) := checked _ _ _ _ (b0round32Returns offset)

theorem b0round33Returns (offset : Nat) :
    Returns (b0round33Action offset) (b0round32After offset) (b0round33Output offset) (b0round33After offset) := by
  multiblock_unfold b0round33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round33Checked (offset : Nat) :
    Checked id (b0round33Action offset) (b0round32After offset) (b0round33Output offset) (b0round33After offset)
      (b0round33Operations offset) := checked _ _ _ _ (b0round33Returns offset)

theorem b0round34Returns (offset : Nat) :
    Returns (b0round34Action offset) (b0round33After offset) (b0round34Output offset) (b0round34After offset) := by
  multiblock_unfold b0round34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round34Checked (offset : Nat) :
    Checked id (b0round34Action offset) (b0round33After offset) (b0round34Output offset) (b0round34After offset)
      (b0round34Operations offset) := checked _ _ _ _ (b0round34Returns offset)

theorem b0round35Returns (offset : Nat) :
    Returns (b0round35Action offset) (b0round34After offset) (b0round35Output offset) (b0round35After offset) := by
  multiblock_unfold b0round35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round35Checked (offset : Nat) :
    Checked id (b0round35Action offset) (b0round34After offset) (b0round35Output offset) (b0round35After offset)
      (b0round35Operations offset) := checked _ _ _ _ (b0round35Returns offset)

theorem b0round36Returns (offset : Nat) :
    Returns (b0round36Action offset) (b0round35After offset) (b0round36Output offset) (b0round36After offset) := by
  multiblock_unfold b0round36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round36Checked (offset : Nat) :
    Checked id (b0round36Action offset) (b0round35After offset) (b0round36Output offset) (b0round36After offset)
      (b0round36Operations offset) := checked _ _ _ _ (b0round36Returns offset)

theorem b0round37Returns (offset : Nat) :
    Returns (b0round37Action offset) (b0round36After offset) (b0round37Output offset) (b0round37After offset) := by
  multiblock_unfold b0round37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round37Checked (offset : Nat) :
    Checked id (b0round37Action offset) (b0round36After offset) (b0round37Output offset) (b0round37After offset)
      (b0round37Operations offset) := checked _ _ _ _ (b0round37Returns offset)

theorem b0round38Returns (offset : Nat) :
    Returns (b0round38Action offset) (b0round37After offset) (b0round38Output offset) (b0round38After offset) := by
  multiblock_unfold b0round38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round38Checked (offset : Nat) :
    Checked id (b0round38Action offset) (b0round37After offset) (b0round38Output offset) (b0round38After offset)
      (b0round38Operations offset) := checked _ _ _ _ (b0round38Returns offset)

theorem b0round39Returns (offset : Nat) :
    Returns (b0round39Action offset) (b0round38After offset) (b0round39Output offset) (b0round39After offset) := by
  multiblock_unfold b0round39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round39Checked (offset : Nat) :
    Checked id (b0round39Action offset) (b0round38After offset) (b0round39Output offset) (b0round39After offset)
      (b0round39Operations offset) := checked _ _ _ _ (b0round39Returns offset)

theorem b0round40Returns (offset : Nat) :
    Returns (b0round40Action offset) (b0round39After offset) (b0round40Output offset) (b0round40After offset) := by
  multiblock_unfold b0round40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round40Checked (offset : Nat) :
    Checked id (b0round40Action offset) (b0round39After offset) (b0round40Output offset) (b0round40After offset)
      (b0round40Operations offset) := checked _ _ _ _ (b0round40Returns offset)

theorem b0round41Returns (offset : Nat) :
    Returns (b0round41Action offset) (b0round40After offset) (b0round41Output offset) (b0round41After offset) := by
  multiblock_unfold b0round41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round41Checked (offset : Nat) :
    Checked id (b0round41Action offset) (b0round40After offset) (b0round41Output offset) (b0round41After offset)
      (b0round41Operations offset) := checked _ _ _ _ (b0round41Returns offset)

theorem b0round42Returns (offset : Nat) :
    Returns (b0round42Action offset) (b0round41After offset) (b0round42Output offset) (b0round42After offset) := by
  multiblock_unfold b0round42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round42Checked (offset : Nat) :
    Checked id (b0round42Action offset) (b0round41After offset) (b0round42Output offset) (b0round42After offset)
      (b0round42Operations offset) := checked _ _ _ _ (b0round42Returns offset)

theorem b0round43Returns (offset : Nat) :
    Returns (b0round43Action offset) (b0round42After offset) (b0round43Output offset) (b0round43After offset) := by
  multiblock_unfold b0round43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round43Checked (offset : Nat) :
    Checked id (b0round43Action offset) (b0round42After offset) (b0round43Output offset) (b0round43After offset)
      (b0round43Operations offset) := checked _ _ _ _ (b0round43Returns offset)

theorem b0round44Returns (offset : Nat) :
    Returns (b0round44Action offset) (b0round43After offset) (b0round44Output offset) (b0round44After offset) := by
  multiblock_unfold b0round44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round44Checked (offset : Nat) :
    Checked id (b0round44Action offset) (b0round43After offset) (b0round44Output offset) (b0round44After offset)
      (b0round44Operations offset) := checked _ _ _ _ (b0round44Returns offset)

theorem b0round45Returns (offset : Nat) :
    Returns (b0round45Action offset) (b0round44After offset) (b0round45Output offset) (b0round45After offset) := by
  multiblock_unfold b0round45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round45Checked (offset : Nat) :
    Checked id (b0round45Action offset) (b0round44After offset) (b0round45Output offset) (b0round45After offset)
      (b0round45Operations offset) := checked _ _ _ _ (b0round45Returns offset)

theorem b0round46Returns (offset : Nat) :
    Returns (b0round46Action offset) (b0round45After offset) (b0round46Output offset) (b0round46After offset) := by
  multiblock_unfold b0round46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round46Checked (offset : Nat) :
    Checked id (b0round46Action offset) (b0round45After offset) (b0round46Output offset) (b0round46After offset)
      (b0round46Operations offset) := checked _ _ _ _ (b0round46Returns offset)

theorem b0round47Returns (offset : Nat) :
    Returns (b0round47Action offset) (b0round46After offset) (b0round47Output offset) (b0round47After offset) := by
  multiblock_unfold b0round47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round47Checked (offset : Nat) :
    Checked id (b0round47Action offset) (b0round46After offset) (b0round47Output offset) (b0round47After offset)
      (b0round47Operations offset) := checked _ _ _ _ (b0round47Returns offset)

theorem b0round48Returns (offset : Nat) :
    Returns (b0round48Action offset) (b0round47After offset) (b0round48Output offset) (b0round48After offset) := by
  multiblock_unfold b0round48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round48Checked (offset : Nat) :
    Checked id (b0round48Action offset) (b0round47After offset) (b0round48Output offset) (b0round48After offset)
      (b0round48Operations offset) := checked _ _ _ _ (b0round48Returns offset)

theorem b0round49Returns (offset : Nat) :
    Returns (b0round49Action offset) (b0round48After offset) (b0round49Output offset) (b0round49After offset) := by
  multiblock_unfold b0round49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round49Checked (offset : Nat) :
    Checked id (b0round49Action offset) (b0round48After offset) (b0round49Output offset) (b0round49After offset)
      (b0round49Operations offset) := checked _ _ _ _ (b0round49Returns offset)

theorem b0round50Returns (offset : Nat) :
    Returns (b0round50Action offset) (b0round49After offset) (b0round50Output offset) (b0round50After offset) := by
  multiblock_unfold b0round50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round50Checked (offset : Nat) :
    Checked id (b0round50Action offset) (b0round49After offset) (b0round50Output offset) (b0round50After offset)
      (b0round50Operations offset) := checked _ _ _ _ (b0round50Returns offset)

theorem b0round51Returns (offset : Nat) :
    Returns (b0round51Action offset) (b0round50After offset) (b0round51Output offset) (b0round51After offset) := by
  multiblock_unfold b0round51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round51Checked (offset : Nat) :
    Checked id (b0round51Action offset) (b0round50After offset) (b0round51Output offset) (b0round51After offset)
      (b0round51Operations offset) := checked _ _ _ _ (b0round51Returns offset)

theorem b0round52Returns (offset : Nat) :
    Returns (b0round52Action offset) (b0round51After offset) (b0round52Output offset) (b0round52After offset) := by
  multiblock_unfold b0round52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round52Checked (offset : Nat) :
    Checked id (b0round52Action offset) (b0round51After offset) (b0round52Output offset) (b0round52After offset)
      (b0round52Operations offset) := checked _ _ _ _ (b0round52Returns offset)

theorem b0round53Returns (offset : Nat) :
    Returns (b0round53Action offset) (b0round52After offset) (b0round53Output offset) (b0round53After offset) := by
  multiblock_unfold b0round53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round53Checked (offset : Nat) :
    Checked id (b0round53Action offset) (b0round52After offset) (b0round53Output offset) (b0round53After offset)
      (b0round53Operations offset) := checked _ _ _ _ (b0round53Returns offset)

theorem b0round54Returns (offset : Nat) :
    Returns (b0round54Action offset) (b0round53After offset) (b0round54Output offset) (b0round54After offset) := by
  multiblock_unfold b0round54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round54Checked (offset : Nat) :
    Checked id (b0round54Action offset) (b0round53After offset) (b0round54Output offset) (b0round54After offset)
      (b0round54Operations offset) := checked _ _ _ _ (b0round54Returns offset)

theorem b0round55Returns (offset : Nat) :
    Returns (b0round55Action offset) (b0round54After offset) (b0round55Output offset) (b0round55After offset) := by
  multiblock_unfold b0round55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round55Checked (offset : Nat) :
    Checked id (b0round55Action offset) (b0round54After offset) (b0round55Output offset) (b0round55After offset)
      (b0round55Operations offset) := checked _ _ _ _ (b0round55Returns offset)

theorem b0round56Returns (offset : Nat) :
    Returns (b0round56Action offset) (b0round55After offset) (b0round56Output offset) (b0round56After offset) := by
  multiblock_unfold b0round56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round56Checked (offset : Nat) :
    Checked id (b0round56Action offset) (b0round55After offset) (b0round56Output offset) (b0round56After offset)
      (b0round56Operations offset) := checked _ _ _ _ (b0round56Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
