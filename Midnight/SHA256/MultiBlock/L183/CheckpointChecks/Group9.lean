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

-- group 9
theorem b1round27Returns (offset : Nat) :
    Returns (b1round27Action offset) (b1round26After offset) (b1round27Output offset) (b1round27After offset) := by
  multiblock_unfold b1round27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round27Checked (offset : Nat) :
    Checked id (b1round27Action offset) (b1round26After offset) (b1round27Output offset) (b1round27After offset)
      (b1round27Operations offset) := checked _ _ _ _ (b1round27Returns offset)

theorem b1round28Returns (offset : Nat) :
    Returns (b1round28Action offset) (b1round27After offset) (b1round28Output offset) (b1round28After offset) := by
  multiblock_unfold b1round28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round28Checked (offset : Nat) :
    Checked id (b1round28Action offset) (b1round27After offset) (b1round28Output offset) (b1round28After offset)
      (b1round28Operations offset) := checked _ _ _ _ (b1round28Returns offset)

theorem b1round29Returns (offset : Nat) :
    Returns (b1round29Action offset) (b1round28After offset) (b1round29Output offset) (b1round29After offset) := by
  multiblock_unfold b1round29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round29Checked (offset : Nat) :
    Checked id (b1round29Action offset) (b1round28After offset) (b1round29Output offset) (b1round29After offset)
      (b1round29Operations offset) := checked _ _ _ _ (b1round29Returns offset)

theorem b1round30Returns (offset : Nat) :
    Returns (b1round30Action offset) (b1round29After offset) (b1round30Output offset) (b1round30After offset) := by
  multiblock_unfold b1round30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round30Checked (offset : Nat) :
    Checked id (b1round30Action offset) (b1round29After offset) (b1round30Output offset) (b1round30After offset)
      (b1round30Operations offset) := checked _ _ _ _ (b1round30Returns offset)

theorem b1round31Returns (offset : Nat) :
    Returns (b1round31Action offset) (b1round30After offset) (b1round31Output offset) (b1round31After offset) := by
  multiblock_unfold b1round31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round31Checked (offset : Nat) :
    Checked id (b1round31Action offset) (b1round30After offset) (b1round31Output offset) (b1round31After offset)
      (b1round31Operations offset) := checked _ _ _ _ (b1round31Returns offset)

theorem b1round32Returns (offset : Nat) :
    Returns (b1round32Action offset) (b1round31After offset) (b1round32Output offset) (b1round32After offset) := by
  multiblock_unfold b1round32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round32Checked (offset : Nat) :
    Checked id (b1round32Action offset) (b1round31After offset) (b1round32Output offset) (b1round32After offset)
      (b1round32Operations offset) := checked _ _ _ _ (b1round32Returns offset)

theorem b1round33Returns (offset : Nat) :
    Returns (b1round33Action offset) (b1round32After offset) (b1round33Output offset) (b1round33After offset) := by
  multiblock_unfold b1round33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round33Checked (offset : Nat) :
    Checked id (b1round33Action offset) (b1round32After offset) (b1round33Output offset) (b1round33After offset)
      (b1round33Operations offset) := checked _ _ _ _ (b1round33Returns offset)

theorem b1round34Returns (offset : Nat) :
    Returns (b1round34Action offset) (b1round33After offset) (b1round34Output offset) (b1round34After offset) := by
  multiblock_unfold b1round34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round34Checked (offset : Nat) :
    Checked id (b1round34Action offset) (b1round33After offset) (b1round34Output offset) (b1round34After offset)
      (b1round34Operations offset) := checked _ _ _ _ (b1round34Returns offset)

theorem b1round35Returns (offset : Nat) :
    Returns (b1round35Action offset) (b1round34After offset) (b1round35Output offset) (b1round35After offset) := by
  multiblock_unfold b1round35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round35Checked (offset : Nat) :
    Checked id (b1round35Action offset) (b1round34After offset) (b1round35Output offset) (b1round35After offset)
      (b1round35Operations offset) := checked _ _ _ _ (b1round35Returns offset)

theorem b1round36Returns (offset : Nat) :
    Returns (b1round36Action offset) (b1round35After offset) (b1round36Output offset) (b1round36After offset) := by
  multiblock_unfold b1round36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round36Checked (offset : Nat) :
    Checked id (b1round36Action offset) (b1round35After offset) (b1round36Output offset) (b1round36After offset)
      (b1round36Operations offset) := checked _ _ _ _ (b1round36Returns offset)

theorem b1round37Returns (offset : Nat) :
    Returns (b1round37Action offset) (b1round36After offset) (b1round37Output offset) (b1round37After offset) := by
  multiblock_unfold b1round37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round37Checked (offset : Nat) :
    Checked id (b1round37Action offset) (b1round36After offset) (b1round37Output offset) (b1round37After offset)
      (b1round37Operations offset) := checked _ _ _ _ (b1round37Returns offset)

theorem b1round38Returns (offset : Nat) :
    Returns (b1round38Action offset) (b1round37After offset) (b1round38Output offset) (b1round38After offset) := by
  multiblock_unfold b1round38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round38Checked (offset : Nat) :
    Checked id (b1round38Action offset) (b1round37After offset) (b1round38Output offset) (b1round38After offset)
      (b1round38Operations offset) := checked _ _ _ _ (b1round38Returns offset)

theorem b1round39Returns (offset : Nat) :
    Returns (b1round39Action offset) (b1round38After offset) (b1round39Output offset) (b1round39After offset) := by
  multiblock_unfold b1round39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round39Checked (offset : Nat) :
    Checked id (b1round39Action offset) (b1round38After offset) (b1round39Output offset) (b1round39After offset)
      (b1round39Operations offset) := checked _ _ _ _ (b1round39Returns offset)

theorem b1round40Returns (offset : Nat) :
    Returns (b1round40Action offset) (b1round39After offset) (b1round40Output offset) (b1round40After offset) := by
  multiblock_unfold b1round40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round40Checked (offset : Nat) :
    Checked id (b1round40Action offset) (b1round39After offset) (b1round40Output offset) (b1round40After offset)
      (b1round40Operations offset) := checked _ _ _ _ (b1round40Returns offset)

theorem b1round41Returns (offset : Nat) :
    Returns (b1round41Action offset) (b1round40After offset) (b1round41Output offset) (b1round41After offset) := by
  multiblock_unfold b1round41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round41Checked (offset : Nat) :
    Checked id (b1round41Action offset) (b1round40After offset) (b1round41Output offset) (b1round41After offset)
      (b1round41Operations offset) := checked _ _ _ _ (b1round41Returns offset)

theorem b1round42Returns (offset : Nat) :
    Returns (b1round42Action offset) (b1round41After offset) (b1round42Output offset) (b1round42After offset) := by
  multiblock_unfold b1round42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round42Checked (offset : Nat) :
    Checked id (b1round42Action offset) (b1round41After offset) (b1round42Output offset) (b1round42After offset)
      (b1round42Operations offset) := checked _ _ _ _ (b1round42Returns offset)

theorem b1round43Returns (offset : Nat) :
    Returns (b1round43Action offset) (b1round42After offset) (b1round43Output offset) (b1round43After offset) := by
  multiblock_unfold b1round43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round43Checked (offset : Nat) :
    Checked id (b1round43Action offset) (b1round42After offset) (b1round43Output offset) (b1round43After offset)
      (b1round43Operations offset) := checked _ _ _ _ (b1round43Returns offset)

theorem b1round44Returns (offset : Nat) :
    Returns (b1round44Action offset) (b1round43After offset) (b1round44Output offset) (b1round44After offset) := by
  multiblock_unfold b1round44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round44Checked (offset : Nat) :
    Checked id (b1round44Action offset) (b1round43After offset) (b1round44Output offset) (b1round44After offset)
      (b1round44Operations offset) := checked _ _ _ _ (b1round44Returns offset)

theorem b1round45Returns (offset : Nat) :
    Returns (b1round45Action offset) (b1round44After offset) (b1round45Output offset) (b1round45After offset) := by
  multiblock_unfold b1round45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round45Checked (offset : Nat) :
    Checked id (b1round45Action offset) (b1round44After offset) (b1round45Output offset) (b1round45After offset)
      (b1round45Operations offset) := checked _ _ _ _ (b1round45Returns offset)

theorem b1round46Returns (offset : Nat) :
    Returns (b1round46Action offset) (b1round45After offset) (b1round46Output offset) (b1round46After offset) := by
  multiblock_unfold b1round46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round46Checked (offset : Nat) :
    Checked id (b1round46Action offset) (b1round45After offset) (b1round46Output offset) (b1round46After offset)
      (b1round46Operations offset) := checked _ _ _ _ (b1round46Returns offset)

theorem b1round47Returns (offset : Nat) :
    Returns (b1round47Action offset) (b1round46After offset) (b1round47Output offset) (b1round47After offset) := by
  multiblock_unfold b1round47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round47Checked (offset : Nat) :
    Checked id (b1round47Action offset) (b1round46After offset) (b1round47Output offset) (b1round47After offset)
      (b1round47Operations offset) := checked _ _ _ _ (b1round47Returns offset)

theorem b1round48Returns (offset : Nat) :
    Returns (b1round48Action offset) (b1round47After offset) (b1round48Output offset) (b1round48After offset) := by
  multiblock_unfold b1round48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round48Checked (offset : Nat) :
    Checked id (b1round48Action offset) (b1round47After offset) (b1round48Output offset) (b1round48After offset)
      (b1round48Operations offset) := checked _ _ _ _ (b1round48Returns offset)

theorem b1round49Returns (offset : Nat) :
    Returns (b1round49Action offset) (b1round48After offset) (b1round49Output offset) (b1round49After offset) := by
  multiblock_unfold b1round49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round49Checked (offset : Nat) :
    Checked id (b1round49Action offset) (b1round48After offset) (b1round49Output offset) (b1round49After offset)
      (b1round49Operations offset) := checked _ _ _ _ (b1round49Returns offset)

theorem b1round50Returns (offset : Nat) :
    Returns (b1round50Action offset) (b1round49After offset) (b1round50Output offset) (b1round50After offset) := by
  multiblock_unfold b1round50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round50Checked (offset : Nat) :
    Checked id (b1round50Action offset) (b1round49After offset) (b1round50Output offset) (b1round50After offset)
      (b1round50Operations offset) := checked _ _ _ _ (b1round50Returns offset)

theorem b1round51Returns (offset : Nat) :
    Returns (b1round51Action offset) (b1round50After offset) (b1round51Output offset) (b1round51After offset) := by
  multiblock_unfold b1round51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round51Checked (offset : Nat) :
    Checked id (b1round51Action offset) (b1round50After offset) (b1round51Output offset) (b1round51After offset)
      (b1round51Operations offset) := checked _ _ _ _ (b1round51Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
