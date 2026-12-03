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

-- group 14
theorem b2round22Returns (offset : Nat) :
    Returns (b2round22Action offset) (b2round21After offset) (b2round22Output offset) (b2round22After offset) := by
  multiblock_unfold b2round22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round22Checked (offset : Nat) :
    Checked id (b2round22Action offset) (b2round21After offset) (b2round22Output offset) (b2round22After offset)
      (b2round22Operations offset) := checked _ _ _ _ (b2round22Returns offset)

theorem b2round23Returns (offset : Nat) :
    Returns (b2round23Action offset) (b2round22After offset) (b2round23Output offset) (b2round23After offset) := by
  multiblock_unfold b2round23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round23Checked (offset : Nat) :
    Checked id (b2round23Action offset) (b2round22After offset) (b2round23Output offset) (b2round23After offset)
      (b2round23Operations offset) := checked _ _ _ _ (b2round23Returns offset)

theorem b2round24Returns (offset : Nat) :
    Returns (b2round24Action offset) (b2round23After offset) (b2round24Output offset) (b2round24After offset) := by
  multiblock_unfold b2round24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round24Checked (offset : Nat) :
    Checked id (b2round24Action offset) (b2round23After offset) (b2round24Output offset) (b2round24After offset)
      (b2round24Operations offset) := checked _ _ _ _ (b2round24Returns offset)

theorem b2round25Returns (offset : Nat) :
    Returns (b2round25Action offset) (b2round24After offset) (b2round25Output offset) (b2round25After offset) := by
  multiblock_unfold b2round25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round25Checked (offset : Nat) :
    Checked id (b2round25Action offset) (b2round24After offset) (b2round25Output offset) (b2round25After offset)
      (b2round25Operations offset) := checked _ _ _ _ (b2round25Returns offset)

theorem b2round26Returns (offset : Nat) :
    Returns (b2round26Action offset) (b2round25After offset) (b2round26Output offset) (b2round26After offset) := by
  multiblock_unfold b2round26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round26Checked (offset : Nat) :
    Checked id (b2round26Action offset) (b2round25After offset) (b2round26Output offset) (b2round26After offset)
      (b2round26Operations offset) := checked _ _ _ _ (b2round26Returns offset)

theorem b2round27Returns (offset : Nat) :
    Returns (b2round27Action offset) (b2round26After offset) (b2round27Output offset) (b2round27After offset) := by
  multiblock_unfold b2round27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round27Checked (offset : Nat) :
    Checked id (b2round27Action offset) (b2round26After offset) (b2round27Output offset) (b2round27After offset)
      (b2round27Operations offset) := checked _ _ _ _ (b2round27Returns offset)

theorem b2round28Returns (offset : Nat) :
    Returns (b2round28Action offset) (b2round27After offset) (b2round28Output offset) (b2round28After offset) := by
  multiblock_unfold b2round28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round28Checked (offset : Nat) :
    Checked id (b2round28Action offset) (b2round27After offset) (b2round28Output offset) (b2round28After offset)
      (b2round28Operations offset) := checked _ _ _ _ (b2round28Returns offset)

theorem b2round29Returns (offset : Nat) :
    Returns (b2round29Action offset) (b2round28After offset) (b2round29Output offset) (b2round29After offset) := by
  multiblock_unfold b2round29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round29Checked (offset : Nat) :
    Checked id (b2round29Action offset) (b2round28After offset) (b2round29Output offset) (b2round29After offset)
      (b2round29Operations offset) := checked _ _ _ _ (b2round29Returns offset)

theorem b2round30Returns (offset : Nat) :
    Returns (b2round30Action offset) (b2round29After offset) (b2round30Output offset) (b2round30After offset) := by
  multiblock_unfold b2round30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round30Checked (offset : Nat) :
    Checked id (b2round30Action offset) (b2round29After offset) (b2round30Output offset) (b2round30After offset)
      (b2round30Operations offset) := checked _ _ _ _ (b2round30Returns offset)

theorem b2round31Returns (offset : Nat) :
    Returns (b2round31Action offset) (b2round30After offset) (b2round31Output offset) (b2round31After offset) := by
  multiblock_unfold b2round31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round31Checked (offset : Nat) :
    Checked id (b2round31Action offset) (b2round30After offset) (b2round31Output offset) (b2round31After offset)
      (b2round31Operations offset) := checked _ _ _ _ (b2round31Returns offset)

theorem b2round32Returns (offset : Nat) :
    Returns (b2round32Action offset) (b2round31After offset) (b2round32Output offset) (b2round32After offset) := by
  multiblock_unfold b2round32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round32Checked (offset : Nat) :
    Checked id (b2round32Action offset) (b2round31After offset) (b2round32Output offset) (b2round32After offset)
      (b2round32Operations offset) := checked _ _ _ _ (b2round32Returns offset)

theorem b2round33Returns (offset : Nat) :
    Returns (b2round33Action offset) (b2round32After offset) (b2round33Output offset) (b2round33After offset) := by
  multiblock_unfold b2round33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round33Checked (offset : Nat) :
    Checked id (b2round33Action offset) (b2round32After offset) (b2round33Output offset) (b2round33After offset)
      (b2round33Operations offset) := checked _ _ _ _ (b2round33Returns offset)

theorem b2round34Returns (offset : Nat) :
    Returns (b2round34Action offset) (b2round33After offset) (b2round34Output offset) (b2round34After offset) := by
  multiblock_unfold b2round34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round34Checked (offset : Nat) :
    Checked id (b2round34Action offset) (b2round33After offset) (b2round34Output offset) (b2round34After offset)
      (b2round34Operations offset) := checked _ _ _ _ (b2round34Returns offset)

theorem b2round35Returns (offset : Nat) :
    Returns (b2round35Action offset) (b2round34After offset) (b2round35Output offset) (b2round35After offset) := by
  multiblock_unfold b2round35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round35Checked (offset : Nat) :
    Checked id (b2round35Action offset) (b2round34After offset) (b2round35Output offset) (b2round35After offset)
      (b2round35Operations offset) := checked _ _ _ _ (b2round35Returns offset)

theorem b2round36Returns (offset : Nat) :
    Returns (b2round36Action offset) (b2round35After offset) (b2round36Output offset) (b2round36After offset) := by
  multiblock_unfold b2round36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round36Checked (offset : Nat) :
    Checked id (b2round36Action offset) (b2round35After offset) (b2round36Output offset) (b2round36After offset)
      (b2round36Operations offset) := checked _ _ _ _ (b2round36Returns offset)

theorem b2round37Returns (offset : Nat) :
    Returns (b2round37Action offset) (b2round36After offset) (b2round37Output offset) (b2round37After offset) := by
  multiblock_unfold b2round37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round37Checked (offset : Nat) :
    Checked id (b2round37Action offset) (b2round36After offset) (b2round37Output offset) (b2round37After offset)
      (b2round37Operations offset) := checked _ _ _ _ (b2round37Returns offset)

theorem b2round38Returns (offset : Nat) :
    Returns (b2round38Action offset) (b2round37After offset) (b2round38Output offset) (b2round38After offset) := by
  multiblock_unfold b2round38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round38Checked (offset : Nat) :
    Checked id (b2round38Action offset) (b2round37After offset) (b2round38Output offset) (b2round38After offset)
      (b2round38Operations offset) := checked _ _ _ _ (b2round38Returns offset)

theorem b2round39Returns (offset : Nat) :
    Returns (b2round39Action offset) (b2round38After offset) (b2round39Output offset) (b2round39After offset) := by
  multiblock_unfold b2round39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round39Checked (offset : Nat) :
    Checked id (b2round39Action offset) (b2round38After offset) (b2round39Output offset) (b2round39After offset)
      (b2round39Operations offset) := checked _ _ _ _ (b2round39Returns offset)

theorem b2round40Returns (offset : Nat) :
    Returns (b2round40Action offset) (b2round39After offset) (b2round40Output offset) (b2round40After offset) := by
  multiblock_unfold b2round40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round40Checked (offset : Nat) :
    Checked id (b2round40Action offset) (b2round39After offset) (b2round40Output offset) (b2round40After offset)
      (b2round40Operations offset) := checked _ _ _ _ (b2round40Returns offset)

theorem b2round41Returns (offset : Nat) :
    Returns (b2round41Action offset) (b2round40After offset) (b2round41Output offset) (b2round41After offset) := by
  multiblock_unfold b2round41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round41Checked (offset : Nat) :
    Checked id (b2round41Action offset) (b2round40After offset) (b2round41Output offset) (b2round41After offset)
      (b2round41Operations offset) := checked _ _ _ _ (b2round41Returns offset)

theorem b2round42Returns (offset : Nat) :
    Returns (b2round42Action offset) (b2round41After offset) (b2round42Output offset) (b2round42After offset) := by
  multiblock_unfold b2round42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round42Checked (offset : Nat) :
    Checked id (b2round42Action offset) (b2round41After offset) (b2round42Output offset) (b2round42After offset)
      (b2round42Operations offset) := checked _ _ _ _ (b2round42Returns offset)

theorem b2round43Returns (offset : Nat) :
    Returns (b2round43Action offset) (b2round42After offset) (b2round43Output offset) (b2round43After offset) := by
  multiblock_unfold b2round43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round43Checked (offset : Nat) :
    Checked id (b2round43Action offset) (b2round42After offset) (b2round43Output offset) (b2round43After offset)
      (b2round43Operations offset) := checked _ _ _ _ (b2round43Returns offset)

theorem b2round44Returns (offset : Nat) :
    Returns (b2round44Action offset) (b2round43After offset) (b2round44Output offset) (b2round44After offset) := by
  multiblock_unfold b2round44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round44Checked (offset : Nat) :
    Checked id (b2round44Action offset) (b2round43After offset) (b2round44Output offset) (b2round44After offset)
      (b2round44Operations offset) := checked _ _ _ _ (b2round44Returns offset)

theorem b2round45Returns (offset : Nat) :
    Returns (b2round45Action offset) (b2round44After offset) (b2round45Output offset) (b2round45After offset) := by
  multiblock_unfold b2round45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round45Checked (offset : Nat) :
    Checked id (b2round45Action offset) (b2round44After offset) (b2round45Output offset) (b2round45After offset)
      (b2round45Operations offset) := checked _ _ _ _ (b2round45Returns offset)

theorem b2round46Returns (offset : Nat) :
    Returns (b2round46Action offset) (b2round45After offset) (b2round46Output offset) (b2round46After offset) := by
  multiblock_unfold b2round46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round46Checked (offset : Nat) :
    Checked id (b2round46Action offset) (b2round45After offset) (b2round46Output offset) (b2round46After offset)
      (b2round46Operations offset) := checked _ _ _ _ (b2round46Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
