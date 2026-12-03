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

-- group 1
theorem b0expand21Returns (offset : Nat) :
    Returns (b0expand21Action offset) (b0expand20After offset) (b0expand21Output offset) (b0expand21After offset) := by
  multiblock_unfold b0expand21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand21Checked (offset : Nat) :
    Checked id (b0expand21Action offset) (b0expand20After offset) (b0expand21Output offset) (b0expand21After offset)
      (b0expand21Operations offset) := checked _ _ _ _ (b0expand21Returns offset)

theorem b0expand22Returns (offset : Nat) :
    Returns (b0expand22Action offset) (b0expand21After offset) (b0expand22Output offset) (b0expand22After offset) := by
  multiblock_unfold b0expand22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand22Checked (offset : Nat) :
    Checked id (b0expand22Action offset) (b0expand21After offset) (b0expand22Output offset) (b0expand22After offset)
      (b0expand22Operations offset) := checked _ _ _ _ (b0expand22Returns offset)

theorem b0expand23Returns (offset : Nat) :
    Returns (b0expand23Action offset) (b0expand22After offset) (b0expand23Output offset) (b0expand23After offset) := by
  multiblock_unfold b0expand23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand23Checked (offset : Nat) :
    Checked id (b0expand23Action offset) (b0expand22After offset) (b0expand23Output offset) (b0expand23After offset)
      (b0expand23Operations offset) := checked _ _ _ _ (b0expand23Returns offset)

theorem b0expand24Returns (offset : Nat) :
    Returns (b0expand24Action offset) (b0expand23After offset) (b0expand24Output offset) (b0expand24After offset) := by
  multiblock_unfold b0expand24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand24Checked (offset : Nat) :
    Checked id (b0expand24Action offset) (b0expand23After offset) (b0expand24Output offset) (b0expand24After offset)
      (b0expand24Operations offset) := checked _ _ _ _ (b0expand24Returns offset)

theorem b0expand25Returns (offset : Nat) :
    Returns (b0expand25Action offset) (b0expand24After offset) (b0expand25Output offset) (b0expand25After offset) := by
  multiblock_unfold b0expand25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand25Checked (offset : Nat) :
    Checked id (b0expand25Action offset) (b0expand24After offset) (b0expand25Output offset) (b0expand25After offset)
      (b0expand25Operations offset) := checked _ _ _ _ (b0expand25Returns offset)

theorem b0expand26Returns (offset : Nat) :
    Returns (b0expand26Action offset) (b0expand25After offset) (b0expand26Output offset) (b0expand26After offset) := by
  multiblock_unfold b0expand26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand26Checked (offset : Nat) :
    Checked id (b0expand26Action offset) (b0expand25After offset) (b0expand26Output offset) (b0expand26After offset)
      (b0expand26Operations offset) := checked _ _ _ _ (b0expand26Returns offset)

theorem b0expand27Returns (offset : Nat) :
    Returns (b0expand27Action offset) (b0expand26After offset) (b0expand27Output offset) (b0expand27After offset) := by
  multiblock_unfold b0expand27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand27Checked (offset : Nat) :
    Checked id (b0expand27Action offset) (b0expand26After offset) (b0expand27Output offset) (b0expand27After offset)
      (b0expand27Operations offset) := checked _ _ _ _ (b0expand27Returns offset)

theorem b0expand28Returns (offset : Nat) :
    Returns (b0expand28Action offset) (b0expand27After offset) (b0expand28Output offset) (b0expand28After offset) := by
  multiblock_unfold b0expand28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand28Checked (offset : Nat) :
    Checked id (b0expand28Action offset) (b0expand27After offset) (b0expand28Output offset) (b0expand28After offset)
      (b0expand28Operations offset) := checked _ _ _ _ (b0expand28Returns offset)

theorem b0expand29Returns (offset : Nat) :
    Returns (b0expand29Action offset) (b0expand28After offset) (b0expand29Output offset) (b0expand29After offset) := by
  multiblock_unfold b0expand29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand29Checked (offset : Nat) :
    Checked id (b0expand29Action offset) (b0expand28After offset) (b0expand29Output offset) (b0expand29After offset)
      (b0expand29Operations offset) := checked _ _ _ _ (b0expand29Returns offset)

theorem b0expand30Returns (offset : Nat) :
    Returns (b0expand30Action offset) (b0expand29After offset) (b0expand30Output offset) (b0expand30After offset) := by
  multiblock_unfold b0expand30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand30Checked (offset : Nat) :
    Checked id (b0expand30Action offset) (b0expand29After offset) (b0expand30Output offset) (b0expand30After offset)
      (b0expand30Operations offset) := checked _ _ _ _ (b0expand30Returns offset)

theorem b0expand31Returns (offset : Nat) :
    Returns (b0expand31Action offset) (b0expand30After offset) (b0expand31Output offset) (b0expand31After offset) := by
  multiblock_unfold b0expand31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand31Checked (offset : Nat) :
    Checked id (b0expand31Action offset) (b0expand30After offset) (b0expand31Output offset) (b0expand31After offset)
      (b0expand31Operations offset) := checked _ _ _ _ (b0expand31Returns offset)

theorem b0expand32Returns (offset : Nat) :
    Returns (b0expand32Action offset) (b0expand31After offset) (b0expand32Output offset) (b0expand32After offset) := by
  multiblock_unfold b0expand32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand32Checked (offset : Nat) :
    Checked id (b0expand32Action offset) (b0expand31After offset) (b0expand32Output offset) (b0expand32After offset)
      (b0expand32Operations offset) := checked _ _ _ _ (b0expand32Returns offset)

theorem b0expand33Returns (offset : Nat) :
    Returns (b0expand33Action offset) (b0expand32After offset) (b0expand33Output offset) (b0expand33After offset) := by
  multiblock_unfold b0expand33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand33Checked (offset : Nat) :
    Checked id (b0expand33Action offset) (b0expand32After offset) (b0expand33Output offset) (b0expand33After offset)
      (b0expand33Operations offset) := checked _ _ _ _ (b0expand33Returns offset)

theorem b0expand34Returns (offset : Nat) :
    Returns (b0expand34Action offset) (b0expand33After offset) (b0expand34Output offset) (b0expand34After offset) := by
  multiblock_unfold b0expand34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand34Checked (offset : Nat) :
    Checked id (b0expand34Action offset) (b0expand33After offset) (b0expand34Output offset) (b0expand34After offset)
      (b0expand34Operations offset) := checked _ _ _ _ (b0expand34Returns offset)

theorem b0expand35Returns (offset : Nat) :
    Returns (b0expand35Action offset) (b0expand34After offset) (b0expand35Output offset) (b0expand35After offset) := by
  multiblock_unfold b0expand35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand35Checked (offset : Nat) :
    Checked id (b0expand35Action offset) (b0expand34After offset) (b0expand35Output offset) (b0expand35After offset)
      (b0expand35Operations offset) := checked _ _ _ _ (b0expand35Returns offset)

theorem b0expand36Returns (offset : Nat) :
    Returns (b0expand36Action offset) (b0expand35After offset) (b0expand36Output offset) (b0expand36After offset) := by
  multiblock_unfold b0expand36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand36Checked (offset : Nat) :
    Checked id (b0expand36Action offset) (b0expand35After offset) (b0expand36Output offset) (b0expand36After offset)
      (b0expand36Operations offset) := checked _ _ _ _ (b0expand36Returns offset)

theorem b0expand37Returns (offset : Nat) :
    Returns (b0expand37Action offset) (b0expand36After offset) (b0expand37Output offset) (b0expand37After offset) := by
  multiblock_unfold b0expand37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand37Checked (offset : Nat) :
    Checked id (b0expand37Action offset) (b0expand36After offset) (b0expand37Output offset) (b0expand37After offset)
      (b0expand37Operations offset) := checked _ _ _ _ (b0expand37Returns offset)

theorem b0expand38Returns (offset : Nat) :
    Returns (b0expand38Action offset) (b0expand37After offset) (b0expand38Output offset) (b0expand38After offset) := by
  multiblock_unfold b0expand38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand38Checked (offset : Nat) :
    Checked id (b0expand38Action offset) (b0expand37After offset) (b0expand38Output offset) (b0expand38After offset)
      (b0expand38Operations offset) := checked _ _ _ _ (b0expand38Returns offset)

theorem b0expand39Returns (offset : Nat) :
    Returns (b0expand39Action offset) (b0expand38After offset) (b0expand39Output offset) (b0expand39After offset) := by
  multiblock_unfold b0expand39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand39Checked (offset : Nat) :
    Checked id (b0expand39Action offset) (b0expand38After offset) (b0expand39Output offset) (b0expand39After offset)
      (b0expand39Operations offset) := checked _ _ _ _ (b0expand39Returns offset)

theorem b0expand40Returns (offset : Nat) :
    Returns (b0expand40Action offset) (b0expand39After offset) (b0expand40Output offset) (b0expand40After offset) := by
  multiblock_unfold b0expand40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand40Checked (offset : Nat) :
    Checked id (b0expand40Action offset) (b0expand39After offset) (b0expand40Output offset) (b0expand40After offset)
      (b0expand40Operations offset) := checked _ _ _ _ (b0expand40Returns offset)

theorem b0expand41Returns (offset : Nat) :
    Returns (b0expand41Action offset) (b0expand40After offset) (b0expand41Output offset) (b0expand41After offset) := by
  multiblock_unfold b0expand41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand41Checked (offset : Nat) :
    Checked id (b0expand41Action offset) (b0expand40After offset) (b0expand41Output offset) (b0expand41After offset)
      (b0expand41Operations offset) := checked _ _ _ _ (b0expand41Returns offset)

theorem b0expand42Returns (offset : Nat) :
    Returns (b0expand42Action offset) (b0expand41After offset) (b0expand42Output offset) (b0expand42After offset) := by
  multiblock_unfold b0expand42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand42Checked (offset : Nat) :
    Checked id (b0expand42Action offset) (b0expand41After offset) (b0expand42Output offset) (b0expand42After offset)
      (b0expand42Operations offset) := checked _ _ _ _ (b0expand42Returns offset)

theorem b0expand43Returns (offset : Nat) :
    Returns (b0expand43Action offset) (b0expand42After offset) (b0expand43Output offset) (b0expand43After offset) := by
  multiblock_unfold b0expand43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand43Checked (offset : Nat) :
    Checked id (b0expand43Action offset) (b0expand42After offset) (b0expand43Output offset) (b0expand43After offset)
      (b0expand43Operations offset) := checked _ _ _ _ (b0expand43Returns offset)

theorem b0expand44Returns (offset : Nat) :
    Returns (b0expand44Action offset) (b0expand43After offset) (b0expand44Output offset) (b0expand44After offset) := by
  multiblock_unfold b0expand44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand44Checked (offset : Nat) :
    Checked id (b0expand44Action offset) (b0expand43After offset) (b0expand44Output offset) (b0expand44After offset)
      (b0expand44Operations offset) := checked _ _ _ _ (b0expand44Returns offset)

theorem b0expand45Returns (offset : Nat) :
    Returns (b0expand45Action offset) (b0expand44After offset) (b0expand45Output offset) (b0expand45After offset) := by
  multiblock_unfold b0expand45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand45Checked (offset : Nat) :
    Checked id (b0expand45Action offset) (b0expand44After offset) (b0expand45Output offset) (b0expand45After offset)
      (b0expand45Operations offset) := checked _ _ _ _ (b0expand45Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
