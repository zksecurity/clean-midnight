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

-- group 6
theorem b1expand16Returns (offset : Nat) :
    Returns (b1expand16Action offset) (b1prepare15After offset) (b1expand16Output offset) (b1expand16After offset) := by
  multiblock_unfold b1expand16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand16Checked (offset : Nat) :
    Checked id (b1expand16Action offset) (b1prepare15After offset) (b1expand16Output offset) (b1expand16After offset)
      (b1expand16Operations offset) := checked _ _ _ _ (b1expand16Returns offset)

theorem b1expand17Returns (offset : Nat) :
    Returns (b1expand17Action offset) (b1expand16After offset) (b1expand17Output offset) (b1expand17After offset) := by
  multiblock_unfold b1expand17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand17Checked (offset : Nat) :
    Checked id (b1expand17Action offset) (b1expand16After offset) (b1expand17Output offset) (b1expand17After offset)
      (b1expand17Operations offset) := checked _ _ _ _ (b1expand17Returns offset)

theorem b1expand18Returns (offset : Nat) :
    Returns (b1expand18Action offset) (b1expand17After offset) (b1expand18Output offset) (b1expand18After offset) := by
  multiblock_unfold b1expand18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand18Checked (offset : Nat) :
    Checked id (b1expand18Action offset) (b1expand17After offset) (b1expand18Output offset) (b1expand18After offset)
      (b1expand18Operations offset) := checked _ _ _ _ (b1expand18Returns offset)

theorem b1expand19Returns (offset : Nat) :
    Returns (b1expand19Action offset) (b1expand18After offset) (b1expand19Output offset) (b1expand19After offset) := by
  multiblock_unfold b1expand19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand19Checked (offset : Nat) :
    Checked id (b1expand19Action offset) (b1expand18After offset) (b1expand19Output offset) (b1expand19After offset)
      (b1expand19Operations offset) := checked _ _ _ _ (b1expand19Returns offset)

theorem b1expand20Returns (offset : Nat) :
    Returns (b1expand20Action offset) (b1expand19After offset) (b1expand20Output offset) (b1expand20After offset) := by
  multiblock_unfold b1expand20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand20Checked (offset : Nat) :
    Checked id (b1expand20Action offset) (b1expand19After offset) (b1expand20Output offset) (b1expand20After offset)
      (b1expand20Operations offset) := checked _ _ _ _ (b1expand20Returns offset)

theorem b1expand21Returns (offset : Nat) :
    Returns (b1expand21Action offset) (b1expand20After offset) (b1expand21Output offset) (b1expand21After offset) := by
  multiblock_unfold b1expand21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand21Checked (offset : Nat) :
    Checked id (b1expand21Action offset) (b1expand20After offset) (b1expand21Output offset) (b1expand21After offset)
      (b1expand21Operations offset) := checked _ _ _ _ (b1expand21Returns offset)

theorem b1expand22Returns (offset : Nat) :
    Returns (b1expand22Action offset) (b1expand21After offset) (b1expand22Output offset) (b1expand22After offset) := by
  multiblock_unfold b1expand22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand22Checked (offset : Nat) :
    Checked id (b1expand22Action offset) (b1expand21After offset) (b1expand22Output offset) (b1expand22After offset)
      (b1expand22Operations offset) := checked _ _ _ _ (b1expand22Returns offset)

theorem b1expand23Returns (offset : Nat) :
    Returns (b1expand23Action offset) (b1expand22After offset) (b1expand23Output offset) (b1expand23After offset) := by
  multiblock_unfold b1expand23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand23Checked (offset : Nat) :
    Checked id (b1expand23Action offset) (b1expand22After offset) (b1expand23Output offset) (b1expand23After offset)
      (b1expand23Operations offset) := checked _ _ _ _ (b1expand23Returns offset)

theorem b1expand24Returns (offset : Nat) :
    Returns (b1expand24Action offset) (b1expand23After offset) (b1expand24Output offset) (b1expand24After offset) := by
  multiblock_unfold b1expand24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand24Checked (offset : Nat) :
    Checked id (b1expand24Action offset) (b1expand23After offset) (b1expand24Output offset) (b1expand24After offset)
      (b1expand24Operations offset) := checked _ _ _ _ (b1expand24Returns offset)

theorem b1expand25Returns (offset : Nat) :
    Returns (b1expand25Action offset) (b1expand24After offset) (b1expand25Output offset) (b1expand25After offset) := by
  multiblock_unfold b1expand25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand25Checked (offset : Nat) :
    Checked id (b1expand25Action offset) (b1expand24After offset) (b1expand25Output offset) (b1expand25After offset)
      (b1expand25Operations offset) := checked _ _ _ _ (b1expand25Returns offset)

theorem b1expand26Returns (offset : Nat) :
    Returns (b1expand26Action offset) (b1expand25After offset) (b1expand26Output offset) (b1expand26After offset) := by
  multiblock_unfold b1expand26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand26Checked (offset : Nat) :
    Checked id (b1expand26Action offset) (b1expand25After offset) (b1expand26Output offset) (b1expand26After offset)
      (b1expand26Operations offset) := checked _ _ _ _ (b1expand26Returns offset)

theorem b1expand27Returns (offset : Nat) :
    Returns (b1expand27Action offset) (b1expand26After offset) (b1expand27Output offset) (b1expand27After offset) := by
  multiblock_unfold b1expand27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand27Checked (offset : Nat) :
    Checked id (b1expand27Action offset) (b1expand26After offset) (b1expand27Output offset) (b1expand27After offset)
      (b1expand27Operations offset) := checked _ _ _ _ (b1expand27Returns offset)

theorem b1expand28Returns (offset : Nat) :
    Returns (b1expand28Action offset) (b1expand27After offset) (b1expand28Output offset) (b1expand28After offset) := by
  multiblock_unfold b1expand28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand28Checked (offset : Nat) :
    Checked id (b1expand28Action offset) (b1expand27After offset) (b1expand28Output offset) (b1expand28After offset)
      (b1expand28Operations offset) := checked _ _ _ _ (b1expand28Returns offset)

theorem b1expand29Returns (offset : Nat) :
    Returns (b1expand29Action offset) (b1expand28After offset) (b1expand29Output offset) (b1expand29After offset) := by
  multiblock_unfold b1expand29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand29Checked (offset : Nat) :
    Checked id (b1expand29Action offset) (b1expand28After offset) (b1expand29Output offset) (b1expand29After offset)
      (b1expand29Operations offset) := checked _ _ _ _ (b1expand29Returns offset)

theorem b1expand30Returns (offset : Nat) :
    Returns (b1expand30Action offset) (b1expand29After offset) (b1expand30Output offset) (b1expand30After offset) := by
  multiblock_unfold b1expand30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand30Checked (offset : Nat) :
    Checked id (b1expand30Action offset) (b1expand29After offset) (b1expand30Output offset) (b1expand30After offset)
      (b1expand30Operations offset) := checked _ _ _ _ (b1expand30Returns offset)

theorem b1expand31Returns (offset : Nat) :
    Returns (b1expand31Action offset) (b1expand30After offset) (b1expand31Output offset) (b1expand31After offset) := by
  multiblock_unfold b1expand31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand31Checked (offset : Nat) :
    Checked id (b1expand31Action offset) (b1expand30After offset) (b1expand31Output offset) (b1expand31After offset)
      (b1expand31Operations offset) := checked _ _ _ _ (b1expand31Returns offset)

theorem b1expand32Returns (offset : Nat) :
    Returns (b1expand32Action offset) (b1expand31After offset) (b1expand32Output offset) (b1expand32After offset) := by
  multiblock_unfold b1expand32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand32Checked (offset : Nat) :
    Checked id (b1expand32Action offset) (b1expand31After offset) (b1expand32Output offset) (b1expand32After offset)
      (b1expand32Operations offset) := checked _ _ _ _ (b1expand32Returns offset)

theorem b1expand33Returns (offset : Nat) :
    Returns (b1expand33Action offset) (b1expand32After offset) (b1expand33Output offset) (b1expand33After offset) := by
  multiblock_unfold b1expand33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand33Checked (offset : Nat) :
    Checked id (b1expand33Action offset) (b1expand32After offset) (b1expand33Output offset) (b1expand33After offset)
      (b1expand33Operations offset) := checked _ _ _ _ (b1expand33Returns offset)

theorem b1expand34Returns (offset : Nat) :
    Returns (b1expand34Action offset) (b1expand33After offset) (b1expand34Output offset) (b1expand34After offset) := by
  multiblock_unfold b1expand34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand34Checked (offset : Nat) :
    Checked id (b1expand34Action offset) (b1expand33After offset) (b1expand34Output offset) (b1expand34After offset)
      (b1expand34Operations offset) := checked _ _ _ _ (b1expand34Returns offset)

theorem b1expand35Returns (offset : Nat) :
    Returns (b1expand35Action offset) (b1expand34After offset) (b1expand35Output offset) (b1expand35After offset) := by
  multiblock_unfold b1expand35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand35Checked (offset : Nat) :
    Checked id (b1expand35Action offset) (b1expand34After offset) (b1expand35Output offset) (b1expand35After offset)
      (b1expand35Operations offset) := checked _ _ _ _ (b1expand35Returns offset)

theorem b1expand36Returns (offset : Nat) :
    Returns (b1expand36Action offset) (b1expand35After offset) (b1expand36Output offset) (b1expand36After offset) := by
  multiblock_unfold b1expand36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand36Checked (offset : Nat) :
    Checked id (b1expand36Action offset) (b1expand35After offset) (b1expand36Output offset) (b1expand36After offset)
      (b1expand36Operations offset) := checked _ _ _ _ (b1expand36Returns offset)

theorem b1expand37Returns (offset : Nat) :
    Returns (b1expand37Action offset) (b1expand36After offset) (b1expand37Output offset) (b1expand37After offset) := by
  multiblock_unfold b1expand37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand37Checked (offset : Nat) :
    Checked id (b1expand37Action offset) (b1expand36After offset) (b1expand37Output offset) (b1expand37After offset)
      (b1expand37Operations offset) := checked _ _ _ _ (b1expand37Returns offset)

theorem b1expand38Returns (offset : Nat) :
    Returns (b1expand38Action offset) (b1expand37After offset) (b1expand38Output offset) (b1expand38After offset) := by
  multiblock_unfold b1expand38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand38Checked (offset : Nat) :
    Checked id (b1expand38Action offset) (b1expand37After offset) (b1expand38Output offset) (b1expand38After offset)
      (b1expand38Operations offset) := checked _ _ _ _ (b1expand38Returns offset)

theorem b1expand39Returns (offset : Nat) :
    Returns (b1expand39Action offset) (b1expand38After offset) (b1expand39Output offset) (b1expand39After offset) := by
  multiblock_unfold b1expand39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand39Checked (offset : Nat) :
    Checked id (b1expand39Action offset) (b1expand38After offset) (b1expand39Output offset) (b1expand39After offset)
      (b1expand39Operations offset) := checked _ _ _ _ (b1expand39Returns offset)

theorem b1expand40Returns (offset : Nat) :
    Returns (b1expand40Action offset) (b1expand39After offset) (b1expand40Output offset) (b1expand40After offset) := by
  multiblock_unfold b1expand40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand40Checked (offset : Nat) :
    Checked id (b1expand40Action offset) (b1expand39After offset) (b1expand40Output offset) (b1expand40After offset)
      (b1expand40Operations offset) := checked _ _ _ _ (b1expand40Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
