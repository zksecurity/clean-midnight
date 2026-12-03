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

-- group 11
theorem b2prepare11Returns (offset : Nat) :
    Returns (b2prepare11Action offset) (b2prepare10After offset) (b2prepare11Output offset) (b2prepare11After offset) := by
  multiblock_unfold b2prepare11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare11Checked (offset : Nat) :
    Checked id (b2prepare11Action offset) (b2prepare10After offset) (b2prepare11Output offset) (b2prepare11After offset)
      (b2prepare11Operations offset) := checked _ _ _ _ (b2prepare11Returns offset)

theorem b2prepare12Returns (offset : Nat) :
    Returns (b2prepare12Action offset) (b2prepare11After offset) (b2prepare12Output offset) (b2prepare12After offset) := by
  multiblock_unfold b2prepare12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare12Checked (offset : Nat) :
    Checked id (b2prepare12Action offset) (b2prepare11After offset) (b2prepare12Output offset) (b2prepare12After offset)
      (b2prepare12Operations offset) := checked _ _ _ _ (b2prepare12Returns offset)

theorem b2prepare13Returns (offset : Nat) :
    Returns (b2prepare13Action offset) (b2prepare12After offset) (b2prepare13Output offset) (b2prepare13After offset) := by
  multiblock_unfold b2prepare13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare13Checked (offset : Nat) :
    Checked id (b2prepare13Action offset) (b2prepare12After offset) (b2prepare13Output offset) (b2prepare13After offset)
      (b2prepare13Operations offset) := checked _ _ _ _ (b2prepare13Returns offset)

theorem b2prepare14Returns (offset : Nat) :
    Returns (b2prepare14Action offset) (b2prepare13After offset) (b2prepare14Output offset) (b2prepare14After offset) := by
  multiblock_unfold b2prepare14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare14Checked (offset : Nat) :
    Checked id (b2prepare14Action offset) (b2prepare13After offset) (b2prepare14Output offset) (b2prepare14After offset)
      (b2prepare14Operations offset) := checked _ _ _ _ (b2prepare14Returns offset)

theorem b2prepare15Returns (offset : Nat) :
    Returns (b2prepare15Action offset) (b2prepare14After offset) (b2prepare15Output offset) (b2prepare15After offset) := by
  multiblock_unfold b2prepare15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2prepare15Checked (offset : Nat) :
    Checked id (b2prepare15Action offset) (b2prepare14After offset) (b2prepare15Output offset) (b2prepare15After offset)
      (b2prepare15Operations offset) := checked _ _ _ _ (b2prepare15Returns offset)

theorem b2expand16Returns (offset : Nat) :
    Returns (b2expand16Action offset) (b2prepare15After offset) (b2expand16Output offset) (b2expand16After offset) := by
  multiblock_unfold b2expand16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand16Checked (offset : Nat) :
    Checked id (b2expand16Action offset) (b2prepare15After offset) (b2expand16Output offset) (b2expand16After offset)
      (b2expand16Operations offset) := checked _ _ _ _ (b2expand16Returns offset)

theorem b2expand17Returns (offset : Nat) :
    Returns (b2expand17Action offset) (b2expand16After offset) (b2expand17Output offset) (b2expand17After offset) := by
  multiblock_unfold b2expand17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand17Checked (offset : Nat) :
    Checked id (b2expand17Action offset) (b2expand16After offset) (b2expand17Output offset) (b2expand17After offset)
      (b2expand17Operations offset) := checked _ _ _ _ (b2expand17Returns offset)

theorem b2expand18Returns (offset : Nat) :
    Returns (b2expand18Action offset) (b2expand17After offset) (b2expand18Output offset) (b2expand18After offset) := by
  multiblock_unfold b2expand18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand18Checked (offset : Nat) :
    Checked id (b2expand18Action offset) (b2expand17After offset) (b2expand18Output offset) (b2expand18After offset)
      (b2expand18Operations offset) := checked _ _ _ _ (b2expand18Returns offset)

theorem b2expand19Returns (offset : Nat) :
    Returns (b2expand19Action offset) (b2expand18After offset) (b2expand19Output offset) (b2expand19After offset) := by
  multiblock_unfold b2expand19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand19Checked (offset : Nat) :
    Checked id (b2expand19Action offset) (b2expand18After offset) (b2expand19Output offset) (b2expand19After offset)
      (b2expand19Operations offset) := checked _ _ _ _ (b2expand19Returns offset)

theorem b2expand20Returns (offset : Nat) :
    Returns (b2expand20Action offset) (b2expand19After offset) (b2expand20Output offset) (b2expand20After offset) := by
  multiblock_unfold b2expand20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand20Checked (offset : Nat) :
    Checked id (b2expand20Action offset) (b2expand19After offset) (b2expand20Output offset) (b2expand20After offset)
      (b2expand20Operations offset) := checked _ _ _ _ (b2expand20Returns offset)

theorem b2expand21Returns (offset : Nat) :
    Returns (b2expand21Action offset) (b2expand20After offset) (b2expand21Output offset) (b2expand21After offset) := by
  multiblock_unfold b2expand21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand21Checked (offset : Nat) :
    Checked id (b2expand21Action offset) (b2expand20After offset) (b2expand21Output offset) (b2expand21After offset)
      (b2expand21Operations offset) := checked _ _ _ _ (b2expand21Returns offset)

theorem b2expand22Returns (offset : Nat) :
    Returns (b2expand22Action offset) (b2expand21After offset) (b2expand22Output offset) (b2expand22After offset) := by
  multiblock_unfold b2expand22
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand22Checked (offset : Nat) :
    Checked id (b2expand22Action offset) (b2expand21After offset) (b2expand22Output offset) (b2expand22After offset)
      (b2expand22Operations offset) := checked _ _ _ _ (b2expand22Returns offset)

theorem b2expand23Returns (offset : Nat) :
    Returns (b2expand23Action offset) (b2expand22After offset) (b2expand23Output offset) (b2expand23After offset) := by
  multiblock_unfold b2expand23
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand23Checked (offset : Nat) :
    Checked id (b2expand23Action offset) (b2expand22After offset) (b2expand23Output offset) (b2expand23After offset)
      (b2expand23Operations offset) := checked _ _ _ _ (b2expand23Returns offset)

theorem b2expand24Returns (offset : Nat) :
    Returns (b2expand24Action offset) (b2expand23After offset) (b2expand24Output offset) (b2expand24After offset) := by
  multiblock_unfold b2expand24
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand24Checked (offset : Nat) :
    Checked id (b2expand24Action offset) (b2expand23After offset) (b2expand24Output offset) (b2expand24After offset)
      (b2expand24Operations offset) := checked _ _ _ _ (b2expand24Returns offset)

theorem b2expand25Returns (offset : Nat) :
    Returns (b2expand25Action offset) (b2expand24After offset) (b2expand25Output offset) (b2expand25After offset) := by
  multiblock_unfold b2expand25
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand25Checked (offset : Nat) :
    Checked id (b2expand25Action offset) (b2expand24After offset) (b2expand25Output offset) (b2expand25After offset)
      (b2expand25Operations offset) := checked _ _ _ _ (b2expand25Returns offset)

theorem b2expand26Returns (offset : Nat) :
    Returns (b2expand26Action offset) (b2expand25After offset) (b2expand26Output offset) (b2expand26After offset) := by
  multiblock_unfold b2expand26
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand26Checked (offset : Nat) :
    Checked id (b2expand26Action offset) (b2expand25After offset) (b2expand26Output offset) (b2expand26After offset)
      (b2expand26Operations offset) := checked _ _ _ _ (b2expand26Returns offset)

theorem b2expand27Returns (offset : Nat) :
    Returns (b2expand27Action offset) (b2expand26After offset) (b2expand27Output offset) (b2expand27After offset) := by
  multiblock_unfold b2expand27
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand27Checked (offset : Nat) :
    Checked id (b2expand27Action offset) (b2expand26After offset) (b2expand27Output offset) (b2expand27After offset)
      (b2expand27Operations offset) := checked _ _ _ _ (b2expand27Returns offset)

theorem b2expand28Returns (offset : Nat) :
    Returns (b2expand28Action offset) (b2expand27After offset) (b2expand28Output offset) (b2expand28After offset) := by
  multiblock_unfold b2expand28
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand28Checked (offset : Nat) :
    Checked id (b2expand28Action offset) (b2expand27After offset) (b2expand28Output offset) (b2expand28After offset)
      (b2expand28Operations offset) := checked _ _ _ _ (b2expand28Returns offset)

theorem b2expand29Returns (offset : Nat) :
    Returns (b2expand29Action offset) (b2expand28After offset) (b2expand29Output offset) (b2expand29After offset) := by
  multiblock_unfold b2expand29
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand29Checked (offset : Nat) :
    Checked id (b2expand29Action offset) (b2expand28After offset) (b2expand29Output offset) (b2expand29After offset)
      (b2expand29Operations offset) := checked _ _ _ _ (b2expand29Returns offset)

theorem b2expand30Returns (offset : Nat) :
    Returns (b2expand30Action offset) (b2expand29After offset) (b2expand30Output offset) (b2expand30After offset) := by
  multiblock_unfold b2expand30
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand30Checked (offset : Nat) :
    Checked id (b2expand30Action offset) (b2expand29After offset) (b2expand30Output offset) (b2expand30After offset)
      (b2expand30Operations offset) := checked _ _ _ _ (b2expand30Returns offset)

theorem b2expand31Returns (offset : Nat) :
    Returns (b2expand31Action offset) (b2expand30After offset) (b2expand31Output offset) (b2expand31After offset) := by
  multiblock_unfold b2expand31
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand31Checked (offset : Nat) :
    Checked id (b2expand31Action offset) (b2expand30After offset) (b2expand31Output offset) (b2expand31After offset)
      (b2expand31Operations offset) := checked _ _ _ _ (b2expand31Returns offset)

theorem b2expand32Returns (offset : Nat) :
    Returns (b2expand32Action offset) (b2expand31After offset) (b2expand32Output offset) (b2expand32After offset) := by
  multiblock_unfold b2expand32
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand32Checked (offset : Nat) :
    Checked id (b2expand32Action offset) (b2expand31After offset) (b2expand32Output offset) (b2expand32After offset)
      (b2expand32Operations offset) := checked _ _ _ _ (b2expand32Returns offset)

theorem b2expand33Returns (offset : Nat) :
    Returns (b2expand33Action offset) (b2expand32After offset) (b2expand33Output offset) (b2expand33After offset) := by
  multiblock_unfold b2expand33
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand33Checked (offset : Nat) :
    Checked id (b2expand33Action offset) (b2expand32After offset) (b2expand33Output offset) (b2expand33After offset)
      (b2expand33Operations offset) := checked _ _ _ _ (b2expand33Returns offset)

theorem b2expand34Returns (offset : Nat) :
    Returns (b2expand34Action offset) (b2expand33After offset) (b2expand34Output offset) (b2expand34After offset) := by
  multiblock_unfold b2expand34
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand34Checked (offset : Nat) :
    Checked id (b2expand34Action offset) (b2expand33After offset) (b2expand34Output offset) (b2expand34After offset)
      (b2expand34Operations offset) := checked _ _ _ _ (b2expand34Returns offset)

theorem b2expand35Returns (offset : Nat) :
    Returns (b2expand35Action offset) (b2expand34After offset) (b2expand35Output offset) (b2expand35After offset) := by
  multiblock_unfold b2expand35
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand35Checked (offset : Nat) :
    Checked id (b2expand35Action offset) (b2expand34After offset) (b2expand35Output offset) (b2expand35After offset)
      (b2expand35Operations offset) := checked _ _ _ _ (b2expand35Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
