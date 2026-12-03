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

-- group 12
theorem b2expand36Returns (offset : Nat) :
    Returns (b2expand36Action offset) (b2expand35After offset) (b2expand36Output offset) (b2expand36After offset) := by
  multiblock_unfold b2expand36
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand36Checked (offset : Nat) :
    Checked id (b2expand36Action offset) (b2expand35After offset) (b2expand36Output offset) (b2expand36After offset)
      (b2expand36Operations offset) := checked _ _ _ _ (b2expand36Returns offset)

theorem b2expand37Returns (offset : Nat) :
    Returns (b2expand37Action offset) (b2expand36After offset) (b2expand37Output offset) (b2expand37After offset) := by
  multiblock_unfold b2expand37
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand37Checked (offset : Nat) :
    Checked id (b2expand37Action offset) (b2expand36After offset) (b2expand37Output offset) (b2expand37After offset)
      (b2expand37Operations offset) := checked _ _ _ _ (b2expand37Returns offset)

theorem b2expand38Returns (offset : Nat) :
    Returns (b2expand38Action offset) (b2expand37After offset) (b2expand38Output offset) (b2expand38After offset) := by
  multiblock_unfold b2expand38
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand38Checked (offset : Nat) :
    Checked id (b2expand38Action offset) (b2expand37After offset) (b2expand38Output offset) (b2expand38After offset)
      (b2expand38Operations offset) := checked _ _ _ _ (b2expand38Returns offset)

theorem b2expand39Returns (offset : Nat) :
    Returns (b2expand39Action offset) (b2expand38After offset) (b2expand39Output offset) (b2expand39After offset) := by
  multiblock_unfold b2expand39
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand39Checked (offset : Nat) :
    Checked id (b2expand39Action offset) (b2expand38After offset) (b2expand39Output offset) (b2expand39After offset)
      (b2expand39Operations offset) := checked _ _ _ _ (b2expand39Returns offset)

theorem b2expand40Returns (offset : Nat) :
    Returns (b2expand40Action offset) (b2expand39After offset) (b2expand40Output offset) (b2expand40After offset) := by
  multiblock_unfold b2expand40
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand40Checked (offset : Nat) :
    Checked id (b2expand40Action offset) (b2expand39After offset) (b2expand40Output offset) (b2expand40After offset)
      (b2expand40Operations offset) := checked _ _ _ _ (b2expand40Returns offset)

theorem b2expand41Returns (offset : Nat) :
    Returns (b2expand41Action offset) (b2expand40After offset) (b2expand41Output offset) (b2expand41After offset) := by
  multiblock_unfold b2expand41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand41Checked (offset : Nat) :
    Checked id (b2expand41Action offset) (b2expand40After offset) (b2expand41Output offset) (b2expand41After offset)
      (b2expand41Operations offset) := checked _ _ _ _ (b2expand41Returns offset)

theorem b2expand42Returns (offset : Nat) :
    Returns (b2expand42Action offset) (b2expand41After offset) (b2expand42Output offset) (b2expand42After offset) := by
  multiblock_unfold b2expand42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand42Checked (offset : Nat) :
    Checked id (b2expand42Action offset) (b2expand41After offset) (b2expand42Output offset) (b2expand42After offset)
      (b2expand42Operations offset) := checked _ _ _ _ (b2expand42Returns offset)

theorem b2expand43Returns (offset : Nat) :
    Returns (b2expand43Action offset) (b2expand42After offset) (b2expand43Output offset) (b2expand43After offset) := by
  multiblock_unfold b2expand43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand43Checked (offset : Nat) :
    Checked id (b2expand43Action offset) (b2expand42After offset) (b2expand43Output offset) (b2expand43After offset)
      (b2expand43Operations offset) := checked _ _ _ _ (b2expand43Returns offset)

theorem b2expand44Returns (offset : Nat) :
    Returns (b2expand44Action offset) (b2expand43After offset) (b2expand44Output offset) (b2expand44After offset) := by
  multiblock_unfold b2expand44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand44Checked (offset : Nat) :
    Checked id (b2expand44Action offset) (b2expand43After offset) (b2expand44Output offset) (b2expand44After offset)
      (b2expand44Operations offset) := checked _ _ _ _ (b2expand44Returns offset)

theorem b2expand45Returns (offset : Nat) :
    Returns (b2expand45Action offset) (b2expand44After offset) (b2expand45Output offset) (b2expand45After offset) := by
  multiblock_unfold b2expand45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand45Checked (offset : Nat) :
    Checked id (b2expand45Action offset) (b2expand44After offset) (b2expand45Output offset) (b2expand45After offset)
      (b2expand45Operations offset) := checked _ _ _ _ (b2expand45Returns offset)

theorem b2expand46Returns (offset : Nat) :
    Returns (b2expand46Action offset) (b2expand45After offset) (b2expand46Output offset) (b2expand46After offset) := by
  multiblock_unfold b2expand46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand46Checked (offset : Nat) :
    Checked id (b2expand46Action offset) (b2expand45After offset) (b2expand46Output offset) (b2expand46After offset)
      (b2expand46Operations offset) := checked _ _ _ _ (b2expand46Returns offset)

theorem b2expand47Returns (offset : Nat) :
    Returns (b2expand47Action offset) (b2expand46After offset) (b2expand47Output offset) (b2expand47After offset) := by
  multiblock_unfold b2expand47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand47Checked (offset : Nat) :
    Checked id (b2expand47Action offset) (b2expand46After offset) (b2expand47Output offset) (b2expand47After offset)
      (b2expand47Operations offset) := checked _ _ _ _ (b2expand47Returns offset)

theorem b2expand48Returns (offset : Nat) :
    Returns (b2expand48Action offset) (b2expand47After offset) (b2expand48Output offset) (b2expand48After offset) := by
  multiblock_unfold b2expand48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand48Checked (offset : Nat) :
    Checked id (b2expand48Action offset) (b2expand47After offset) (b2expand48Output offset) (b2expand48After offset)
      (b2expand48Operations offset) := checked _ _ _ _ (b2expand48Returns offset)

theorem b2expand49Returns (offset : Nat) :
    Returns (b2expand49Action offset) (b2expand48After offset) (b2expand49Output offset) (b2expand49After offset) := by
  multiblock_unfold b2expand49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand49Checked (offset : Nat) :
    Checked id (b2expand49Action offset) (b2expand48After offset) (b2expand49Output offset) (b2expand49After offset)
      (b2expand49Operations offset) := checked _ _ _ _ (b2expand49Returns offset)

theorem b2expand50Returns (offset : Nat) :
    Returns (b2expand50Action offset) (b2expand49After offset) (b2expand50Output offset) (b2expand50After offset) := by
  multiblock_unfold b2expand50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand50Checked (offset : Nat) :
    Checked id (b2expand50Action offset) (b2expand49After offset) (b2expand50Output offset) (b2expand50After offset)
      (b2expand50Operations offset) := checked _ _ _ _ (b2expand50Returns offset)

theorem b2expand51Returns (offset : Nat) :
    Returns (b2expand51Action offset) (b2expand50After offset) (b2expand51Output offset) (b2expand51After offset) := by
  multiblock_unfold b2expand51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand51Checked (offset : Nat) :
    Checked id (b2expand51Action offset) (b2expand50After offset) (b2expand51Output offset) (b2expand51After offset)
      (b2expand51Operations offset) := checked _ _ _ _ (b2expand51Returns offset)

theorem b2expand52Returns (offset : Nat) :
    Returns (b2expand52Action offset) (b2expand51After offset) (b2expand52Output offset) (b2expand52After offset) := by
  multiblock_unfold b2expand52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand52Checked (offset : Nat) :
    Checked id (b2expand52Action offset) (b2expand51After offset) (b2expand52Output offset) (b2expand52After offset)
      (b2expand52Operations offset) := checked _ _ _ _ (b2expand52Returns offset)

theorem b2expand53Returns (offset : Nat) :
    Returns (b2expand53Action offset) (b2expand52After offset) (b2expand53Output offset) (b2expand53After offset) := by
  multiblock_unfold b2expand53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand53Checked (offset : Nat) :
    Checked id (b2expand53Action offset) (b2expand52After offset) (b2expand53Output offset) (b2expand53After offset)
      (b2expand53Operations offset) := checked _ _ _ _ (b2expand53Returns offset)

theorem b2expand54Returns (offset : Nat) :
    Returns (b2expand54Action offset) (b2expand53After offset) (b2expand54Output offset) (b2expand54After offset) := by
  multiblock_unfold b2expand54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand54Checked (offset : Nat) :
    Checked id (b2expand54Action offset) (b2expand53After offset) (b2expand54Output offset) (b2expand54After offset)
      (b2expand54Operations offset) := checked _ _ _ _ (b2expand54Returns offset)

theorem b2expand55Returns (offset : Nat) :
    Returns (b2expand55Action offset) (b2expand54After offset) (b2expand55Output offset) (b2expand55After offset) := by
  multiblock_unfold b2expand55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand55Checked (offset : Nat) :
    Checked id (b2expand55Action offset) (b2expand54After offset) (b2expand55Output offset) (b2expand55After offset)
      (b2expand55Operations offset) := checked _ _ _ _ (b2expand55Returns offset)

theorem b2expand56Returns (offset : Nat) :
    Returns (b2expand56Action offset) (b2expand55After offset) (b2expand56Output offset) (b2expand56After offset) := by
  multiblock_unfold b2expand56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand56Checked (offset : Nat) :
    Checked id (b2expand56Action offset) (b2expand55After offset) (b2expand56Output offset) (b2expand56After offset)
      (b2expand56Operations offset) := checked _ _ _ _ (b2expand56Returns offset)

theorem b2expand57Returns (offset : Nat) :
    Returns (b2expand57Action offset) (b2expand56After offset) (b2expand57Output offset) (b2expand57After offset) := by
  multiblock_unfold b2expand57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand57Checked (offset : Nat) :
    Checked id (b2expand57Action offset) (b2expand56After offset) (b2expand57Output offset) (b2expand57After offset)
      (b2expand57Operations offset) := checked _ _ _ _ (b2expand57Returns offset)

theorem b2expand58Returns (offset : Nat) :
    Returns (b2expand58Action offset) (b2expand57After offset) (b2expand58Output offset) (b2expand58After offset) := by
  multiblock_unfold b2expand58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand58Checked (offset : Nat) :
    Checked id (b2expand58Action offset) (b2expand57After offset) (b2expand58Output offset) (b2expand58After offset)
      (b2expand58Operations offset) := checked _ _ _ _ (b2expand58Returns offset)

theorem b2expand59Returns (offset : Nat) :
    Returns (b2expand59Action offset) (b2expand58After offset) (b2expand59Output offset) (b2expand59After offset) := by
  multiblock_unfold b2expand59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand59Checked (offset : Nat) :
    Checked id (b2expand59Action offset) (b2expand58After offset) (b2expand59Output offset) (b2expand59After offset)
      (b2expand59Operations offset) := checked _ _ _ _ (b2expand59Returns offset)

theorem b2expand60Returns (offset : Nat) :
    Returns (b2expand60Action offset) (b2expand59After offset) (b2expand60Output offset) (b2expand60After offset) := by
  multiblock_unfold b2expand60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand60Checked (offset : Nat) :
    Checked id (b2expand60Action offset) (b2expand59After offset) (b2expand60Output offset) (b2expand60After offset)
      (b2expand60Operations offset) := checked _ _ _ _ (b2expand60Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
