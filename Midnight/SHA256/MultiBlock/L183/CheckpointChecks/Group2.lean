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

-- group 2
theorem b0expand46Returns (offset : Nat) :
    Returns (b0expand46Action offset) (b0expand45After offset) (b0expand46Output offset) (b0expand46After offset) := by
  multiblock_unfold b0expand46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand46Checked (offset : Nat) :
    Checked id (b0expand46Action offset) (b0expand45After offset) (b0expand46Output offset) (b0expand46After offset)
      (b0expand46Operations offset) := checked _ _ _ _ (b0expand46Returns offset)

theorem b0expand47Returns (offset : Nat) :
    Returns (b0expand47Action offset) (b0expand46After offset) (b0expand47Output offset) (b0expand47After offset) := by
  multiblock_unfold b0expand47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand47Checked (offset : Nat) :
    Checked id (b0expand47Action offset) (b0expand46After offset) (b0expand47Output offset) (b0expand47After offset)
      (b0expand47Operations offset) := checked _ _ _ _ (b0expand47Returns offset)

theorem b0expand48Returns (offset : Nat) :
    Returns (b0expand48Action offset) (b0expand47After offset) (b0expand48Output offset) (b0expand48After offset) := by
  multiblock_unfold b0expand48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand48Checked (offset : Nat) :
    Checked id (b0expand48Action offset) (b0expand47After offset) (b0expand48Output offset) (b0expand48After offset)
      (b0expand48Operations offset) := checked _ _ _ _ (b0expand48Returns offset)

theorem b0expand49Returns (offset : Nat) :
    Returns (b0expand49Action offset) (b0expand48After offset) (b0expand49Output offset) (b0expand49After offset) := by
  multiblock_unfold b0expand49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand49Checked (offset : Nat) :
    Checked id (b0expand49Action offset) (b0expand48After offset) (b0expand49Output offset) (b0expand49After offset)
      (b0expand49Operations offset) := checked _ _ _ _ (b0expand49Returns offset)

theorem b0expand50Returns (offset : Nat) :
    Returns (b0expand50Action offset) (b0expand49After offset) (b0expand50Output offset) (b0expand50After offset) := by
  multiblock_unfold b0expand50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand50Checked (offset : Nat) :
    Checked id (b0expand50Action offset) (b0expand49After offset) (b0expand50Output offset) (b0expand50After offset)
      (b0expand50Operations offset) := checked _ _ _ _ (b0expand50Returns offset)

theorem b0expand51Returns (offset : Nat) :
    Returns (b0expand51Action offset) (b0expand50After offset) (b0expand51Output offset) (b0expand51After offset) := by
  multiblock_unfold b0expand51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand51Checked (offset : Nat) :
    Checked id (b0expand51Action offset) (b0expand50After offset) (b0expand51Output offset) (b0expand51After offset)
      (b0expand51Operations offset) := checked _ _ _ _ (b0expand51Returns offset)

theorem b0expand52Returns (offset : Nat) :
    Returns (b0expand52Action offset) (b0expand51After offset) (b0expand52Output offset) (b0expand52After offset) := by
  multiblock_unfold b0expand52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand52Checked (offset : Nat) :
    Checked id (b0expand52Action offset) (b0expand51After offset) (b0expand52Output offset) (b0expand52After offset)
      (b0expand52Operations offset) := checked _ _ _ _ (b0expand52Returns offset)

theorem b0expand53Returns (offset : Nat) :
    Returns (b0expand53Action offset) (b0expand52After offset) (b0expand53Output offset) (b0expand53After offset) := by
  multiblock_unfold b0expand53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand53Checked (offset : Nat) :
    Checked id (b0expand53Action offset) (b0expand52After offset) (b0expand53Output offset) (b0expand53After offset)
      (b0expand53Operations offset) := checked _ _ _ _ (b0expand53Returns offset)

theorem b0expand54Returns (offset : Nat) :
    Returns (b0expand54Action offset) (b0expand53After offset) (b0expand54Output offset) (b0expand54After offset) := by
  multiblock_unfold b0expand54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand54Checked (offset : Nat) :
    Checked id (b0expand54Action offset) (b0expand53After offset) (b0expand54Output offset) (b0expand54After offset)
      (b0expand54Operations offset) := checked _ _ _ _ (b0expand54Returns offset)

theorem b0expand55Returns (offset : Nat) :
    Returns (b0expand55Action offset) (b0expand54After offset) (b0expand55Output offset) (b0expand55After offset) := by
  multiblock_unfold b0expand55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand55Checked (offset : Nat) :
    Checked id (b0expand55Action offset) (b0expand54After offset) (b0expand55Output offset) (b0expand55After offset)
      (b0expand55Operations offset) := checked _ _ _ _ (b0expand55Returns offset)

theorem b0expand56Returns (offset : Nat) :
    Returns (b0expand56Action offset) (b0expand55After offset) (b0expand56Output offset) (b0expand56After offset) := by
  multiblock_unfold b0expand56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand56Checked (offset : Nat) :
    Checked id (b0expand56Action offset) (b0expand55After offset) (b0expand56Output offset) (b0expand56After offset)
      (b0expand56Operations offset) := checked _ _ _ _ (b0expand56Returns offset)

theorem b0expand57Returns (offset : Nat) :
    Returns (b0expand57Action offset) (b0expand56After offset) (b0expand57Output offset) (b0expand57After offset) := by
  multiblock_unfold b0expand57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand57Checked (offset : Nat) :
    Checked id (b0expand57Action offset) (b0expand56After offset) (b0expand57Output offset) (b0expand57After offset)
      (b0expand57Operations offset) := checked _ _ _ _ (b0expand57Returns offset)

theorem b0expand58Returns (offset : Nat) :
    Returns (b0expand58Action offset) (b0expand57After offset) (b0expand58Output offset) (b0expand58After offset) := by
  multiblock_unfold b0expand58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand58Checked (offset : Nat) :
    Checked id (b0expand58Action offset) (b0expand57After offset) (b0expand58Output offset) (b0expand58After offset)
      (b0expand58Operations offset) := checked _ _ _ _ (b0expand58Returns offset)

theorem b0expand59Returns (offset : Nat) :
    Returns (b0expand59Action offset) (b0expand58After offset) (b0expand59Output offset) (b0expand59After offset) := by
  multiblock_unfold b0expand59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand59Checked (offset : Nat) :
    Checked id (b0expand59Action offset) (b0expand58After offset) (b0expand59Output offset) (b0expand59After offset)
      (b0expand59Operations offset) := checked _ _ _ _ (b0expand59Returns offset)

theorem b0expand60Returns (offset : Nat) :
    Returns (b0expand60Action offset) (b0expand59After offset) (b0expand60Output offset) (b0expand60After offset) := by
  multiblock_unfold b0expand60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand60Checked (offset : Nat) :
    Checked id (b0expand60Action offset) (b0expand59After offset) (b0expand60Output offset) (b0expand60After offset)
      (b0expand60Operations offset) := checked _ _ _ _ (b0expand60Returns offset)

theorem b0expand61Returns (offset : Nat) :
    Returns (b0expand61Action offset) (b0expand60After offset) (b0expand61Output offset) (b0expand61After offset) := by
  multiblock_unfold b0expand61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand61Checked (offset : Nat) :
    Checked id (b0expand61Action offset) (b0expand60After offset) (b0expand61Output offset) (b0expand61After offset)
      (b0expand61Operations offset) := checked _ _ _ _ (b0expand61Returns offset)

theorem b0expand62Returns (offset : Nat) :
    Returns (b0expand62Action offset) (b0expand61After offset) (b0expand62Output offset) (b0expand62After offset) := by
  multiblock_unfold b0expand62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand62Checked (offset : Nat) :
    Checked id (b0expand62Action offset) (b0expand61After offset) (b0expand62Output offset) (b0expand62After offset)
      (b0expand62Operations offset) := checked _ _ _ _ (b0expand62Returns offset)

theorem b0expand63Returns (offset : Nat) :
    Returns (b0expand63Action offset) (b0expand62After offset) (b0expand63Output offset) (b0expand63After offset) := by
  multiblock_unfold b0expand63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0expand63Checked (offset : Nat) :
    Checked id (b0expand63Action offset) (b0expand62After offset) (b0expand63Output offset) (b0expand63After offset)
      (b0expand63Operations offset) := checked _ _ _ _ (b0expand63Returns offset)

theorem b0round0Returns (offset : Nat) :
    Returns (b0round0Action offset) (b0expand63After offset) (b0round0Output offset) (b0round0After offset) := by
  multiblock_unfold b0round0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round0Checked (offset : Nat) :
    Checked id (b0round0Action offset) (b0expand63After offset) (b0round0Output offset) (b0round0After offset)
      (b0round0Operations offset) := checked _ _ _ _ (b0round0Returns offset)

theorem b0round1Returns (offset : Nat) :
    Returns (b0round1Action offset) (b0round0After offset) (b0round1Output offset) (b0round1After offset) := by
  multiblock_unfold b0round1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round1Checked (offset : Nat) :
    Checked id (b0round1Action offset) (b0round0After offset) (b0round1Output offset) (b0round1After offset)
      (b0round1Operations offset) := checked _ _ _ _ (b0round1Returns offset)

theorem b0round2Returns (offset : Nat) :
    Returns (b0round2Action offset) (b0round1After offset) (b0round2Output offset) (b0round2After offset) := by
  multiblock_unfold b0round2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round2Checked (offset : Nat) :
    Checked id (b0round2Action offset) (b0round1After offset) (b0round2Output offset) (b0round2After offset)
      (b0round2Operations offset) := checked _ _ _ _ (b0round2Returns offset)

theorem b0round3Returns (offset : Nat) :
    Returns (b0round3Action offset) (b0round2After offset) (b0round3Output offset) (b0round3After offset) := by
  multiblock_unfold b0round3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round3Checked (offset : Nat) :
    Checked id (b0round3Action offset) (b0round2After offset) (b0round3Output offset) (b0round3After offset)
      (b0round3Operations offset) := checked _ _ _ _ (b0round3Returns offset)

theorem b0round4Returns (offset : Nat) :
    Returns (b0round4Action offset) (b0round3After offset) (b0round4Output offset) (b0round4After offset) := by
  multiblock_unfold b0round4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round4Checked (offset : Nat) :
    Checked id (b0round4Action offset) (b0round3After offset) (b0round4Output offset) (b0round4After offset)
      (b0round4Operations offset) := checked _ _ _ _ (b0round4Returns offset)

theorem b0round5Returns (offset : Nat) :
    Returns (b0round5Action offset) (b0round4After offset) (b0round5Output offset) (b0round5After offset) := by
  multiblock_unfold b0round5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round5Checked (offset : Nat) :
    Checked id (b0round5Action offset) (b0round4After offset) (b0round5Output offset) (b0round5After offset)
      (b0round5Operations offset) := checked _ _ _ _ (b0round5Returns offset)

theorem b0round6Returns (offset : Nat) :
    Returns (b0round6Action offset) (b0round5After offset) (b0round6Output offset) (b0round6After offset) := by
  multiblock_unfold b0round6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b0round6Checked (offset : Nat) :
    Checked id (b0round6Action offset) (b0round5After offset) (b0round6Output offset) (b0round6After offset)
      (b0round6Operations offset) := checked _ _ _ _ (b0round6Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
