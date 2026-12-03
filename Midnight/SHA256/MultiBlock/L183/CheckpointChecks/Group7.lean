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

-- group 7
theorem b1expand41Returns (offset : Nat) :
    Returns (b1expand41Action offset) (b1expand40After offset) (b1expand41Output offset) (b1expand41After offset) := by
  multiblock_unfold b1expand41
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand41Checked (offset : Nat) :
    Checked id (b1expand41Action offset) (b1expand40After offset) (b1expand41Output offset) (b1expand41After offset)
      (b1expand41Operations offset) := checked _ _ _ _ (b1expand41Returns offset)

theorem b1expand42Returns (offset : Nat) :
    Returns (b1expand42Action offset) (b1expand41After offset) (b1expand42Output offset) (b1expand42After offset) := by
  multiblock_unfold b1expand42
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand42Checked (offset : Nat) :
    Checked id (b1expand42Action offset) (b1expand41After offset) (b1expand42Output offset) (b1expand42After offset)
      (b1expand42Operations offset) := checked _ _ _ _ (b1expand42Returns offset)

theorem b1expand43Returns (offset : Nat) :
    Returns (b1expand43Action offset) (b1expand42After offset) (b1expand43Output offset) (b1expand43After offset) := by
  multiblock_unfold b1expand43
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand43Checked (offset : Nat) :
    Checked id (b1expand43Action offset) (b1expand42After offset) (b1expand43Output offset) (b1expand43After offset)
      (b1expand43Operations offset) := checked _ _ _ _ (b1expand43Returns offset)

theorem b1expand44Returns (offset : Nat) :
    Returns (b1expand44Action offset) (b1expand43After offset) (b1expand44Output offset) (b1expand44After offset) := by
  multiblock_unfold b1expand44
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand44Checked (offset : Nat) :
    Checked id (b1expand44Action offset) (b1expand43After offset) (b1expand44Output offset) (b1expand44After offset)
      (b1expand44Operations offset) := checked _ _ _ _ (b1expand44Returns offset)

theorem b1expand45Returns (offset : Nat) :
    Returns (b1expand45Action offset) (b1expand44After offset) (b1expand45Output offset) (b1expand45After offset) := by
  multiblock_unfold b1expand45
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand45Checked (offset : Nat) :
    Checked id (b1expand45Action offset) (b1expand44After offset) (b1expand45Output offset) (b1expand45After offset)
      (b1expand45Operations offset) := checked _ _ _ _ (b1expand45Returns offset)

theorem b1expand46Returns (offset : Nat) :
    Returns (b1expand46Action offset) (b1expand45After offset) (b1expand46Output offset) (b1expand46After offset) := by
  multiblock_unfold b1expand46
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand46Checked (offset : Nat) :
    Checked id (b1expand46Action offset) (b1expand45After offset) (b1expand46Output offset) (b1expand46After offset)
      (b1expand46Operations offset) := checked _ _ _ _ (b1expand46Returns offset)

theorem b1expand47Returns (offset : Nat) :
    Returns (b1expand47Action offset) (b1expand46After offset) (b1expand47Output offset) (b1expand47After offset) := by
  multiblock_unfold b1expand47
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand47Checked (offset : Nat) :
    Checked id (b1expand47Action offset) (b1expand46After offset) (b1expand47Output offset) (b1expand47After offset)
      (b1expand47Operations offset) := checked _ _ _ _ (b1expand47Returns offset)

theorem b1expand48Returns (offset : Nat) :
    Returns (b1expand48Action offset) (b1expand47After offset) (b1expand48Output offset) (b1expand48After offset) := by
  multiblock_unfold b1expand48
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand48Checked (offset : Nat) :
    Checked id (b1expand48Action offset) (b1expand47After offset) (b1expand48Output offset) (b1expand48After offset)
      (b1expand48Operations offset) := checked _ _ _ _ (b1expand48Returns offset)

theorem b1expand49Returns (offset : Nat) :
    Returns (b1expand49Action offset) (b1expand48After offset) (b1expand49Output offset) (b1expand49After offset) := by
  multiblock_unfold b1expand49
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand49Checked (offset : Nat) :
    Checked id (b1expand49Action offset) (b1expand48After offset) (b1expand49Output offset) (b1expand49After offset)
      (b1expand49Operations offset) := checked _ _ _ _ (b1expand49Returns offset)

theorem b1expand50Returns (offset : Nat) :
    Returns (b1expand50Action offset) (b1expand49After offset) (b1expand50Output offset) (b1expand50After offset) := by
  multiblock_unfold b1expand50
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand50Checked (offset : Nat) :
    Checked id (b1expand50Action offset) (b1expand49After offset) (b1expand50Output offset) (b1expand50After offset)
      (b1expand50Operations offset) := checked _ _ _ _ (b1expand50Returns offset)

theorem b1expand51Returns (offset : Nat) :
    Returns (b1expand51Action offset) (b1expand50After offset) (b1expand51Output offset) (b1expand51After offset) := by
  multiblock_unfold b1expand51
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand51Checked (offset : Nat) :
    Checked id (b1expand51Action offset) (b1expand50After offset) (b1expand51Output offset) (b1expand51After offset)
      (b1expand51Operations offset) := checked _ _ _ _ (b1expand51Returns offset)

theorem b1expand52Returns (offset : Nat) :
    Returns (b1expand52Action offset) (b1expand51After offset) (b1expand52Output offset) (b1expand52After offset) := by
  multiblock_unfold b1expand52
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand52Checked (offset : Nat) :
    Checked id (b1expand52Action offset) (b1expand51After offset) (b1expand52Output offset) (b1expand52After offset)
      (b1expand52Operations offset) := checked _ _ _ _ (b1expand52Returns offset)

theorem b1expand53Returns (offset : Nat) :
    Returns (b1expand53Action offset) (b1expand52After offset) (b1expand53Output offset) (b1expand53After offset) := by
  multiblock_unfold b1expand53
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand53Checked (offset : Nat) :
    Checked id (b1expand53Action offset) (b1expand52After offset) (b1expand53Output offset) (b1expand53After offset)
      (b1expand53Operations offset) := checked _ _ _ _ (b1expand53Returns offset)

theorem b1expand54Returns (offset : Nat) :
    Returns (b1expand54Action offset) (b1expand53After offset) (b1expand54Output offset) (b1expand54After offset) := by
  multiblock_unfold b1expand54
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand54Checked (offset : Nat) :
    Checked id (b1expand54Action offset) (b1expand53After offset) (b1expand54Output offset) (b1expand54After offset)
      (b1expand54Operations offset) := checked _ _ _ _ (b1expand54Returns offset)

theorem b1expand55Returns (offset : Nat) :
    Returns (b1expand55Action offset) (b1expand54After offset) (b1expand55Output offset) (b1expand55After offset) := by
  multiblock_unfold b1expand55
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand55Checked (offset : Nat) :
    Checked id (b1expand55Action offset) (b1expand54After offset) (b1expand55Output offset) (b1expand55After offset)
      (b1expand55Operations offset) := checked _ _ _ _ (b1expand55Returns offset)

theorem b1expand56Returns (offset : Nat) :
    Returns (b1expand56Action offset) (b1expand55After offset) (b1expand56Output offset) (b1expand56After offset) := by
  multiblock_unfold b1expand56
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand56Checked (offset : Nat) :
    Checked id (b1expand56Action offset) (b1expand55After offset) (b1expand56Output offset) (b1expand56After offset)
      (b1expand56Operations offset) := checked _ _ _ _ (b1expand56Returns offset)

theorem b1expand57Returns (offset : Nat) :
    Returns (b1expand57Action offset) (b1expand56After offset) (b1expand57Output offset) (b1expand57After offset) := by
  multiblock_unfold b1expand57
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand57Checked (offset : Nat) :
    Checked id (b1expand57Action offset) (b1expand56After offset) (b1expand57Output offset) (b1expand57After offset)
      (b1expand57Operations offset) := checked _ _ _ _ (b1expand57Returns offset)

theorem b1expand58Returns (offset : Nat) :
    Returns (b1expand58Action offset) (b1expand57After offset) (b1expand58Output offset) (b1expand58After offset) := by
  multiblock_unfold b1expand58
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand58Checked (offset : Nat) :
    Checked id (b1expand58Action offset) (b1expand57After offset) (b1expand58Output offset) (b1expand58After offset)
      (b1expand58Operations offset) := checked _ _ _ _ (b1expand58Returns offset)

theorem b1expand59Returns (offset : Nat) :
    Returns (b1expand59Action offset) (b1expand58After offset) (b1expand59Output offset) (b1expand59After offset) := by
  multiblock_unfold b1expand59
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand59Checked (offset : Nat) :
    Checked id (b1expand59Action offset) (b1expand58After offset) (b1expand59Output offset) (b1expand59After offset)
      (b1expand59Operations offset) := checked _ _ _ _ (b1expand59Returns offset)

theorem b1expand60Returns (offset : Nat) :
    Returns (b1expand60Action offset) (b1expand59After offset) (b1expand60Output offset) (b1expand60After offset) := by
  multiblock_unfold b1expand60
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand60Checked (offset : Nat) :
    Checked id (b1expand60Action offset) (b1expand59After offset) (b1expand60Output offset) (b1expand60After offset)
      (b1expand60Operations offset) := checked _ _ _ _ (b1expand60Returns offset)

theorem b1expand61Returns (offset : Nat) :
    Returns (b1expand61Action offset) (b1expand60After offset) (b1expand61Output offset) (b1expand61After offset) := by
  multiblock_unfold b1expand61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand61Checked (offset : Nat) :
    Checked id (b1expand61Action offset) (b1expand60After offset) (b1expand61Output offset) (b1expand61After offset)
      (b1expand61Operations offset) := checked _ _ _ _ (b1expand61Returns offset)

theorem b1expand62Returns (offset : Nat) :
    Returns (b1expand62Action offset) (b1expand61After offset) (b1expand62Output offset) (b1expand62After offset) := by
  multiblock_unfold b1expand62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand62Checked (offset : Nat) :
    Checked id (b1expand62Action offset) (b1expand61After offset) (b1expand62Output offset) (b1expand62After offset)
      (b1expand62Operations offset) := checked _ _ _ _ (b1expand62Returns offset)

theorem b1expand63Returns (offset : Nat) :
    Returns (b1expand63Action offset) (b1expand62After offset) (b1expand63Output offset) (b1expand63After offset) := by
  multiblock_unfold b1expand63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1expand63Checked (offset : Nat) :
    Checked id (b1expand63Action offset) (b1expand62After offset) (b1expand63Output offset) (b1expand63After offset)
      (b1expand63Operations offset) := checked _ _ _ _ (b1expand63Returns offset)

theorem b1round0Returns (offset : Nat) :
    Returns (b1round0Action offset) (b1expand63After offset) (b1round0Output offset) (b1round0After offset) := by
  multiblock_unfold b1round0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round0Checked (offset : Nat) :
    Checked id (b1round0Action offset) (b1expand63After offset) (b1round0Output offset) (b1round0After offset)
      (b1round0Operations offset) := checked _ _ _ _ (b1round0Returns offset)

theorem b1round1Returns (offset : Nat) :
    Returns (b1round1Action offset) (b1round0After offset) (b1round1Output offset) (b1round1After offset) := by
  multiblock_unfold b1round1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b1round1Checked (offset : Nat) :
    Checked id (b1round1Action offset) (b1round0After offset) (b1round1Output offset) (b1round1After offset)
      (b1round1Operations offset) := checked _ _ _ _ (b1round1Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
