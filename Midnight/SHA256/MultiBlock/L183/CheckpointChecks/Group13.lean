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

-- group 13
theorem b2expand61Returns (offset : Nat) :
    Returns (b2expand61Action offset) (b2expand60After offset) (b2expand61Output offset) (b2expand61After offset) := by
  multiblock_unfold b2expand61
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand61Checked (offset : Nat) :
    Checked id (b2expand61Action offset) (b2expand60After offset) (b2expand61Output offset) (b2expand61After offset)
      (b2expand61Operations offset) := checked _ _ _ _ (b2expand61Returns offset)

theorem b2expand62Returns (offset : Nat) :
    Returns (b2expand62Action offset) (b2expand61After offset) (b2expand62Output offset) (b2expand62After offset) := by
  multiblock_unfold b2expand62
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand62Checked (offset : Nat) :
    Checked id (b2expand62Action offset) (b2expand61After offset) (b2expand62Output offset) (b2expand62After offset)
      (b2expand62Operations offset) := checked _ _ _ _ (b2expand62Returns offset)

theorem b2expand63Returns (offset : Nat) :
    Returns (b2expand63Action offset) (b2expand62After offset) (b2expand63Output offset) (b2expand63After offset) := by
  multiblock_unfold b2expand63
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2expand63Checked (offset : Nat) :
    Checked id (b2expand63Action offset) (b2expand62After offset) (b2expand63Output offset) (b2expand63After offset)
      (b2expand63Operations offset) := checked _ _ _ _ (b2expand63Returns offset)

theorem b2round0Returns (offset : Nat) :
    Returns (b2round0Action offset) (b2expand63After offset) (b2round0Output offset) (b2round0After offset) := by
  multiblock_unfold b2round0
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round0Checked (offset : Nat) :
    Checked id (b2round0Action offset) (b2expand63After offset) (b2round0Output offset) (b2round0After offset)
      (b2round0Operations offset) := checked _ _ _ _ (b2round0Returns offset)

theorem b2round1Returns (offset : Nat) :
    Returns (b2round1Action offset) (b2round0After offset) (b2round1Output offset) (b2round1After offset) := by
  multiblock_unfold b2round1
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round1Checked (offset : Nat) :
    Checked id (b2round1Action offset) (b2round0After offset) (b2round1Output offset) (b2round1After offset)
      (b2round1Operations offset) := checked _ _ _ _ (b2round1Returns offset)

theorem b2round2Returns (offset : Nat) :
    Returns (b2round2Action offset) (b2round1After offset) (b2round2Output offset) (b2round2After offset) := by
  multiblock_unfold b2round2
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round2Checked (offset : Nat) :
    Checked id (b2round2Action offset) (b2round1After offset) (b2round2Output offset) (b2round2After offset)
      (b2round2Operations offset) := checked _ _ _ _ (b2round2Returns offset)

theorem b2round3Returns (offset : Nat) :
    Returns (b2round3Action offset) (b2round2After offset) (b2round3Output offset) (b2round3After offset) := by
  multiblock_unfold b2round3
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round3Checked (offset : Nat) :
    Checked id (b2round3Action offset) (b2round2After offset) (b2round3Output offset) (b2round3After offset)
      (b2round3Operations offset) := checked _ _ _ _ (b2round3Returns offset)

theorem b2round4Returns (offset : Nat) :
    Returns (b2round4Action offset) (b2round3After offset) (b2round4Output offset) (b2round4After offset) := by
  multiblock_unfold b2round4
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round4Checked (offset : Nat) :
    Checked id (b2round4Action offset) (b2round3After offset) (b2round4Output offset) (b2round4After offset)
      (b2round4Operations offset) := checked _ _ _ _ (b2round4Returns offset)

theorem b2round5Returns (offset : Nat) :
    Returns (b2round5Action offset) (b2round4After offset) (b2round5Output offset) (b2round5After offset) := by
  multiblock_unfold b2round5
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round5Checked (offset : Nat) :
    Checked id (b2round5Action offset) (b2round4After offset) (b2round5Output offset) (b2round5After offset)
      (b2round5Operations offset) := checked _ _ _ _ (b2round5Returns offset)

theorem b2round6Returns (offset : Nat) :
    Returns (b2round6Action offset) (b2round5After offset) (b2round6Output offset) (b2round6After offset) := by
  multiblock_unfold b2round6
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round6Checked (offset : Nat) :
    Checked id (b2round6Action offset) (b2round5After offset) (b2round6Output offset) (b2round6After offset)
      (b2round6Operations offset) := checked _ _ _ _ (b2round6Returns offset)

theorem b2round7Returns (offset : Nat) :
    Returns (b2round7Action offset) (b2round6After offset) (b2round7Output offset) (b2round7After offset) := by
  multiblock_unfold b2round7
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round7Checked (offset : Nat) :
    Checked id (b2round7Action offset) (b2round6After offset) (b2round7Output offset) (b2round7After offset)
      (b2round7Operations offset) := checked _ _ _ _ (b2round7Returns offset)

theorem b2round8Returns (offset : Nat) :
    Returns (b2round8Action offset) (b2round7After offset) (b2round8Output offset) (b2round8After offset) := by
  multiblock_unfold b2round8
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round8Checked (offset : Nat) :
    Checked id (b2round8Action offset) (b2round7After offset) (b2round8Output offset) (b2round8After offset)
      (b2round8Operations offset) := checked _ _ _ _ (b2round8Returns offset)

theorem b2round9Returns (offset : Nat) :
    Returns (b2round9Action offset) (b2round8After offset) (b2round9Output offset) (b2round9After offset) := by
  multiblock_unfold b2round9
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round9Checked (offset : Nat) :
    Checked id (b2round9Action offset) (b2round8After offset) (b2round9Output offset) (b2round9After offset)
      (b2round9Operations offset) := checked _ _ _ _ (b2round9Returns offset)

theorem b2round10Returns (offset : Nat) :
    Returns (b2round10Action offset) (b2round9After offset) (b2round10Output offset) (b2round10After offset) := by
  multiblock_unfold b2round10
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round10Checked (offset : Nat) :
    Checked id (b2round10Action offset) (b2round9After offset) (b2round10Output offset) (b2round10After offset)
      (b2round10Operations offset) := checked _ _ _ _ (b2round10Returns offset)

theorem b2round11Returns (offset : Nat) :
    Returns (b2round11Action offset) (b2round10After offset) (b2round11Output offset) (b2round11After offset) := by
  multiblock_unfold b2round11
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round11Checked (offset : Nat) :
    Checked id (b2round11Action offset) (b2round10After offset) (b2round11Output offset) (b2round11After offset)
      (b2round11Operations offset) := checked _ _ _ _ (b2round11Returns offset)

theorem b2round12Returns (offset : Nat) :
    Returns (b2round12Action offset) (b2round11After offset) (b2round12Output offset) (b2round12After offset) := by
  multiblock_unfold b2round12
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round12Checked (offset : Nat) :
    Checked id (b2round12Action offset) (b2round11After offset) (b2round12Output offset) (b2round12After offset)
      (b2round12Operations offset) := checked _ _ _ _ (b2round12Returns offset)

theorem b2round13Returns (offset : Nat) :
    Returns (b2round13Action offset) (b2round12After offset) (b2round13Output offset) (b2round13After offset) := by
  multiblock_unfold b2round13
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round13Checked (offset : Nat) :
    Checked id (b2round13Action offset) (b2round12After offset) (b2round13Output offset) (b2round13After offset)
      (b2round13Operations offset) := checked _ _ _ _ (b2round13Returns offset)

theorem b2round14Returns (offset : Nat) :
    Returns (b2round14Action offset) (b2round13After offset) (b2round14Output offset) (b2round14After offset) := by
  multiblock_unfold b2round14
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round14Checked (offset : Nat) :
    Checked id (b2round14Action offset) (b2round13After offset) (b2round14Output offset) (b2round14After offset)
      (b2round14Operations offset) := checked _ _ _ _ (b2round14Returns offset)

theorem b2round15Returns (offset : Nat) :
    Returns (b2round15Action offset) (b2round14After offset) (b2round15Output offset) (b2round15After offset) := by
  multiblock_unfold b2round15
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round15Checked (offset : Nat) :
    Checked id (b2round15Action offset) (b2round14After offset) (b2round15Output offset) (b2round15After offset)
      (b2round15Operations offset) := checked _ _ _ _ (b2round15Returns offset)

theorem b2round16Returns (offset : Nat) :
    Returns (b2round16Action offset) (b2round15After offset) (b2round16Output offset) (b2round16After offset) := by
  multiblock_unfold b2round16
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round16Checked (offset : Nat) :
    Checked id (b2round16Action offset) (b2round15After offset) (b2round16Output offset) (b2round16After offset)
      (b2round16Operations offset) := checked _ _ _ _ (b2round16Returns offset)

theorem b2round17Returns (offset : Nat) :
    Returns (b2round17Action offset) (b2round16After offset) (b2round17Output offset) (b2round17After offset) := by
  multiblock_unfold b2round17
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round17Checked (offset : Nat) :
    Checked id (b2round17Action offset) (b2round16After offset) (b2round17Output offset) (b2round17After offset)
      (b2round17Operations offset) := checked _ _ _ _ (b2round17Returns offset)

theorem b2round18Returns (offset : Nat) :
    Returns (b2round18Action offset) (b2round17After offset) (b2round18Output offset) (b2round18After offset) := by
  multiblock_unfold b2round18
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round18Checked (offset : Nat) :
    Checked id (b2round18Action offset) (b2round17After offset) (b2round18Output offset) (b2round18After offset)
      (b2round18Operations offset) := checked _ _ _ _ (b2round18Returns offset)

theorem b2round19Returns (offset : Nat) :
    Returns (b2round19Action offset) (b2round18After offset) (b2round19Output offset) (b2round19After offset) := by
  multiblock_unfold b2round19
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round19Checked (offset : Nat) :
    Checked id (b2round19Action offset) (b2round18After offset) (b2round19Output offset) (b2round19After offset)
      (b2round19Operations offset) := checked _ _ _ _ (b2round19Returns offset)

theorem b2round20Returns (offset : Nat) :
    Returns (b2round20Action offset) (b2round19After offset) (b2round20Output offset) (b2round20After offset) := by
  multiblock_unfold b2round20
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round20Checked (offset : Nat) :
    Checked id (b2round20Action offset) (b2round19After offset) (b2round20Output offset) (b2round20After offset)
      (b2round20Operations offset) := checked _ _ _ _ (b2round20Returns offset)

theorem b2round21Returns (offset : Nat) :
    Returns (b2round21Action offset) (b2round20After offset) (b2round21Output offset) (b2round21After offset) := by
  multiblock_unfold b2round21
  cbv
  all_goals exact ⟨rfl, rfl⟩
theorem b2round21Checked (offset : Nat) :
    Checked id (b2round21Action offset) (b2round20After offset) (b2round21Output offset) (b2round21After offset)
      (b2round21Operations offset) := checked _ _ _ _ (b2round21Returns offset)

end Midnight.SHA256.MultiBlock.L183.Checkpoints
