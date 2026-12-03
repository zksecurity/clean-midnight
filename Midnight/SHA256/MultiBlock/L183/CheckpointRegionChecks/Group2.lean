import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b0expand46Regions (offset : Nat) :
    (b0expand46Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand46
  cbv

theorem b0expand47Regions (offset : Nat) :
    (b0expand47Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand47
  cbv

theorem b0expand48Regions (offset : Nat) :
    (b0expand48Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand48
  cbv

theorem b0expand49Regions (offset : Nat) :
    (b0expand49Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand49
  cbv

theorem b0expand50Regions (offset : Nat) :
    (b0expand50Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand50
  cbv

theorem b0expand51Regions (offset : Nat) :
    (b0expand51Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand51
  cbv

theorem b0expand52Regions (offset : Nat) :
    (b0expand52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand52
  cbv

theorem b0expand53Regions (offset : Nat) :
    (b0expand53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand53
  cbv

theorem b0expand54Regions (offset : Nat) :
    (b0expand54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand54
  cbv

theorem b0expand55Regions (offset : Nat) :
    (b0expand55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand55
  cbv

theorem b0expand56Regions (offset : Nat) :
    (b0expand56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand56
  cbv

theorem b0expand57Regions (offset : Nat) :
    (b0expand57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand57
  cbv

theorem b0expand58Regions (offset : Nat) :
    (b0expand58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand58
  cbv

theorem b0expand59Regions (offset : Nat) :
    (b0expand59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand59
  cbv

theorem b0expand60Regions (offset : Nat) :
    (b0expand60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand60
  cbv

theorem b0expand61Regions (offset : Nat) :
    (b0expand61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand61
  cbv

theorem b0expand62Regions (offset : Nat) :
    (b0expand62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand62
  cbv

theorem b0expand63Regions (offset : Nat) :
    (b0expand63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand63
  cbv

theorem b0round0Regions (offset : Nat) :
    (b0round0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round0
  cbv

theorem b0round1Regions (offset : Nat) :
    (b0round1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round1
  cbv

theorem b0round2Regions (offset : Nat) :
    (b0round2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round2
  cbv

theorem b0round3Regions (offset : Nat) :
    (b0round3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round3
  cbv

theorem b0round4Regions (offset : Nat) :
    (b0round4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round4
  cbv

theorem b0round5Regions (offset : Nat) :
    (b0round5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round5
  cbv

theorem b0round6Regions (offset : Nat) :
    (b0round6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round6
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
