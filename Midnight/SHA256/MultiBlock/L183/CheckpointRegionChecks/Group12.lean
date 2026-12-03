import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b2expand36Regions (offset : Nat) :
    (b2expand36Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand36
  cbv

theorem b2expand37Regions (offset : Nat) :
    (b2expand37Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand37
  cbv

theorem b2expand38Regions (offset : Nat) :
    (b2expand38Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand38
  cbv

theorem b2expand39Regions (offset : Nat) :
    (b2expand39Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand39
  cbv

theorem b2expand40Regions (offset : Nat) :
    (b2expand40Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand40
  cbv

theorem b2expand41Regions (offset : Nat) :
    (b2expand41Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand41
  cbv

theorem b2expand42Regions (offset : Nat) :
    (b2expand42Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand42
  cbv

theorem b2expand43Regions (offset : Nat) :
    (b2expand43Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand43
  cbv

theorem b2expand44Regions (offset : Nat) :
    (b2expand44Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand44
  cbv

theorem b2expand45Regions (offset : Nat) :
    (b2expand45Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand45
  cbv

theorem b2expand46Regions (offset : Nat) :
    (b2expand46Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand46
  cbv

theorem b2expand47Regions (offset : Nat) :
    (b2expand47Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand47
  cbv

theorem b2expand48Regions (offset : Nat) :
    (b2expand48Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand48
  cbv

theorem b2expand49Regions (offset : Nat) :
    (b2expand49Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand49
  cbv

theorem b2expand50Regions (offset : Nat) :
    (b2expand50Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand50
  cbv

theorem b2expand51Regions (offset : Nat) :
    (b2expand51Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand51
  cbv

theorem b2expand52Regions (offset : Nat) :
    (b2expand52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand52
  cbv

theorem b2expand53Regions (offset : Nat) :
    (b2expand53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand53
  cbv

theorem b2expand54Regions (offset : Nat) :
    (b2expand54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand54
  cbv

theorem b2expand55Regions (offset : Nat) :
    (b2expand55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand55
  cbv

theorem b2expand56Regions (offset : Nat) :
    (b2expand56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand56
  cbv

theorem b2expand57Regions (offset : Nat) :
    (b2expand57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand57
  cbv

theorem b2expand58Regions (offset : Nat) :
    (b2expand58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand58
  cbv

theorem b2expand59Regions (offset : Nat) :
    (b2expand59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand59
  cbv

theorem b2expand60Regions (offset : Nat) :
    (b2expand60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand60
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
