import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b1expand41Regions (offset : Nat) :
    (b1expand41Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand41
  cbv

theorem b1expand42Regions (offset : Nat) :
    (b1expand42Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand42
  cbv

theorem b1expand43Regions (offset : Nat) :
    (b1expand43Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand43
  cbv

theorem b1expand44Regions (offset : Nat) :
    (b1expand44Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand44
  cbv

theorem b1expand45Regions (offset : Nat) :
    (b1expand45Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand45
  cbv

theorem b1expand46Regions (offset : Nat) :
    (b1expand46Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand46
  cbv

theorem b1expand47Regions (offset : Nat) :
    (b1expand47Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand47
  cbv

theorem b1expand48Regions (offset : Nat) :
    (b1expand48Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand48
  cbv

theorem b1expand49Regions (offset : Nat) :
    (b1expand49Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand49
  cbv

theorem b1expand50Regions (offset : Nat) :
    (b1expand50Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand50
  cbv

theorem b1expand51Regions (offset : Nat) :
    (b1expand51Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand51
  cbv

theorem b1expand52Regions (offset : Nat) :
    (b1expand52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand52
  cbv

theorem b1expand53Regions (offset : Nat) :
    (b1expand53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand53
  cbv

theorem b1expand54Regions (offset : Nat) :
    (b1expand54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand54
  cbv

theorem b1expand55Regions (offset : Nat) :
    (b1expand55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand55
  cbv

theorem b1expand56Regions (offset : Nat) :
    (b1expand56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand56
  cbv

theorem b1expand57Regions (offset : Nat) :
    (b1expand57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand57
  cbv

theorem b1expand58Regions (offset : Nat) :
    (b1expand58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand58
  cbv

theorem b1expand59Regions (offset : Nat) :
    (b1expand59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand59
  cbv

theorem b1expand60Regions (offset : Nat) :
    (b1expand60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand60
  cbv

theorem b1expand61Regions (offset : Nat) :
    (b1expand61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand61
  cbv

theorem b1expand62Regions (offset : Nat) :
    (b1expand62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand62
  cbv

theorem b1expand63Regions (offset : Nat) :
    (b1expand63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand63
  cbv

theorem b1round0Regions (offset : Nat) :
    (b1round0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round0
  cbv

theorem b1round1Regions (offset : Nat) :
    (b1round1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round1
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
