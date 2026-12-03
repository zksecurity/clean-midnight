import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b1round52Regions (offset : Nat) :
    (b1round52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round52
  cbv

theorem b1round53Regions (offset : Nat) :
    (b1round53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round53
  cbv

theorem b1round54Regions (offset : Nat) :
    (b1round54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round54
  cbv

theorem b1round55Regions (offset : Nat) :
    (b1round55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round55
  cbv

theorem b1round56Regions (offset : Nat) :
    (b1round56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round56
  cbv

theorem b1round57Regions (offset : Nat) :
    (b1round57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round57
  cbv

theorem b1round58Regions (offset : Nat) :
    (b1round58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round58
  cbv

theorem b1round59Regions (offset : Nat) :
    (b1round59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round59
  cbv

theorem b1round60Regions (offset : Nat) :
    (b1round60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round60
  cbv

theorem b1round61Regions (offset : Nat) :
    (b1round61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round61
  cbv

theorem b1round62Regions (offset : Nat) :
    (b1round62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round62
  cbv

theorem b1round63Regions (offset : Nat) :
    (b1round63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round63
  cbv

theorem b1feedforwardRegions (offset : Nat) :
    (b1feedforwardOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1feedforward
  cbv

theorem b2packingRegions (offset : Nat) :
    (b2packingOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2packing
  cbv

theorem b2prepare0Regions (offset : Nat) :
    (b2prepare0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare0
  cbv

theorem b2prepare1Regions (offset : Nat) :
    (b2prepare1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare1
  cbv

theorem b2prepare2Regions (offset : Nat) :
    (b2prepare2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare2
  cbv

theorem b2prepare3Regions (offset : Nat) :
    (b2prepare3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare3
  cbv

theorem b2prepare4Regions (offset : Nat) :
    (b2prepare4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare4
  cbv

theorem b2prepare5Regions (offset : Nat) :
    (b2prepare5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare5
  cbv

theorem b2prepare6Regions (offset : Nat) :
    (b2prepare6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare6
  cbv

theorem b2prepare7Regions (offset : Nat) :
    (b2prepare7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare7
  cbv

theorem b2prepare8Regions (offset : Nat) :
    (b2prepare8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare8
  cbv

theorem b2prepare9Regions (offset : Nat) :
    (b2prepare9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare9
  cbv

theorem b2prepare10Regions (offset : Nat) :
    (b2prepare10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare10
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
