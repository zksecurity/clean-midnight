import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b2round47Regions (offset : Nat) :
    (b2round47Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round47
  cbv

theorem b2round48Regions (offset : Nat) :
    (b2round48Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round48
  cbv

theorem b2round49Regions (offset : Nat) :
    (b2round49Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round49
  cbv

theorem b2round50Regions (offset : Nat) :
    (b2round50Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round50
  cbv

theorem b2round51Regions (offset : Nat) :
    (b2round51Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round51
  cbv

theorem b2round52Regions (offset : Nat) :
    (b2round52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round52
  cbv

theorem b2round53Regions (offset : Nat) :
    (b2round53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round53
  cbv

theorem b2round54Regions (offset : Nat) :
    (b2round54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round54
  cbv

theorem b2round55Regions (offset : Nat) :
    (b2round55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round55
  cbv

theorem b2round56Regions (offset : Nat) :
    (b2round56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round56
  cbv

theorem b2round57Regions (offset : Nat) :
    (b2round57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round57
  cbv

theorem b2round58Regions (offset : Nat) :
    (b2round58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round58
  cbv

theorem b2round59Regions (offset : Nat) :
    (b2round59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round59
  cbv

theorem b2round60Regions (offset : Nat) :
    (b2round60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round60
  cbv

theorem b2round61Regions (offset : Nat) :
    (b2round61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round61
  cbv

theorem b2round62Regions (offset : Nat) :
    (b2round62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round62
  cbv

theorem b2round63Regions (offset : Nat) :
    (b2round63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round63
  cbv

theorem b2feedforwardRegions (offset : Nat) :
    (b2feedforwardOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2feedforward
  cbv

theorem serialize0Regions (offset : Nat) :
    (serialize0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize0
  cbv

theorem serialize1Regions (offset : Nat) :
    (serialize1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize1
  cbv

theorem serialize2Regions (offset : Nat) :
    (serialize2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize2
  cbv

theorem serialize3Regions (offset : Nat) :
    (serialize3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize3
  cbv

theorem serialize4Regions (offset : Nat) :
    (serialize4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize4
  cbv

theorem serialize5Regions (offset : Nat) :
    (serialize5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize5
  cbv

theorem serialize6Regions (offset : Nat) :
    (serialize6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize6
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
