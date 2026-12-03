import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b0round32Regions (offset : Nat) :
    (b0round32Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round32
  cbv

theorem b0round33Regions (offset : Nat) :
    (b0round33Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round33
  cbv

theorem b0round34Regions (offset : Nat) :
    (b0round34Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round34
  cbv

theorem b0round35Regions (offset : Nat) :
    (b0round35Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round35
  cbv

theorem b0round36Regions (offset : Nat) :
    (b0round36Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round36
  cbv

theorem b0round37Regions (offset : Nat) :
    (b0round37Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round37
  cbv

theorem b0round38Regions (offset : Nat) :
    (b0round38Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round38
  cbv

theorem b0round39Regions (offset : Nat) :
    (b0round39Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round39
  cbv

theorem b0round40Regions (offset : Nat) :
    (b0round40Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round40
  cbv

theorem b0round41Regions (offset : Nat) :
    (b0round41Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round41
  cbv

theorem b0round42Regions (offset : Nat) :
    (b0round42Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round42
  cbv

theorem b0round43Regions (offset : Nat) :
    (b0round43Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round43
  cbv

theorem b0round44Regions (offset : Nat) :
    (b0round44Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round44
  cbv

theorem b0round45Regions (offset : Nat) :
    (b0round45Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round45
  cbv

theorem b0round46Regions (offset : Nat) :
    (b0round46Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round46
  cbv

theorem b0round47Regions (offset : Nat) :
    (b0round47Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round47
  cbv

theorem b0round48Regions (offset : Nat) :
    (b0round48Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round48
  cbv

theorem b0round49Regions (offset : Nat) :
    (b0round49Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round49
  cbv

theorem b0round50Regions (offset : Nat) :
    (b0round50Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round50
  cbv

theorem b0round51Regions (offset : Nat) :
    (b0round51Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round51
  cbv

theorem b0round52Regions (offset : Nat) :
    (b0round52Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round52
  cbv

theorem b0round53Regions (offset : Nat) :
    (b0round53Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round53
  cbv

theorem b0round54Regions (offset : Nat) :
    (b0round54Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round54
  cbv

theorem b0round55Regions (offset : Nat) :
    (b0round55Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round55
  cbv

theorem b0round56Regions (offset : Nat) :
    (b0round56Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round56
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
