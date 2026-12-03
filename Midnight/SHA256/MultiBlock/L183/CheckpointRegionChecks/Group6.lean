import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b1expand16Regions (offset : Nat) :
    (b1expand16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand16
  cbv

theorem b1expand17Regions (offset : Nat) :
    (b1expand17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand17
  cbv

theorem b1expand18Regions (offset : Nat) :
    (b1expand18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand18
  cbv

theorem b1expand19Regions (offset : Nat) :
    (b1expand19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand19
  cbv

theorem b1expand20Regions (offset : Nat) :
    (b1expand20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand20
  cbv

theorem b1expand21Regions (offset : Nat) :
    (b1expand21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand21
  cbv

theorem b1expand22Regions (offset : Nat) :
    (b1expand22Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand22
  cbv

theorem b1expand23Regions (offset : Nat) :
    (b1expand23Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand23
  cbv

theorem b1expand24Regions (offset : Nat) :
    (b1expand24Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand24
  cbv

theorem b1expand25Regions (offset : Nat) :
    (b1expand25Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand25
  cbv

theorem b1expand26Regions (offset : Nat) :
    (b1expand26Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand26
  cbv

theorem b1expand27Regions (offset : Nat) :
    (b1expand27Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand27
  cbv

theorem b1expand28Regions (offset : Nat) :
    (b1expand28Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand28
  cbv

theorem b1expand29Regions (offset : Nat) :
    (b1expand29Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand29
  cbv

theorem b1expand30Regions (offset : Nat) :
    (b1expand30Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand30
  cbv

theorem b1expand31Regions (offset : Nat) :
    (b1expand31Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand31
  cbv

theorem b1expand32Regions (offset : Nat) :
    (b1expand32Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand32
  cbv

theorem b1expand33Regions (offset : Nat) :
    (b1expand33Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand33
  cbv

theorem b1expand34Regions (offset : Nat) :
    (b1expand34Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand34
  cbv

theorem b1expand35Regions (offset : Nat) :
    (b1expand35Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand35
  cbv

theorem b1expand36Regions (offset : Nat) :
    (b1expand36Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand36
  cbv

theorem b1expand37Regions (offset : Nat) :
    (b1expand37Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand37
  cbv

theorem b1expand38Regions (offset : Nat) :
    (b1expand38Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand38
  cbv

theorem b1expand39Regions (offset : Nat) :
    (b1expand39Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand39
  cbv

theorem b1expand40Regions (offset : Nat) :
    (b1expand40Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1expand40
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
