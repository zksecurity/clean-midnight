import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b0expand21Regions (offset : Nat) :
    (b0expand21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand21
  cbv

theorem b0expand22Regions (offset : Nat) :
    (b0expand22Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand22
  cbv

theorem b0expand23Regions (offset : Nat) :
    (b0expand23Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand23
  cbv

theorem b0expand24Regions (offset : Nat) :
    (b0expand24Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand24
  cbv

theorem b0expand25Regions (offset : Nat) :
    (b0expand25Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand25
  cbv

theorem b0expand26Regions (offset : Nat) :
    (b0expand26Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand26
  cbv

theorem b0expand27Regions (offset : Nat) :
    (b0expand27Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand27
  cbv

theorem b0expand28Regions (offset : Nat) :
    (b0expand28Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand28
  cbv

theorem b0expand29Regions (offset : Nat) :
    (b0expand29Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand29
  cbv

theorem b0expand30Regions (offset : Nat) :
    (b0expand30Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand30
  cbv

theorem b0expand31Regions (offset : Nat) :
    (b0expand31Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand31
  cbv

theorem b0expand32Regions (offset : Nat) :
    (b0expand32Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand32
  cbv

theorem b0expand33Regions (offset : Nat) :
    (b0expand33Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand33
  cbv

theorem b0expand34Regions (offset : Nat) :
    (b0expand34Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand34
  cbv

theorem b0expand35Regions (offset : Nat) :
    (b0expand35Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand35
  cbv

theorem b0expand36Regions (offset : Nat) :
    (b0expand36Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand36
  cbv

theorem b0expand37Regions (offset : Nat) :
    (b0expand37Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand37
  cbv

theorem b0expand38Regions (offset : Nat) :
    (b0expand38Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand38
  cbv

theorem b0expand39Regions (offset : Nat) :
    (b0expand39Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand39
  cbv

theorem b0expand40Regions (offset : Nat) :
    (b0expand40Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand40
  cbv

theorem b0expand41Regions (offset : Nat) :
    (b0expand41Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand41
  cbv

theorem b0expand42Regions (offset : Nat) :
    (b0expand42Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand42
  cbv

theorem b0expand43Regions (offset : Nat) :
    (b0expand43Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand43
  cbv

theorem b0expand44Regions (offset : Nat) :
    (b0expand44Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand44
  cbv

theorem b0expand45Regions (offset : Nat) :
    (b0expand45Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand45
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
