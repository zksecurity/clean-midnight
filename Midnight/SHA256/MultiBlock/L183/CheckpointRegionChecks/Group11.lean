import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b2prepare11Regions (offset : Nat) :
    (b2prepare11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare11
  cbv

theorem b2prepare12Regions (offset : Nat) :
    (b2prepare12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare12
  cbv

theorem b2prepare13Regions (offset : Nat) :
    (b2prepare13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare13
  cbv

theorem b2prepare14Regions (offset : Nat) :
    (b2prepare14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare14
  cbv

theorem b2prepare15Regions (offset : Nat) :
    (b2prepare15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2prepare15
  cbv

theorem b2expand16Regions (offset : Nat) :
    (b2expand16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand16
  cbv

theorem b2expand17Regions (offset : Nat) :
    (b2expand17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand17
  cbv

theorem b2expand18Regions (offset : Nat) :
    (b2expand18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand18
  cbv

theorem b2expand19Regions (offset : Nat) :
    (b2expand19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand19
  cbv

theorem b2expand20Regions (offset : Nat) :
    (b2expand20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand20
  cbv

theorem b2expand21Regions (offset : Nat) :
    (b2expand21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand21
  cbv

theorem b2expand22Regions (offset : Nat) :
    (b2expand22Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand22
  cbv

theorem b2expand23Regions (offset : Nat) :
    (b2expand23Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand23
  cbv

theorem b2expand24Regions (offset : Nat) :
    (b2expand24Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand24
  cbv

theorem b2expand25Regions (offset : Nat) :
    (b2expand25Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand25
  cbv

theorem b2expand26Regions (offset : Nat) :
    (b2expand26Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand26
  cbv

theorem b2expand27Regions (offset : Nat) :
    (b2expand27Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand27
  cbv

theorem b2expand28Regions (offset : Nat) :
    (b2expand28Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand28
  cbv

theorem b2expand29Regions (offset : Nat) :
    (b2expand29Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand29
  cbv

theorem b2expand30Regions (offset : Nat) :
    (b2expand30Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand30
  cbv

theorem b2expand31Regions (offset : Nat) :
    (b2expand31Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand31
  cbv

theorem b2expand32Regions (offset : Nat) :
    (b2expand32Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand32
  cbv

theorem b2expand33Regions (offset : Nat) :
    (b2expand33Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand33
  cbv

theorem b2expand34Regions (offset : Nat) :
    (b2expand34Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand34
  cbv

theorem b2expand35Regions (offset : Nat) :
    (b2expand35Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand35
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
