import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem inputRegions (offset : Nat) :
    (inputOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold input
  cbv

theorem initialRegions (offset : Nat) :
    (initialOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold initial
  cbv

theorem paddingRegions (offset : Nat) :
    (paddingOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold padding
  cbv

theorem b0packingRegions (offset : Nat) :
    (b0packingOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0packing
  cbv

theorem b0prepare0Regions (offset : Nat) :
    (b0prepare0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare0
  cbv

theorem b0prepare1Regions (offset : Nat) :
    (b0prepare1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare1
  cbv

theorem b0prepare2Regions (offset : Nat) :
    (b0prepare2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare2
  cbv

theorem b0prepare3Regions (offset : Nat) :
    (b0prepare3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare3
  cbv

theorem b0prepare4Regions (offset : Nat) :
    (b0prepare4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare4
  cbv

theorem b0prepare5Regions (offset : Nat) :
    (b0prepare5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare5
  cbv

theorem b0prepare6Regions (offset : Nat) :
    (b0prepare6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare6
  cbv

theorem b0prepare7Regions (offset : Nat) :
    (b0prepare7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare7
  cbv

theorem b0prepare8Regions (offset : Nat) :
    (b0prepare8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare8
  cbv

theorem b0prepare9Regions (offset : Nat) :
    (b0prepare9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare9
  cbv

theorem b0prepare10Regions (offset : Nat) :
    (b0prepare10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare10
  cbv

theorem b0prepare11Regions (offset : Nat) :
    (b0prepare11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare11
  cbv

theorem b0prepare12Regions (offset : Nat) :
    (b0prepare12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare12
  cbv

theorem b0prepare13Regions (offset : Nat) :
    (b0prepare13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare13
  cbv

theorem b0prepare14Regions (offset : Nat) :
    (b0prepare14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare14
  cbv

theorem b0prepare15Regions (offset : Nat) :
    (b0prepare15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0prepare15
  cbv

theorem b0expand16Regions (offset : Nat) :
    (b0expand16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand16
  cbv

theorem b0expand17Regions (offset : Nat) :
    (b0expand17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand17
  cbv

theorem b0expand18Regions (offset : Nat) :
    (b0expand18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand18
  cbv

theorem b0expand19Regions (offset : Nat) :
    (b0expand19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand19
  cbv

theorem b0expand20Regions (offset : Nat) :
    (b0expand20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0expand20
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
