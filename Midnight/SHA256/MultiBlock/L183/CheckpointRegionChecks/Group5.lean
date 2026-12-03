import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b0round57Regions (offset : Nat) :
    (b0round57Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round57
  cbv

theorem b0round58Regions (offset : Nat) :
    (b0round58Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round58
  cbv

theorem b0round59Regions (offset : Nat) :
    (b0round59Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round59
  cbv

theorem b0round60Regions (offset : Nat) :
    (b0round60Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round60
  cbv

theorem b0round61Regions (offset : Nat) :
    (b0round61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round61
  cbv

theorem b0round62Regions (offset : Nat) :
    (b0round62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round62
  cbv

theorem b0round63Regions (offset : Nat) :
    (b0round63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round63
  cbv

theorem b0feedforwardRegions (offset : Nat) :
    (b0feedforwardOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0feedforward
  cbv

theorem b1packingRegions (offset : Nat) :
    (b1packingOperations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1packing
  cbv

theorem b1prepare0Regions (offset : Nat) :
    (b1prepare0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare0
  cbv

theorem b1prepare1Regions (offset : Nat) :
    (b1prepare1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare1
  cbv

theorem b1prepare2Regions (offset : Nat) :
    (b1prepare2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare2
  cbv

theorem b1prepare3Regions (offset : Nat) :
    (b1prepare3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare3
  cbv

theorem b1prepare4Regions (offset : Nat) :
    (b1prepare4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare4
  cbv

theorem b1prepare5Regions (offset : Nat) :
    (b1prepare5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare5
  cbv

theorem b1prepare6Regions (offset : Nat) :
    (b1prepare6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare6
  cbv

theorem b1prepare7Regions (offset : Nat) :
    (b1prepare7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare7
  cbv

theorem b1prepare8Regions (offset : Nat) :
    (b1prepare8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare8
  cbv

theorem b1prepare9Regions (offset : Nat) :
    (b1prepare9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare9
  cbv

theorem b1prepare10Regions (offset : Nat) :
    (b1prepare10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare10
  cbv

theorem b1prepare11Regions (offset : Nat) :
    (b1prepare11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare11
  cbv

theorem b1prepare12Regions (offset : Nat) :
    (b1prepare12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare12
  cbv

theorem b1prepare13Regions (offset : Nat) :
    (b1prepare13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare13
  cbv

theorem b1prepare14Regions (offset : Nat) :
    (b1prepare14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare14
  cbv

theorem b1prepare15Regions (offset : Nat) :
    (b1prepare15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1prepare15
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
