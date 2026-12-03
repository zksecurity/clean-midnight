import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b2expand61Regions (offset : Nat) :
    (b2expand61Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand61
  cbv

theorem b2expand62Regions (offset : Nat) :
    (b2expand62Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand62
  cbv

theorem b2expand63Regions (offset : Nat) :
    (b2expand63Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2expand63
  cbv

theorem b2round0Regions (offset : Nat) :
    (b2round0Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round0
  cbv

theorem b2round1Regions (offset : Nat) :
    (b2round1Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round1
  cbv

theorem b2round2Regions (offset : Nat) :
    (b2round2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round2
  cbv

theorem b2round3Regions (offset : Nat) :
    (b2round3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round3
  cbv

theorem b2round4Regions (offset : Nat) :
    (b2round4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round4
  cbv

theorem b2round5Regions (offset : Nat) :
    (b2round5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round5
  cbv

theorem b2round6Regions (offset : Nat) :
    (b2round6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round6
  cbv

theorem b2round7Regions (offset : Nat) :
    (b2round7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round7
  cbv

theorem b2round8Regions (offset : Nat) :
    (b2round8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round8
  cbv

theorem b2round9Regions (offset : Nat) :
    (b2round9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round9
  cbv

theorem b2round10Regions (offset : Nat) :
    (b2round10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round10
  cbv

theorem b2round11Regions (offset : Nat) :
    (b2round11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round11
  cbv

theorem b2round12Regions (offset : Nat) :
    (b2round12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round12
  cbv

theorem b2round13Regions (offset : Nat) :
    (b2round13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round13
  cbv

theorem b2round14Regions (offset : Nat) :
    (b2round14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round14
  cbv

theorem b2round15Regions (offset : Nat) :
    (b2round15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round15
  cbv

theorem b2round16Regions (offset : Nat) :
    (b2round16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round16
  cbv

theorem b2round17Regions (offset : Nat) :
    (b2round17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round17
  cbv

theorem b2round18Regions (offset : Nat) :
    (b2round18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round18
  cbv

theorem b2round19Regions (offset : Nat) :
    (b2round19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round19
  cbv

theorem b2round20Regions (offset : Nat) :
    (b2round20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round20
  cbv

theorem b2round21Regions (offset : Nat) :
    (b2round21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b2round21
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
