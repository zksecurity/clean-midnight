import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b1round2Regions (offset : Nat) :
    (b1round2Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round2
  cbv

theorem b1round3Regions (offset : Nat) :
    (b1round3Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round3
  cbv

theorem b1round4Regions (offset : Nat) :
    (b1round4Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round4
  cbv

theorem b1round5Regions (offset : Nat) :
    (b1round5Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round5
  cbv

theorem b1round6Regions (offset : Nat) :
    (b1round6Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round6
  cbv

theorem b1round7Regions (offset : Nat) :
    (b1round7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round7
  cbv

theorem b1round8Regions (offset : Nat) :
    (b1round8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round8
  cbv

theorem b1round9Regions (offset : Nat) :
    (b1round9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round9
  cbv

theorem b1round10Regions (offset : Nat) :
    (b1round10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round10
  cbv

theorem b1round11Regions (offset : Nat) :
    (b1round11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round11
  cbv

theorem b1round12Regions (offset : Nat) :
    (b1round12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round12
  cbv

theorem b1round13Regions (offset : Nat) :
    (b1round13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round13
  cbv

theorem b1round14Regions (offset : Nat) :
    (b1round14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round14
  cbv

theorem b1round15Regions (offset : Nat) :
    (b1round15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round15
  cbv

theorem b1round16Regions (offset : Nat) :
    (b1round16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round16
  cbv

theorem b1round17Regions (offset : Nat) :
    (b1round17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round17
  cbv

theorem b1round18Regions (offset : Nat) :
    (b1round18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round18
  cbv

theorem b1round19Regions (offset : Nat) :
    (b1round19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round19
  cbv

theorem b1round20Regions (offset : Nat) :
    (b1round20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round20
  cbv

theorem b1round21Regions (offset : Nat) :
    (b1round21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round21
  cbv

theorem b1round22Regions (offset : Nat) :
    (b1round22Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round22
  cbv

theorem b1round23Regions (offset : Nat) :
    (b1round23Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round23
  cbv

theorem b1round24Regions (offset : Nat) :
    (b1round24Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round24
  cbv

theorem b1round25Regions (offset : Nat) :
    (b1round25Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round25
  cbv

theorem b1round26Regions (offset : Nat) :
    (b1round26Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b1round26
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
