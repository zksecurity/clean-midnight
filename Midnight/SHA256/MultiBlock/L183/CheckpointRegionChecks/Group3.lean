import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem b0round7Regions (offset : Nat) :
    (b0round7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round7
  cbv

theorem b0round8Regions (offset : Nat) :
    (b0round8Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round8
  cbv

theorem b0round9Regions (offset : Nat) :
    (b0round9Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round9
  cbv

theorem b0round10Regions (offset : Nat) :
    (b0round10Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round10
  cbv

theorem b0round11Regions (offset : Nat) :
    (b0round11Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round11
  cbv

theorem b0round12Regions (offset : Nat) :
    (b0round12Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round12
  cbv

theorem b0round13Regions (offset : Nat) :
    (b0round13Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round13
  cbv

theorem b0round14Regions (offset : Nat) :
    (b0round14Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round14
  cbv

theorem b0round15Regions (offset : Nat) :
    (b0round15Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round15
  cbv

theorem b0round16Regions (offset : Nat) :
    (b0round16Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round16
  cbv

theorem b0round17Regions (offset : Nat) :
    (b0round17Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round17
  cbv

theorem b0round18Regions (offset : Nat) :
    (b0round18Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round18
  cbv

theorem b0round19Regions (offset : Nat) :
    (b0round19Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round19
  cbv

theorem b0round20Regions (offset : Nat) :
    (b0round20Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round20
  cbv

theorem b0round21Regions (offset : Nat) :
    (b0round21Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round21
  cbv

theorem b0round22Regions (offset : Nat) :
    (b0round22Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round22
  cbv

theorem b0round23Regions (offset : Nat) :
    (b0round23Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round23
  cbv

theorem b0round24Regions (offset : Nat) :
    (b0round24Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round24
  cbv

theorem b0round25Regions (offset : Nat) :
    (b0round25Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round25
  cbv

theorem b0round26Regions (offset : Nat) :
    (b0round26Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round26
  cbv

theorem b0round27Regions (offset : Nat) :
    (b0round27Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round27
  cbv

theorem b0round28Regions (offset : Nat) :
    (b0round28Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round28
  cbv

theorem b0round29Regions (offset : Nat) :
    (b0round29Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round29
  cbv

theorem b0round30Regions (offset : Nat) :
    (b0round30Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round30
  cbv

theorem b0round31Regions (offset : Nat) :
    (b0round31Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold b0round31
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
