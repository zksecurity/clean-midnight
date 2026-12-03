import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b0round7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round7Operations offset) = b0round7Shapes := by
  multiblock_unfold b0round7
  cbv

theorem b0round8Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round8Operations offset) = b0round8Shapes := by
  multiblock_unfold b0round8
  cbv

theorem b0round9Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round9Operations offset) = b0round9Shapes := by
  multiblock_unfold b0round9
  cbv

theorem b0round10Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round10Operations offset) = b0round10Shapes := by
  multiblock_unfold b0round10
  cbv

theorem b0round11Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round11Operations offset) = b0round11Shapes := by
  multiblock_unfold b0round11
  cbv

theorem b0round12Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round12Operations offset) = b0round12Shapes := by
  multiblock_unfold b0round12
  cbv

theorem b0round13Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round13Operations offset) = b0round13Shapes := by
  multiblock_unfold b0round13
  cbv

theorem b0round14Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round14Operations offset) = b0round14Shapes := by
  multiblock_unfold b0round14
  cbv

theorem b0round15Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round15Operations offset) = b0round15Shapes := by
  multiblock_unfold b0round15
  cbv

theorem b0round16Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round16Operations offset) = b0round16Shapes := by
  multiblock_unfold b0round16
  cbv

theorem b0round17Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round17Operations offset) = b0round17Shapes := by
  multiblock_unfold b0round17
  cbv

theorem b0round18Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round18Operations offset) = b0round18Shapes := by
  multiblock_unfold b0round18
  cbv

theorem b0round19Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round19Operations offset) = b0round19Shapes := by
  multiblock_unfold b0round19
  cbv

theorem b0round20Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round20Operations offset) = b0round20Shapes := by
  multiblock_unfold b0round20
  cbv

theorem b0round21Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round21Operations offset) = b0round21Shapes := by
  multiblock_unfold b0round21
  cbv

theorem b0round22Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round22Operations offset) = b0round22Shapes := by
  multiblock_unfold b0round22
  cbv

theorem b0round23Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round23Operations offset) = b0round23Shapes := by
  multiblock_unfold b0round23
  cbv

theorem b0round24Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round24Operations offset) = b0round24Shapes := by
  multiblock_unfold b0round24
  cbv

theorem b0round25Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round25Operations offset) = b0round25Shapes := by
  multiblock_unfold b0round25
  cbv

theorem b0round26Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round26Operations offset) = b0round26Shapes := by
  multiblock_unfold b0round26
  cbv

theorem b0round27Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round27Operations offset) = b0round27Shapes := by
  multiblock_unfold b0round27
  cbv

theorem b0round28Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round28Operations offset) = b0round28Shapes := by
  multiblock_unfold b0round28
  cbv

theorem b0round29Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round29Operations offset) = b0round29Shapes := by
  multiblock_unfold b0round29
  cbv

theorem b0round30Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round30Operations offset) = b0round30Shapes := by
  multiblock_unfold b0round30
  cbv

theorem b0round31Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round31Operations offset) = b0round31Shapes := by
  multiblock_unfold b0round31
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
