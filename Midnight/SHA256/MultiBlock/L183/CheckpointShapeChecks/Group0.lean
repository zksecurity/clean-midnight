import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem inputShapes_eq (offset : Nat) :
    SimpleShapes.observe (inputOperations offset) = inputShapes := by
  multiblock_unfold input
  cbv

theorem initialShapes_eq (offset : Nat) :
    SimpleShapes.observe (initialOperations offset) = initialShapes := by
  multiblock_unfold initial
  cbv

theorem paddingShapes_eq (offset : Nat) :
    SimpleShapes.observe (paddingOperations offset) = paddingShapes := by
  multiblock_unfold padding
  cbv

theorem b0packingShapes_eq (offset : Nat) :
    SimpleShapes.observe (b0packingOperations offset) = b0packingShapes := by
  multiblock_unfold b0packing
  cbv

theorem b0prepare0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare0Operations offset) = b0prepare0Shapes := by
  multiblock_unfold b0prepare0
  cbv

theorem b0prepare1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare1Operations offset) = b0prepare1Shapes := by
  multiblock_unfold b0prepare1
  cbv

theorem b0prepare2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare2Operations offset) = b0prepare2Shapes := by
  multiblock_unfold b0prepare2
  cbv

theorem b0prepare3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare3Operations offset) = b0prepare3Shapes := by
  multiblock_unfold b0prepare3
  cbv

theorem b0prepare4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare4Operations offset) = b0prepare4Shapes := by
  multiblock_unfold b0prepare4
  cbv

theorem b0prepare5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare5Operations offset) = b0prepare5Shapes := by
  multiblock_unfold b0prepare5
  cbv

theorem b0prepare6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare6Operations offset) = b0prepare6Shapes := by
  multiblock_unfold b0prepare6
  cbv

theorem b0prepare7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare7Operations offset) = b0prepare7Shapes := by
  multiblock_unfold b0prepare7
  cbv

theorem b0prepare8Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare8Operations offset) = b0prepare8Shapes := by
  multiblock_unfold b0prepare8
  cbv

theorem b0prepare9Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare9Operations offset) = b0prepare9Shapes := by
  multiblock_unfold b0prepare9
  cbv

theorem b0prepare10Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare10Operations offset) = b0prepare10Shapes := by
  multiblock_unfold b0prepare10
  cbv

theorem b0prepare11Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare11Operations offset) = b0prepare11Shapes := by
  multiblock_unfold b0prepare11
  cbv

theorem b0prepare12Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare12Operations offset) = b0prepare12Shapes := by
  multiblock_unfold b0prepare12
  cbv

theorem b0prepare13Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare13Operations offset) = b0prepare13Shapes := by
  multiblock_unfold b0prepare13
  cbv

theorem b0prepare14Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare14Operations offset) = b0prepare14Shapes := by
  multiblock_unfold b0prepare14
  cbv

theorem b0prepare15Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0prepare15Operations offset) = b0prepare15Shapes := by
  multiblock_unfold b0prepare15
  cbv

theorem b0expand16Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand16Operations offset) = b0expand16Shapes := by
  multiblock_unfold b0expand16
  cbv

theorem b0expand17Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand17Operations offset) = b0expand17Shapes := by
  multiblock_unfold b0expand17
  cbv

theorem b0expand18Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand18Operations offset) = b0expand18Shapes := by
  multiblock_unfold b0expand18
  cbv

theorem b0expand19Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand19Operations offset) = b0expand19Shapes := by
  multiblock_unfold b0expand19
  cbv

theorem b0expand20Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand20Operations offset) = b0expand20Shapes := by
  multiblock_unfold b0expand20
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
