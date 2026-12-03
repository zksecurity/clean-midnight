import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b0round57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round57Operations offset) = b0round57Shapes := by
  multiblock_unfold b0round57
  cbv

theorem b0round58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round58Operations offset) = b0round58Shapes := by
  multiblock_unfold b0round58
  cbv

theorem b0round59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round59Operations offset) = b0round59Shapes := by
  multiblock_unfold b0round59
  cbv

theorem b0round60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round60Operations offset) = b0round60Shapes := by
  multiblock_unfold b0round60
  cbv

theorem b0round61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round61Operations offset) = b0round61Shapes := by
  multiblock_unfold b0round61
  cbv

theorem b0round62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round62Operations offset) = b0round62Shapes := by
  multiblock_unfold b0round62
  cbv

theorem b0round63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round63Operations offset) = b0round63Shapes := by
  multiblock_unfold b0round63
  cbv

theorem b0feedforwardShapes_eq (offset : Nat) :
    SimpleShapes.observe (b0feedforwardOperations offset) = b0feedforwardShapes := by
  multiblock_unfold b0feedforward
  cbv

theorem b1packingShapes_eq (offset : Nat) :
    SimpleShapes.observe (b1packingOperations offset) = b1packingShapes := by
  multiblock_unfold b1packing
  cbv

theorem b1prepare0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare0Operations offset) = b1prepare0Shapes := by
  multiblock_unfold b1prepare0
  cbv

theorem b1prepare1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare1Operations offset) = b1prepare1Shapes := by
  multiblock_unfold b1prepare1
  cbv

theorem b1prepare2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare2Operations offset) = b1prepare2Shapes := by
  multiblock_unfold b1prepare2
  cbv

theorem b1prepare3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare3Operations offset) = b1prepare3Shapes := by
  multiblock_unfold b1prepare3
  cbv

theorem b1prepare4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare4Operations offset) = b1prepare4Shapes := by
  multiblock_unfold b1prepare4
  cbv

theorem b1prepare5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare5Operations offset) = b1prepare5Shapes := by
  multiblock_unfold b1prepare5
  cbv

theorem b1prepare6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare6Operations offset) = b1prepare6Shapes := by
  multiblock_unfold b1prepare6
  cbv

theorem b1prepare7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare7Operations offset) = b1prepare7Shapes := by
  multiblock_unfold b1prepare7
  cbv

theorem b1prepare8Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare8Operations offset) = b1prepare8Shapes := by
  multiblock_unfold b1prepare8
  cbv

theorem b1prepare9Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare9Operations offset) = b1prepare9Shapes := by
  multiblock_unfold b1prepare9
  cbv

theorem b1prepare10Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare10Operations offset) = b1prepare10Shapes := by
  multiblock_unfold b1prepare10
  cbv

theorem b1prepare11Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare11Operations offset) = b1prepare11Shapes := by
  multiblock_unfold b1prepare11
  cbv

theorem b1prepare12Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare12Operations offset) = b1prepare12Shapes := by
  multiblock_unfold b1prepare12
  cbv

theorem b1prepare13Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare13Operations offset) = b1prepare13Shapes := by
  multiblock_unfold b1prepare13
  cbv

theorem b1prepare14Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare14Operations offset) = b1prepare14Shapes := by
  multiblock_unfold b1prepare14
  cbv

theorem b1prepare15Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1prepare15Operations offset) = b1prepare15Shapes := by
  multiblock_unfold b1prepare15
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
