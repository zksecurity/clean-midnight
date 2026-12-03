import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b1round52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round52Operations offset) = b1round52Shapes := by
  multiblock_unfold b1round52
  cbv

theorem b1round53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round53Operations offset) = b1round53Shapes := by
  multiblock_unfold b1round53
  cbv

theorem b1round54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round54Operations offset) = b1round54Shapes := by
  multiblock_unfold b1round54
  cbv

theorem b1round55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round55Operations offset) = b1round55Shapes := by
  multiblock_unfold b1round55
  cbv

theorem b1round56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round56Operations offset) = b1round56Shapes := by
  multiblock_unfold b1round56
  cbv

theorem b1round57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round57Operations offset) = b1round57Shapes := by
  multiblock_unfold b1round57
  cbv

theorem b1round58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round58Operations offset) = b1round58Shapes := by
  multiblock_unfold b1round58
  cbv

theorem b1round59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round59Operations offset) = b1round59Shapes := by
  multiblock_unfold b1round59
  cbv

theorem b1round60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round60Operations offset) = b1round60Shapes := by
  multiblock_unfold b1round60
  cbv

theorem b1round61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round61Operations offset) = b1round61Shapes := by
  multiblock_unfold b1round61
  cbv

theorem b1round62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round62Operations offset) = b1round62Shapes := by
  multiblock_unfold b1round62
  cbv

theorem b1round63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round63Operations offset) = b1round63Shapes := by
  multiblock_unfold b1round63
  cbv

theorem b1feedforwardShapes_eq (offset : Nat) :
    SimpleShapes.observe (b1feedforwardOperations offset) = b1feedforwardShapes := by
  multiblock_unfold b1feedforward
  cbv

theorem b2packingShapes_eq (offset : Nat) :
    SimpleShapes.observe (b2packingOperations offset) = b2packingShapes := by
  multiblock_unfold b2packing
  cbv

theorem b2prepare0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare0Operations offset) = b2prepare0Shapes := by
  multiblock_unfold b2prepare0
  cbv

theorem b2prepare1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare1Operations offset) = b2prepare1Shapes := by
  multiblock_unfold b2prepare1
  cbv

theorem b2prepare2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare2Operations offset) = b2prepare2Shapes := by
  multiblock_unfold b2prepare2
  cbv

theorem b2prepare3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare3Operations offset) = b2prepare3Shapes := by
  multiblock_unfold b2prepare3
  cbv

theorem b2prepare4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare4Operations offset) = b2prepare4Shapes := by
  multiblock_unfold b2prepare4
  cbv

theorem b2prepare5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare5Operations offset) = b2prepare5Shapes := by
  multiblock_unfold b2prepare5
  cbv

theorem b2prepare6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare6Operations offset) = b2prepare6Shapes := by
  multiblock_unfold b2prepare6
  cbv

theorem b2prepare7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare7Operations offset) = b2prepare7Shapes := by
  multiblock_unfold b2prepare7
  cbv

theorem b2prepare8Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare8Operations offset) = b2prepare8Shapes := by
  multiblock_unfold b2prepare8
  cbv

theorem b2prepare9Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare9Operations offset) = b2prepare9Shapes := by
  multiblock_unfold b2prepare9
  cbv

theorem b2prepare10Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare10Operations offset) = b2prepare10Shapes := by
  multiblock_unfold b2prepare10
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
