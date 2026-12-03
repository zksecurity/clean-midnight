import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b2round47Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round47Operations offset) = b2round47Shapes := by
  multiblock_unfold b2round47
  cbv

theorem b2round48Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round48Operations offset) = b2round48Shapes := by
  multiblock_unfold b2round48
  cbv

theorem b2round49Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round49Operations offset) = b2round49Shapes := by
  multiblock_unfold b2round49
  cbv

theorem b2round50Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round50Operations offset) = b2round50Shapes := by
  multiblock_unfold b2round50
  cbv

theorem b2round51Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round51Operations offset) = b2round51Shapes := by
  multiblock_unfold b2round51
  cbv

theorem b2round52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round52Operations offset) = b2round52Shapes := by
  multiblock_unfold b2round52
  cbv

theorem b2round53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round53Operations offset) = b2round53Shapes := by
  multiblock_unfold b2round53
  cbv

theorem b2round54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round54Operations offset) = b2round54Shapes := by
  multiblock_unfold b2round54
  cbv

theorem b2round55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round55Operations offset) = b2round55Shapes := by
  multiblock_unfold b2round55
  cbv

theorem b2round56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round56Operations offset) = b2round56Shapes := by
  multiblock_unfold b2round56
  cbv

theorem b2round57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round57Operations offset) = b2round57Shapes := by
  multiblock_unfold b2round57
  cbv

theorem b2round58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round58Operations offset) = b2round58Shapes := by
  multiblock_unfold b2round58
  cbv

theorem b2round59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round59Operations offset) = b2round59Shapes := by
  multiblock_unfold b2round59
  cbv

theorem b2round60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round60Operations offset) = b2round60Shapes := by
  multiblock_unfold b2round60
  cbv

theorem b2round61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round61Operations offset) = b2round61Shapes := by
  multiblock_unfold b2round61
  cbv

theorem b2round62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round62Operations offset) = b2round62Shapes := by
  multiblock_unfold b2round62
  cbv

theorem b2round63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round63Operations offset) = b2round63Shapes := by
  multiblock_unfold b2round63
  cbv

theorem b2feedforwardShapes_eq (offset : Nat) :
    SimpleShapes.observe (b2feedforwardOperations offset) = b2feedforwardShapes := by
  multiblock_unfold b2feedforward
  cbv

theorem serialize0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize0Operations offset) = serialize0Shapes := by
  multiblock_unfold serialize0
  cbv

theorem serialize1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize1Operations offset) = serialize1Shapes := by
  multiblock_unfold serialize1
  cbv

theorem serialize2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize2Operations offset) = serialize2Shapes := by
  multiblock_unfold serialize2
  cbv

theorem serialize3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize3Operations offset) = serialize3Shapes := by
  multiblock_unfold serialize3
  cbv

theorem serialize4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize4Operations offset) = serialize4Shapes := by
  multiblock_unfold serialize4
  cbv

theorem serialize5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize5Operations offset) = serialize5Shapes := by
  multiblock_unfold serialize5
  cbv

theorem serialize6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize6Operations offset) = serialize6Shapes := by
  multiblock_unfold serialize6
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
