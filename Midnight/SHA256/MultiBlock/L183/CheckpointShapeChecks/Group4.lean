import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b0round32Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round32Operations offset) = b0round32Shapes := by
  multiblock_unfold b0round32
  cbv

theorem b0round33Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round33Operations offset) = b0round33Shapes := by
  multiblock_unfold b0round33
  cbv

theorem b0round34Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round34Operations offset) = b0round34Shapes := by
  multiblock_unfold b0round34
  cbv

theorem b0round35Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round35Operations offset) = b0round35Shapes := by
  multiblock_unfold b0round35
  cbv

theorem b0round36Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round36Operations offset) = b0round36Shapes := by
  multiblock_unfold b0round36
  cbv

theorem b0round37Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round37Operations offset) = b0round37Shapes := by
  multiblock_unfold b0round37
  cbv

theorem b0round38Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round38Operations offset) = b0round38Shapes := by
  multiblock_unfold b0round38
  cbv

theorem b0round39Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round39Operations offset) = b0round39Shapes := by
  multiblock_unfold b0round39
  cbv

theorem b0round40Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round40Operations offset) = b0round40Shapes := by
  multiblock_unfold b0round40
  cbv

theorem b0round41Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round41Operations offset) = b0round41Shapes := by
  multiblock_unfold b0round41
  cbv

theorem b0round42Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round42Operations offset) = b0round42Shapes := by
  multiblock_unfold b0round42
  cbv

theorem b0round43Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round43Operations offset) = b0round43Shapes := by
  multiblock_unfold b0round43
  cbv

theorem b0round44Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round44Operations offset) = b0round44Shapes := by
  multiblock_unfold b0round44
  cbv

theorem b0round45Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round45Operations offset) = b0round45Shapes := by
  multiblock_unfold b0round45
  cbv

theorem b0round46Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round46Operations offset) = b0round46Shapes := by
  multiblock_unfold b0round46
  cbv

theorem b0round47Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round47Operations offset) = b0round47Shapes := by
  multiblock_unfold b0round47
  cbv

theorem b0round48Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round48Operations offset) = b0round48Shapes := by
  multiblock_unfold b0round48
  cbv

theorem b0round49Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round49Operations offset) = b0round49Shapes := by
  multiblock_unfold b0round49
  cbv

theorem b0round50Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round50Operations offset) = b0round50Shapes := by
  multiblock_unfold b0round50
  cbv

theorem b0round51Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round51Operations offset) = b0round51Shapes := by
  multiblock_unfold b0round51
  cbv

theorem b0round52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round52Operations offset) = b0round52Shapes := by
  multiblock_unfold b0round52
  cbv

theorem b0round53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round53Operations offset) = b0round53Shapes := by
  multiblock_unfold b0round53
  cbv

theorem b0round54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round54Operations offset) = b0round54Shapes := by
  multiblock_unfold b0round54
  cbv

theorem b0round55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round55Operations offset) = b0round55Shapes := by
  multiblock_unfold b0round55
  cbv

theorem b0round56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round56Operations offset) = b0round56Shapes := by
  multiblock_unfold b0round56
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
