import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b2expand36Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand36Operations offset) = b2expand36Shapes := by
  multiblock_unfold b2expand36
  cbv

theorem b2expand37Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand37Operations offset) = b2expand37Shapes := by
  multiblock_unfold b2expand37
  cbv

theorem b2expand38Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand38Operations offset) = b2expand38Shapes := by
  multiblock_unfold b2expand38
  cbv

theorem b2expand39Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand39Operations offset) = b2expand39Shapes := by
  multiblock_unfold b2expand39
  cbv

theorem b2expand40Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand40Operations offset) = b2expand40Shapes := by
  multiblock_unfold b2expand40
  cbv

theorem b2expand41Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand41Operations offset) = b2expand41Shapes := by
  multiblock_unfold b2expand41
  cbv

theorem b2expand42Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand42Operations offset) = b2expand42Shapes := by
  multiblock_unfold b2expand42
  cbv

theorem b2expand43Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand43Operations offset) = b2expand43Shapes := by
  multiblock_unfold b2expand43
  cbv

theorem b2expand44Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand44Operations offset) = b2expand44Shapes := by
  multiblock_unfold b2expand44
  cbv

theorem b2expand45Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand45Operations offset) = b2expand45Shapes := by
  multiblock_unfold b2expand45
  cbv

theorem b2expand46Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand46Operations offset) = b2expand46Shapes := by
  multiblock_unfold b2expand46
  cbv

theorem b2expand47Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand47Operations offset) = b2expand47Shapes := by
  multiblock_unfold b2expand47
  cbv

theorem b2expand48Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand48Operations offset) = b2expand48Shapes := by
  multiblock_unfold b2expand48
  cbv

theorem b2expand49Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand49Operations offset) = b2expand49Shapes := by
  multiblock_unfold b2expand49
  cbv

theorem b2expand50Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand50Operations offset) = b2expand50Shapes := by
  multiblock_unfold b2expand50
  cbv

theorem b2expand51Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand51Operations offset) = b2expand51Shapes := by
  multiblock_unfold b2expand51
  cbv

theorem b2expand52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand52Operations offset) = b2expand52Shapes := by
  multiblock_unfold b2expand52
  cbv

theorem b2expand53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand53Operations offset) = b2expand53Shapes := by
  multiblock_unfold b2expand53
  cbv

theorem b2expand54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand54Operations offset) = b2expand54Shapes := by
  multiblock_unfold b2expand54
  cbv

theorem b2expand55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand55Operations offset) = b2expand55Shapes := by
  multiblock_unfold b2expand55
  cbv

theorem b2expand56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand56Operations offset) = b2expand56Shapes := by
  multiblock_unfold b2expand56
  cbv

theorem b2expand57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand57Operations offset) = b2expand57Shapes := by
  multiblock_unfold b2expand57
  cbv

theorem b2expand58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand58Operations offset) = b2expand58Shapes := by
  multiblock_unfold b2expand58
  cbv

theorem b2expand59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand59Operations offset) = b2expand59Shapes := by
  multiblock_unfold b2expand59
  cbv

theorem b2expand60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand60Operations offset) = b2expand60Shapes := by
  multiblock_unfold b2expand60
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
