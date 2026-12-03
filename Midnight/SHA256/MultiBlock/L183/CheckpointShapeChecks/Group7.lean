import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b1expand41Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand41Operations offset) = b1expand41Shapes := by
  multiblock_unfold b1expand41
  cbv

theorem b1expand42Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand42Operations offset) = b1expand42Shapes := by
  multiblock_unfold b1expand42
  cbv

theorem b1expand43Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand43Operations offset) = b1expand43Shapes := by
  multiblock_unfold b1expand43
  cbv

theorem b1expand44Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand44Operations offset) = b1expand44Shapes := by
  multiblock_unfold b1expand44
  cbv

theorem b1expand45Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand45Operations offset) = b1expand45Shapes := by
  multiblock_unfold b1expand45
  cbv

theorem b1expand46Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand46Operations offset) = b1expand46Shapes := by
  multiblock_unfold b1expand46
  cbv

theorem b1expand47Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand47Operations offset) = b1expand47Shapes := by
  multiblock_unfold b1expand47
  cbv

theorem b1expand48Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand48Operations offset) = b1expand48Shapes := by
  multiblock_unfold b1expand48
  cbv

theorem b1expand49Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand49Operations offset) = b1expand49Shapes := by
  multiblock_unfold b1expand49
  cbv

theorem b1expand50Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand50Operations offset) = b1expand50Shapes := by
  multiblock_unfold b1expand50
  cbv

theorem b1expand51Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand51Operations offset) = b1expand51Shapes := by
  multiblock_unfold b1expand51
  cbv

theorem b1expand52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand52Operations offset) = b1expand52Shapes := by
  multiblock_unfold b1expand52
  cbv

theorem b1expand53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand53Operations offset) = b1expand53Shapes := by
  multiblock_unfold b1expand53
  cbv

theorem b1expand54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand54Operations offset) = b1expand54Shapes := by
  multiblock_unfold b1expand54
  cbv

theorem b1expand55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand55Operations offset) = b1expand55Shapes := by
  multiblock_unfold b1expand55
  cbv

theorem b1expand56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand56Operations offset) = b1expand56Shapes := by
  multiblock_unfold b1expand56
  cbv

theorem b1expand57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand57Operations offset) = b1expand57Shapes := by
  multiblock_unfold b1expand57
  cbv

theorem b1expand58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand58Operations offset) = b1expand58Shapes := by
  multiblock_unfold b1expand58
  cbv

theorem b1expand59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand59Operations offset) = b1expand59Shapes := by
  multiblock_unfold b1expand59
  cbv

theorem b1expand60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand60Operations offset) = b1expand60Shapes := by
  multiblock_unfold b1expand60
  cbv

theorem b1expand61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand61Operations offset) = b1expand61Shapes := by
  multiblock_unfold b1expand61
  cbv

theorem b1expand62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand62Operations offset) = b1expand62Shapes := by
  multiblock_unfold b1expand62
  cbv

theorem b1expand63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand63Operations offset) = b1expand63Shapes := by
  multiblock_unfold b1expand63
  cbv

theorem b1round0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round0Operations offset) = b1round0Shapes := by
  multiblock_unfold b1round0
  cbv

theorem b1round1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1round1Operations offset) = b1round1Shapes := by
  multiblock_unfold b1round1
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
