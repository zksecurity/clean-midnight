import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b0expand46Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand46Operations offset) = b0expand46Shapes := by
  multiblock_unfold b0expand46
  cbv

theorem b0expand47Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand47Operations offset) = b0expand47Shapes := by
  multiblock_unfold b0expand47
  cbv

theorem b0expand48Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand48Operations offset) = b0expand48Shapes := by
  multiblock_unfold b0expand48
  cbv

theorem b0expand49Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand49Operations offset) = b0expand49Shapes := by
  multiblock_unfold b0expand49
  cbv

theorem b0expand50Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand50Operations offset) = b0expand50Shapes := by
  multiblock_unfold b0expand50
  cbv

theorem b0expand51Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand51Operations offset) = b0expand51Shapes := by
  multiblock_unfold b0expand51
  cbv

theorem b0expand52Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand52Operations offset) = b0expand52Shapes := by
  multiblock_unfold b0expand52
  cbv

theorem b0expand53Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand53Operations offset) = b0expand53Shapes := by
  multiblock_unfold b0expand53
  cbv

theorem b0expand54Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand54Operations offset) = b0expand54Shapes := by
  multiblock_unfold b0expand54
  cbv

theorem b0expand55Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand55Operations offset) = b0expand55Shapes := by
  multiblock_unfold b0expand55
  cbv

theorem b0expand56Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand56Operations offset) = b0expand56Shapes := by
  multiblock_unfold b0expand56
  cbv

theorem b0expand57Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand57Operations offset) = b0expand57Shapes := by
  multiblock_unfold b0expand57
  cbv

theorem b0expand58Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand58Operations offset) = b0expand58Shapes := by
  multiblock_unfold b0expand58
  cbv

theorem b0expand59Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand59Operations offset) = b0expand59Shapes := by
  multiblock_unfold b0expand59
  cbv

theorem b0expand60Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand60Operations offset) = b0expand60Shapes := by
  multiblock_unfold b0expand60
  cbv

theorem b0expand61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand61Operations offset) = b0expand61Shapes := by
  multiblock_unfold b0expand61
  cbv

theorem b0expand62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand62Operations offset) = b0expand62Shapes := by
  multiblock_unfold b0expand62
  cbv

theorem b0expand63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand63Operations offset) = b0expand63Shapes := by
  multiblock_unfold b0expand63
  cbv

theorem b0round0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round0Operations offset) = b0round0Shapes := by
  multiblock_unfold b0round0
  cbv

theorem b0round1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round1Operations offset) = b0round1Shapes := by
  multiblock_unfold b0round1
  cbv

theorem b0round2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round2Operations offset) = b0round2Shapes := by
  multiblock_unfold b0round2
  cbv

theorem b0round3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round3Operations offset) = b0round3Shapes := by
  multiblock_unfold b0round3
  cbv

theorem b0round4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round4Operations offset) = b0round4Shapes := by
  multiblock_unfold b0round4
  cbv

theorem b0round5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round5Operations offset) = b0round5Shapes := by
  multiblock_unfold b0round5
  cbv

theorem b0round6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0round6Operations offset) = b0round6Shapes := by
  multiblock_unfold b0round6
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
