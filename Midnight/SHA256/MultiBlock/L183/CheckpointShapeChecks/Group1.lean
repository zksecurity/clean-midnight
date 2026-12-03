import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b0expand21Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand21Operations offset) = b0expand21Shapes := by
  multiblock_unfold b0expand21
  cbv

theorem b0expand22Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand22Operations offset) = b0expand22Shapes := by
  multiblock_unfold b0expand22
  cbv

theorem b0expand23Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand23Operations offset) = b0expand23Shapes := by
  multiblock_unfold b0expand23
  cbv

theorem b0expand24Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand24Operations offset) = b0expand24Shapes := by
  multiblock_unfold b0expand24
  cbv

theorem b0expand25Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand25Operations offset) = b0expand25Shapes := by
  multiblock_unfold b0expand25
  cbv

theorem b0expand26Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand26Operations offset) = b0expand26Shapes := by
  multiblock_unfold b0expand26
  cbv

theorem b0expand27Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand27Operations offset) = b0expand27Shapes := by
  multiblock_unfold b0expand27
  cbv

theorem b0expand28Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand28Operations offset) = b0expand28Shapes := by
  multiblock_unfold b0expand28
  cbv

theorem b0expand29Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand29Operations offset) = b0expand29Shapes := by
  multiblock_unfold b0expand29
  cbv

theorem b0expand30Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand30Operations offset) = b0expand30Shapes := by
  multiblock_unfold b0expand30
  cbv

theorem b0expand31Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand31Operations offset) = b0expand31Shapes := by
  multiblock_unfold b0expand31
  cbv

theorem b0expand32Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand32Operations offset) = b0expand32Shapes := by
  multiblock_unfold b0expand32
  cbv

theorem b0expand33Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand33Operations offset) = b0expand33Shapes := by
  multiblock_unfold b0expand33
  cbv

theorem b0expand34Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand34Operations offset) = b0expand34Shapes := by
  multiblock_unfold b0expand34
  cbv

theorem b0expand35Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand35Operations offset) = b0expand35Shapes := by
  multiblock_unfold b0expand35
  cbv

theorem b0expand36Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand36Operations offset) = b0expand36Shapes := by
  multiblock_unfold b0expand36
  cbv

theorem b0expand37Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand37Operations offset) = b0expand37Shapes := by
  multiblock_unfold b0expand37
  cbv

theorem b0expand38Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand38Operations offset) = b0expand38Shapes := by
  multiblock_unfold b0expand38
  cbv

theorem b0expand39Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand39Operations offset) = b0expand39Shapes := by
  multiblock_unfold b0expand39
  cbv

theorem b0expand40Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand40Operations offset) = b0expand40Shapes := by
  multiblock_unfold b0expand40
  cbv

theorem b0expand41Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand41Operations offset) = b0expand41Shapes := by
  multiblock_unfold b0expand41
  cbv

theorem b0expand42Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand42Operations offset) = b0expand42Shapes := by
  multiblock_unfold b0expand42
  cbv

theorem b0expand43Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand43Operations offset) = b0expand43Shapes := by
  multiblock_unfold b0expand43
  cbv

theorem b0expand44Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand44Operations offset) = b0expand44Shapes := by
  multiblock_unfold b0expand44
  cbv

theorem b0expand45Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b0expand45Operations offset) = b0expand45Shapes := by
  multiblock_unfold b0expand45
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
