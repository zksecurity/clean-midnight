import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b1expand16Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand16Operations offset) = b1expand16Shapes := by
  multiblock_unfold b1expand16
  cbv

theorem b1expand17Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand17Operations offset) = b1expand17Shapes := by
  multiblock_unfold b1expand17
  cbv

theorem b1expand18Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand18Operations offset) = b1expand18Shapes := by
  multiblock_unfold b1expand18
  cbv

theorem b1expand19Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand19Operations offset) = b1expand19Shapes := by
  multiblock_unfold b1expand19
  cbv

theorem b1expand20Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand20Operations offset) = b1expand20Shapes := by
  multiblock_unfold b1expand20
  cbv

theorem b1expand21Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand21Operations offset) = b1expand21Shapes := by
  multiblock_unfold b1expand21
  cbv

theorem b1expand22Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand22Operations offset) = b1expand22Shapes := by
  multiblock_unfold b1expand22
  cbv

theorem b1expand23Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand23Operations offset) = b1expand23Shapes := by
  multiblock_unfold b1expand23
  cbv

theorem b1expand24Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand24Operations offset) = b1expand24Shapes := by
  multiblock_unfold b1expand24
  cbv

theorem b1expand25Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand25Operations offset) = b1expand25Shapes := by
  multiblock_unfold b1expand25
  cbv

theorem b1expand26Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand26Operations offset) = b1expand26Shapes := by
  multiblock_unfold b1expand26
  cbv

theorem b1expand27Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand27Operations offset) = b1expand27Shapes := by
  multiblock_unfold b1expand27
  cbv

theorem b1expand28Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand28Operations offset) = b1expand28Shapes := by
  multiblock_unfold b1expand28
  cbv

theorem b1expand29Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand29Operations offset) = b1expand29Shapes := by
  multiblock_unfold b1expand29
  cbv

theorem b1expand30Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand30Operations offset) = b1expand30Shapes := by
  multiblock_unfold b1expand30
  cbv

theorem b1expand31Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand31Operations offset) = b1expand31Shapes := by
  multiblock_unfold b1expand31
  cbv

theorem b1expand32Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand32Operations offset) = b1expand32Shapes := by
  multiblock_unfold b1expand32
  cbv

theorem b1expand33Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand33Operations offset) = b1expand33Shapes := by
  multiblock_unfold b1expand33
  cbv

theorem b1expand34Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand34Operations offset) = b1expand34Shapes := by
  multiblock_unfold b1expand34
  cbv

theorem b1expand35Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand35Operations offset) = b1expand35Shapes := by
  multiblock_unfold b1expand35
  cbv

theorem b1expand36Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand36Operations offset) = b1expand36Shapes := by
  multiblock_unfold b1expand36
  cbv

theorem b1expand37Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand37Operations offset) = b1expand37Shapes := by
  multiblock_unfold b1expand37
  cbv

theorem b1expand38Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand38Operations offset) = b1expand38Shapes := by
  multiblock_unfold b1expand38
  cbv

theorem b1expand39Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand39Operations offset) = b1expand39Shapes := by
  multiblock_unfold b1expand39
  cbv

theorem b1expand40Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b1expand40Operations offset) = b1expand40Shapes := by
  multiblock_unfold b1expand40
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
