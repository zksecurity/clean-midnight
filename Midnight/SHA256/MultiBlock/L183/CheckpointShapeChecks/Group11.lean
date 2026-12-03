import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b2prepare11Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare11Operations offset) = b2prepare11Shapes := by
  multiblock_unfold b2prepare11
  cbv

theorem b2prepare12Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare12Operations offset) = b2prepare12Shapes := by
  multiblock_unfold b2prepare12
  cbv

theorem b2prepare13Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare13Operations offset) = b2prepare13Shapes := by
  multiblock_unfold b2prepare13
  cbv

theorem b2prepare14Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare14Operations offset) = b2prepare14Shapes := by
  multiblock_unfold b2prepare14
  cbv

theorem b2prepare15Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2prepare15Operations offset) = b2prepare15Shapes := by
  multiblock_unfold b2prepare15
  cbv

theorem b2expand16Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand16Operations offset) = b2expand16Shapes := by
  multiblock_unfold b2expand16
  cbv

theorem b2expand17Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand17Operations offset) = b2expand17Shapes := by
  multiblock_unfold b2expand17
  cbv

theorem b2expand18Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand18Operations offset) = b2expand18Shapes := by
  multiblock_unfold b2expand18
  cbv

theorem b2expand19Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand19Operations offset) = b2expand19Shapes := by
  multiblock_unfold b2expand19
  cbv

theorem b2expand20Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand20Operations offset) = b2expand20Shapes := by
  multiblock_unfold b2expand20
  cbv

theorem b2expand21Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand21Operations offset) = b2expand21Shapes := by
  multiblock_unfold b2expand21
  cbv

theorem b2expand22Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand22Operations offset) = b2expand22Shapes := by
  multiblock_unfold b2expand22
  cbv

theorem b2expand23Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand23Operations offset) = b2expand23Shapes := by
  multiblock_unfold b2expand23
  cbv

theorem b2expand24Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand24Operations offset) = b2expand24Shapes := by
  multiblock_unfold b2expand24
  cbv

theorem b2expand25Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand25Operations offset) = b2expand25Shapes := by
  multiblock_unfold b2expand25
  cbv

theorem b2expand26Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand26Operations offset) = b2expand26Shapes := by
  multiblock_unfold b2expand26
  cbv

theorem b2expand27Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand27Operations offset) = b2expand27Shapes := by
  multiblock_unfold b2expand27
  cbv

theorem b2expand28Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand28Operations offset) = b2expand28Shapes := by
  multiblock_unfold b2expand28
  cbv

theorem b2expand29Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand29Operations offset) = b2expand29Shapes := by
  multiblock_unfold b2expand29
  cbv

theorem b2expand30Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand30Operations offset) = b2expand30Shapes := by
  multiblock_unfold b2expand30
  cbv

theorem b2expand31Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand31Operations offset) = b2expand31Shapes := by
  multiblock_unfold b2expand31
  cbv

theorem b2expand32Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand32Operations offset) = b2expand32Shapes := by
  multiblock_unfold b2expand32
  cbv

theorem b2expand33Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand33Operations offset) = b2expand33Shapes := by
  multiblock_unfold b2expand33
  cbv

theorem b2expand34Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand34Operations offset) = b2expand34Shapes := by
  multiblock_unfold b2expand34
  cbv

theorem b2expand35Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand35Operations offset) = b2expand35Shapes := by
  multiblock_unfold b2expand35
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
