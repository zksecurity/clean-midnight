import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem b2expand61Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand61Operations offset) = b2expand61Shapes := by
  multiblock_unfold b2expand61
  cbv

theorem b2expand62Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand62Operations offset) = b2expand62Shapes := by
  multiblock_unfold b2expand62
  cbv

theorem b2expand63Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2expand63Operations offset) = b2expand63Shapes := by
  multiblock_unfold b2expand63
  cbv

theorem b2round0Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round0Operations offset) = b2round0Shapes := by
  multiblock_unfold b2round0
  cbv

theorem b2round1Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round1Operations offset) = b2round1Shapes := by
  multiblock_unfold b2round1
  cbv

theorem b2round2Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round2Operations offset) = b2round2Shapes := by
  multiblock_unfold b2round2
  cbv

theorem b2round3Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round3Operations offset) = b2round3Shapes := by
  multiblock_unfold b2round3
  cbv

theorem b2round4Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round4Operations offset) = b2round4Shapes := by
  multiblock_unfold b2round4
  cbv

theorem b2round5Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round5Operations offset) = b2round5Shapes := by
  multiblock_unfold b2round5
  cbv

theorem b2round6Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round6Operations offset) = b2round6Shapes := by
  multiblock_unfold b2round6
  cbv

theorem b2round7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round7Operations offset) = b2round7Shapes := by
  multiblock_unfold b2round7
  cbv

theorem b2round8Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round8Operations offset) = b2round8Shapes := by
  multiblock_unfold b2round8
  cbv

theorem b2round9Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round9Operations offset) = b2round9Shapes := by
  multiblock_unfold b2round9
  cbv

theorem b2round10Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round10Operations offset) = b2round10Shapes := by
  multiblock_unfold b2round10
  cbv

theorem b2round11Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round11Operations offset) = b2round11Shapes := by
  multiblock_unfold b2round11
  cbv

theorem b2round12Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round12Operations offset) = b2round12Shapes := by
  multiblock_unfold b2round12
  cbv

theorem b2round13Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round13Operations offset) = b2round13Shapes := by
  multiblock_unfold b2round13
  cbv

theorem b2round14Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round14Operations offset) = b2round14Shapes := by
  multiblock_unfold b2round14
  cbv

theorem b2round15Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round15Operations offset) = b2round15Shapes := by
  multiblock_unfold b2round15
  cbv

theorem b2round16Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round16Operations offset) = b2round16Shapes := by
  multiblock_unfold b2round16
  cbv

theorem b2round17Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round17Operations offset) = b2round17Shapes := by
  multiblock_unfold b2round17
  cbv

theorem b2round18Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round18Operations offset) = b2round18Shapes := by
  multiblock_unfold b2round18
  cbv

theorem b2round19Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round19Operations offset) = b2round19Shapes := by
  multiblock_unfold b2round19
  cbv

theorem b2round20Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round20Operations offset) = b2round20Shapes := by
  multiblock_unfold b2round20
  cbv

theorem b2round21Shapes_eq (offset : Nat) :
    SimpleShapes.observe (b2round21Operations offset) = b2round21Shapes := by
  multiblock_unfold b2round21
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
