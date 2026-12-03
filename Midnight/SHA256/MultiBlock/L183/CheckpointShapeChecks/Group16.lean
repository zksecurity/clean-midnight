import Midnight.SHA256.MultiBlock.L183.CheckpointShapes

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

theorem serialize7Shapes_eq (offset : Nat) :
    SimpleShapes.observe (serialize7Operations offset) = serialize7Shapes := by
  multiblock_unfold serialize7
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
