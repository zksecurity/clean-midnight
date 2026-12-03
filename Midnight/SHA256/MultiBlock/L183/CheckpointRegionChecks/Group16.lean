import Midnight.SHA256.MultiBlock.L183.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace Midnight.SHA256.MultiBlock.L183.Checkpoints
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

theorem serialize7Regions (offset : Nat) :
    (serialize7Operations offset).Forall RegionFacts.RegionOK := by
  multiblock_unfold serialize7
  cbv

end Midnight.SHA256.MultiBlock.L183.Checkpoints
