import Midnight.SHA256.MultiBlock.CheckpointProgram
import Midnight.SHA256.MultiBlock.Preimage
import Midnight.Math.FloorPlanner.SimpleShapes
import Clean.Halo2.Keygen.FloorPlanner.V1Correctness

/-! The length-independent half of each length's generated `Placement`: a checked run of the
program is the synthesis, and region counts and planner indices split along appended shapes. -/
namespace Midnight.SHA256.MultiBlock.PlacementCore
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner

theorem run_of_checked {α : Type} (action : WitnessCircuit.Build α)
    (before : WitnessCheckpoint.Cursor) (output : α) (after : WitnessCheckpoint.Cursor)
    (ops : Operations F) (checked : WitnessCheckpoint.Checked id action before output after ops) :
    action before.1 before.2 = ((output, after.1), (ops, after.2)) := by
  have exactRun := checked []
  change (action before.1 before.2).1.1 = output ∧
    ((action before.1 before.2).1.2, (action before.1 before.2).2.2) = after ∧
    (action before.1 before.2).2.1 = ops at exactRun
  have cache : (action before.1 before.2).1.2 = after.1 :=
    congrArg (fun position : WitnessCheckpoint.Cursor => position.1) exactRun.2.1
  have next : (action before.1 before.2).2.2 = after.2 :=
    congrArg (fun position : WitnessCheckpoint.Cursor => position.2) exactRun.2.1
  exact Prod.ext (Prod.ext exactRun.1 cache) (Prod.ext exactRun.2.2 next)

section
variable {n : Nat} {output : Nat → Array WitnessCircuit.Cell} {after : Nat → WitnessCheckpoint.Cursor}
  {ops : Nat → Operations F}
  (checked : ∀ offset, WitnessCheckpoint.Checked id
    (CheckpointProgram.program (Preimage.privatePrograms n)) ([], offset) (output offset)
    (after offset) (ops offset))
include checked

theorem body_run (offset : Nat) :
    MultiBlock.WitnessCircuit.body (Preimage.privatePrograms n) [] offset =
      ((output offset, (after offset).1), (ops offset, (after offset).2)) := by
  rw [CheckpointProgram.source_body]
  exact run_of_checked _ ([], offset) _ _ _ (checked offset)

theorem synthesize_operations (offset : Nat) :
    (MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations offset =
      ops offset := by
  rw [Preimage.synthesize_operations]
  change (MultiBlock.WitnessCircuit.body (Preimage.privatePrograms n) [] offset).2.1 = _
  rw [body_run checked]

end

theorem regionCount_observe (ops : Operations F) :
    ops.regionCount = (SimpleShapes.observe ops).length := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp only [Operations.regionCount, SimpleShapes.observe, List.length_cons, ih] <;>
      omega

theorem index_append (n : Nat) (x y : List RegionShapeSummary) :
    indexRegionSummaries n (x ++ y) =
      indexRegionSummaries n x ++ indexRegionSummaries (n + x.length) y := by
  induction x generalizing n with
  | nil => simp [indexRegionSummaries]
  | cons a rest ih =>
    simp only [List.cons_append, indexRegionSummaries, ih, List.length_cons, List.cons.injEq,
      true_and]
    rw [show n + 1 + rest.length = n + (rest.length + 1) by omega]

end Midnight.SHA256.MultiBlock.PlacementCore
