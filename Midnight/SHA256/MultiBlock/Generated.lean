import Midnight.SHA256.MultiBlock.Preimage
import Midnight.SHA256.MultiBlock.RegionFacts
import Midnight.SHA256.Admission.PhysicalPlacement
import Midnight.Math.FloorPlanner.SimpleShapes
import Clean.Halo2.Keygen.FloorPlanner.V1Correctness

/-! What the challenge proofs need from one length's generated checkpoint modules: the synthesis's
region shapes, count and planned rows, its region facts, and where its 32 digest cells sit. Each
length's `Facts.facts` provides it, so the elaborated structure, rows and admission certificate
are proved once for every length. -/
namespace Midnight.SHA256.MultiBlock
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner

attribute [local irreducible] MultiBlock.WitnessCircuit.synthesize in
structure Generated (n : Nat) where
  shapes : List RegionShapeSummary
  regionCount : Nat
  rows : Nat
  observe : ∀ offset, SimpleShapes.observe
    ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations offset) = shapes
  regions : ∀ offset,
    ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations offset).regionCount =
      regionCount
  regionOK : ∀ offset,
    ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations offset).Forall
      RegionFacts.RegionOK
  plannedRows : V1.slottedSummaryEndFrom shapes (SimpleShapes.starts shapes) = rows
  /-- The rows fit the 8,183 usable rows of k = 13. -/
  fits : rows ≤ 8183
  columnsBounded : shapes.all (fun shape => shape.columns.all fun column =>
    decide (Admission.PhysicalPlacement.ColumnBound column)) = true
  outputSize : ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).output 0).size = 32
  outputColumns : ∀ c ∈ ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).output 0).toList,
    c.cell.column = (⟨1⟩ : Column .advice).toAny

end Midnight.SHA256.MultiBlock
