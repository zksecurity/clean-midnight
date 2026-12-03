import Midnight.SHA256.MultiBlock.RegionFacts

/-! The region-local structural facts of any operations whose regions pass `RegionOK`, which the
body does at every offset and every generated length (`CheckpointRegions.bodyRegions`): registration, lookup activations, distinct advice writes,
agreeing fixed writes, and fixed writes only in columns below the tables'. -/
namespace Midnight.SHA256.MultiBlock.Structural
open Halo2 RegionFacts

private theorem agree_of_nodup {body : RegionOperations F}
    (nodup : (body.flatMap fixedWrite).Nodup) : body.FixedAssignmentsAgree := by
  intro column row left right hleft hright
  by_contra different
  have pairwise := (List.nodup_flatMap.mp nodup).2
  have : Std.Symm (Function.onFun List.Disjoint fixedWrite) := ⟨fun _ _ h => h.symm⟩
  have disjoint := pairwise.forall hleft hright
    (fun same => different (RegionOperation.assignFixed.inj same).2.2)
  exact disjoint (a := (column, row)) (by simp [fixedWrite]) (by simp [fixedWrite])


section
variable {ops : Operations F} (h : ops.Forall RegionOK)
include h

private theorem region_of {op : Operation F} (member : op ∈ ops) :
    ∃ name body, op = .region name body ∧ RegionOK (.region name body) := by
  have ok := List.forall_iff_forall_mem.mp h op member
  cases op with
  | region name body => exact ⟨name, body, rfl, ok⟩
  | constrainInstance => exact ok.elim
  | loadTable => exact ok.elim

theorem registered :
    ops.KeygenRegistered cleanGates cleanLookups fixedColumns permutationColumns := by
  refine List.forall_iff_forall_mem.mpr fun op member => ?_
  obtain ⟨_, _, rfl, ok⟩ := region_of h member
  exact ok.1

theorem lookup : ops.LookupActivationsWellFormed := by
  refine List.forall_iff_forall_mem.mpr fun op member => ?_
  obtain ⟨_, _, rfl, ok⟩ := region_of h member
  exact ok.2.1

theorem adviceWritesDistinct : ops.AdviceWritesDistinct := by
  refine List.forall_iff_forall_mem.mpr fun op member => ?_
  obtain ⟨_, _, rfl, ok⟩ := region_of h member
  exact ok.2.2.1

theorem fixedAgree : ops.Forall Operation.FixedAssignmentsAgree := by
  refine List.forall_iff_forall_mem.mpr fun op member => ?_
  obtain ⟨_, _, rfl, ok⟩ := region_of h member
  exact agree_of_nodup ok.2.2.2.1

theorem fixedColumns_low : ∀ column ∈ ops.regionFixedColumns, column.index < 11 := by
  intro column member
  simp only [Operations.regionFixedColumns, List.mem_flatMap] at member
  obtain ⟨op, opMember, columnMember⟩ := member
  obtain ⟨_, body, rfl, ok⟩ := region_of h opMember
  have low := List.all_eq_true.mp ok.2.2.2.2
  simp only [RegionOperations.fixedColumns, List.mem_filterMap] at columnMember
  obtain ⟨write, writeMember, hwrite⟩ := columnMember
  cases write with
  | assignFixed c row v =>
    simp only [Option.some.injEq] at hwrite
    subst hwrite
    simpa using low (c, row) (List.mem_flatMap.mpr ⟨_, writeMember, by simp [fixedWrite]⟩)
  | _ => cases hwrite

theorem noLoads : ops.loadedTableColumns = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun op member => ?_
  obtain ⟨_, _, rfl, _⟩ := region_of h member
  rfl

end

end Midnight.SHA256.MultiBlock.Structural
