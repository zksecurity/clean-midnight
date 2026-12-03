import Midnight.SHA256.MultiBlock.Preimage
import Midnight.Math.FloorPlanner.SimpleShapes
import Midnight.Math.FloorPlanner.SimplePlacement
import Clean.Halo2.Keygen.FloorPlanner.V1Correctness

/-! Generator for the checkpoint modules of one message length (`MB_LENGTH`, default 134). It runs
the body stage by stage at offset 0 and prints each stage's action, its output and cursor with every
region index written `offset + r`, the stage shapes, and the Simple planner's state after each
chunk of blocks. Nothing printed is trusted: every stage, shape and fold is re-checked by `cbv` or
`decide`. The 134-byte modules sit in `Midnight/SHA256/MultiBlock`, any other length `n` in
`Midnight/SHA256/MultiBlock/L<n>`. Run from the clean-midnight root:
`MB_LENGTH=183 lake env lean scripts/multiblock/GenerateCheckpoints.lean`. -/
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.WitnessCircuit

namespace Generate

/-- Where one length's modules live. -/
structure Target where
  length : Nat
  deriving Inhabited

def Target.dir (t : Target) : String :=
  if t.length = 134 then "Midnight/SHA256/MultiBlock" else s!"Midnight/SHA256/MultiBlock/L{t.length}"
def Target.pre (t : Target) : String :=
  if t.length = 134 then "Midnight.SHA256.MultiBlock" else s!"Midnight.SHA256.MultiBlock.L{t.length}"
def Target.ns (t : Target) : String := t.pre ++ ".Checkpoints"
def Target.programs (t : Target) : String := s!"(MultiBlock.Preimage.privatePrograms {t.length})"

def kind : ColumnKind → String
  | .advice => "advice" | .fixed => "fixed" | .instance => "instance"

def cell (c : WitnessCircuit.Cell) : String :=
  s!"⟨Cell.of (offset + {c.cell.regionIndex}) {c.cell.rowOffset} (⟨{c.cell.column.index}⟩ : Column .{kind c.cell.column.kind})⟩"

def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def cells (xs : Array WitnessCircuit.Cell) : String := "{ toList := " ++ list (xs.toList.map cell) ++ " }"
def pair (p : PlainSpread) : String := s!"\{ plain := {cell p.plain}, spread := {cell p.spread} }"
def word (w : Word) : String := s!"\{ combined := {pair w.combined}, limbs := {cells w.limbs} }"
def compression (s : Compression) : String :=
  s!"\{ a := {word s.a}, b := {pair s.b}, c := {pair s.c}, d := {cell s.d}, e := {word s.e}, " ++
    s!"f := {pair s.f}, g := {pair s.g}, h := {cell s.h} }"

structure Stage where
  name : String
  type : String
  action : String
  output : String
  before : String
  fresh : Cache
  next : Nat
  shapes : List Halo2.FloorPlanner.RegionShapeSummary := []
  deriving Inhabited

/-- Runs `action` from `(cache, next)`; returns the output, the new cache entries and the cursor. -/
def run {α : Type} (action : Build α) (cache : Cache) (next : Nat) : α × Cache × Nat :=
  let ((out, after), _, index) := action cache next
  (out, after.take (after.length - cache.length), index)

def shapesOf {α : Type} (action : Build α) (cache : Cache) (next : Nat) :
    List Halo2.FloorPlanner.RegionShapeSummary :=
  Midnight.Math.FloorPlanner.SimpleShapes.observe (action cache next).2.1

def cacheText (fresh : Cache) (before : String) : String :=
  list (fresh.map fun (key, c) => s!"({key}, {cell c})") ++ s!" ++ ({before} offset).1"

def stageText (s : Stage) : String :=
  s!"def {s.name}Action ({if s.action.contains 'o' && (s.action.splitOn "offset").length > 1 then "offset" else "_offset"} : Nat) : Build ({s.type}) :=\n  {s.action}\n" ++
  s!"def {s.name}Output (offset : Nat) : {s.type} :=\n  {s.output}\n" ++
  s!"def {s.name}After (offset : Nat) : Cursor :=\n  ({cacheText s.fresh s.before}, offset + {s.next})\n" ++
  s!"def {s.name}Operations (offset : Nat) : Operations F :=\n" ++
  s!"  Semantics.WitnessCheckpointModel.operations ({s.name}Action offset) ({s.before} offset)\n"

/-- Runs one stage from `(cache, next)` and records it. -/
def stage {α : Type} (name type actionText before : String) (action : Build α) (print : α → String)
    (cache : Cache) (next : Nat) : Stage × α × Cache × Nat :=
  let (out, fresh, n) := run action cache next
  (⟨name, type, actionText, print out, before, fresh, n, shapesOf action cache next⟩, out, fresh ++ cache, n)

/-- Every stage of the body at length `t.length`, in source order. -/
def stages (t : Target) : List Stage := Id.run do
  let mut out : Array Stage := #[]
  let (st, bytes, cache, next) := stage "input" "Array WitnessCircuit.Cell"
    s!"MultiBlock.WitnessCircuit.assignBytes {t.programs}" "beginCursor"
    (MultiBlock.WitnessCircuit.assignBytes (MultiBlock.Preimage.privatePrograms t.length)) cells [] 0
  out := out.push st
  let (st, initial, cache, next) := stage "initial" "Compression" "initialState" "inputAfter"
    initialState compression cache next
  out := out.push st
  let (st, padded, cache, next) := stage "padding" "Array WitnessCircuit.Cell"
    "MultiBlock.WitnessCircuit.pad (inputOutput offset)" "initialAfter"
    (MultiBlock.WitnessCircuit.pad bytes) cells cache next
  out := out.push st
  let mut cache := cache
  let mut next := next
  let mut prev := "padding"
  let mut chain := initial
  let mut chainName := "initialOutput offset"
  for b in [:padded.size / 64] do
    let p := s!"b{b}"
    let (st, block, c, n) := stage (p ++ "packing") "Array WitnessCircuit.Cell"
      s!"blockFromBytes ((paddingOutput offset).extract {64 * b} {64 * b + 64})" (prev ++ "After")
      (blockFromBytes (padded.extract (64 * b) (64 * b + 64))) cells cache next
    out := out.push st; cache := c; next := n; prev := p ++ "packing"
    let mut words : Array Word := #[]
    for i in [:16] do
      let prevWords := if i == 0 then "(#[])" else s!"({p}prepare{i-1}Output offset)"
      let (st, w, c, n) := stage s!"{p}prepare{i}" "Array Word"
        s!"do\n    let w ← prepareMessage #[({p}packingOutput offset)[{i}]!]\n    return {prevWords}.push w"
        (prev ++ "After") (prepareMessage #[block[i]!]) (fun w => s!"{prevWords}.push ({word w})") cache next
      out := out.push st; words := words.push w; cache := c; next := n; prev := s!"{p}prepare{i}"
    for i in [16:64] do
      let action : Build Word := do
        let s0 ← sigma0 words[i-15]!
        let s1 ← sigma1 words[i-2]!
        prepareMessage #[words[i-16]!.combined.plain, words[i-7]!.combined.plain, s0, s1]
      let prevName := if i == 16 then s!"{p}prepare15" else s!"{p}expand{i-1}"
      let ws := s!"({prevName}Output offset)"
      let (st, w, c, n) := stage s!"{p}expand{i}" "Array Word"
        (s!"do\n    let s0 ← sigma0 {ws}[{i-15}]!\n    let s1 ← sigma1 {ws}[{i-2}]!\n" ++
          s!"    let w ← prepareMessage #[{ws}[{i-16}]!.combined.plain, {ws}[{i-7}]!.combined.plain, s0, s1]\n" ++
          s!"    return {ws}.push w")
        (prev ++ "After") action (fun w => s!"{ws}.push ({word w})") cache next
      out := out.push st; words := words.push w; cache := c; next := n; prev := s!"{p}expand{i}"
    let schedule := words.map (·.combined.plain)
    let mut state := chain
    for i in [:64] do
      let stateName := if i == 0 then chainName else s!"{p}round{i-1}Output offset"
      let (st, s, c, n) := stage s!"{p}round{i}" "Compression"
        (s!"compressionRound ({stateName}) Synthesis.roundConstants[{i}]! " ++
          s!"(({p}expand63Output offset).map (·.combined.plain))[{i}]!")
        (prev ++ "After") (compressionRound state Synthesis.roundConstants[i]! schedule[i]!) compression
        cache next
      out := out.push st; state := s; cache := c; next := n; prev := s!"{p}round{i}"
    let (st, sum, c, n) := stage (p ++ "feedforward") "Compression"
      s!"MultiBlock.WitnessCircuit.addStatesFull ({chainName}) ({p}round63Output offset)" (prev ++ "After")
      (MultiBlock.WitnessCircuit.addStatesFull chain state) compression cache next
    out := out.push st; cache := c; next := n; prev := p ++ "feedforward"
    chain := sum; chainName := s!"{p}feedforwardOutput offset"
  let mut digest : Array WitnessCircuit.Cell := #[]
  for i in [:8] do
    let prevBytes := if i == 0 then "(#[])" else s!"(serialize{i-1}Output offset)"
    let soFar := digest
    let (st, bs, c, n) := stage s!"serialize{i}" "Array WitnessCircuit.Cell"
      s!"do\n    let bytes ← wordToBytes (plainState ({chainName}))[{i}]!\n    return {prevBytes} ++ bytes"
      (prev ++ "After") (wordToBytes (plainState chain)[i]!) (fun bs => cells (soFar ++ bs)) cache next
    out := out.push st; digest := digest ++ bs; cache := c; next := n; prev := s!"serialize{i}"
  return out.toList

def header (t : Target) : String :=
s!"import Midnight.SHA256.MultiBlock.Preimage
import Midnight.SHA256.Semantics.WitnessCheckpointModel

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the {t.length}-byte body cut into its
stages at any region offset. Only `Action` and `Operations` are definitions of the source; every
`Output` and `After` is re-checked against its action in `CheckpointChecks`. -/
namespace {t.ns}
open Halo2 _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint

def beginCursor (offset : Nat) : Cursor := ([], offset)

"

def checksHeader (t : Target) (group : Nat) (previous : Option Nat) : String :=
  let imports := match previous with
    | some g => s!"import {t.pre}.CheckpointChecks.Group{g}\n"
    | none => ""
  imports ++ s!"import {t.pre}.CheckpointData
import Midnight.SHA256.MultiBlock.CheckpointReduction

namespace {t.ns}
open Halo2 _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint Semantics.WitnessCheckpointModel

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
attribute [local cbv_opaque] WitnessCircuit.blockFromBytes WitnessCircuit.constant
  BLS12_381.instFieldScalarField ZMod.instField ZMod.commRing
  Midnight.SHA256.activation Midnight.SHA256.byteRangeRows Midnight.SHA256.spreadRows
  List.map List.append Nat.add WitnessErasure.regionOperation Chips.Relocation.regionOperation
attribute [local cbv_eval] Semantics.LinearNormalization.blockFromBytes_eq
  Semantics.LinearNormalization.constant_eq List.map_cons List.map_nil WitnessErasure.activation
  Semantics.SourceRelocation.Rules.nat_add_assoc Semantics.SourceRelocation.Rules.nat_add_zero
  Semantics.SourceRelocation.Rules.map_append Semantics.SourceRelocation.Rules.nil_append
  Semantics.SourceRelocation.Rules.cons_append Semantics.SourceRelocation.Rules.append_nil
  Semantics.SourceRelocation.Rules.erase_apply Semantics.SourceRelocation.Rules.relocate_apply
  Semantics.SourceRelocation.Rules.activation_relocate Semantics.SourceRelocation.Rules.assigned_eq
  Semantics.SourceRelocation.Rules.nat_add_left_eq Semantics.SourceRelocation.Rules.nat_add_self_eq
  Semantics.SourceRelocation.Rules.nat_self_add_eq

" ++ s!"-- group {group}\n"

def check (s : Stage) : String :=
  s!"theorem {s.name}Returns (offset : Nat) :\n" ++
  s!"    Returns ({s.name}Action offset) ({s.before} offset) ({s.name}Output offset) ({s.name}After offset) := by\n" ++
  s!"  multiblock_unfold {s.name}\n  cbv\n  all_goals exact ⟨rfl, rfl⟩\n" ++
  s!"theorem {s.name}Checked (offset : Nat) :\n" ++
  s!"    Checked id ({s.name}Action offset) ({s.before} offset) ({s.name}Output offset) ({s.name}After offset)\n" ++
  s!"      ({s.name}Operations offset) := checked _ _ _ _ ({s.name}Returns offset)\n\n"


def columnText : Halo2.FloorPlanner.RegionColumn → String
  | .column k i => s!".column .{kind k} {i}"
  | .selector i => s!".selector {i}"

def shapeText (r : Halo2.FloorPlanner.RegionShapeSummary) : String :=
  s!"⟨{list (r.columns.map columnText)}, {r.rowCount}⟩"

/-- A right-nested append of the named operation chunks, ending in `[]` as `Chain` builds it. -/
def chain (names : List String) : String :=
  names.foldr (fun n acc => s!"({n}Operations offset ++ {acc})") "[]"

def refines (names : List String) : String :=
  String.join (names.map fun n => s!"  refine .cons ({n}Checked offset) ?_\n") ++ "  exact .nil _ _\n"

def blockNames (count : Nat) : List String := (List.range count).map fun b => s!"b{b}block"

def composition (t : Target) (count : Nat) (stages : List Stage) : String := Id.run do
  let names := stages.map (·.name)
  let blocks := (List.range count)
  let mut text := s!"import {t.pre}.CheckpointChecks
import Midnight.SHA256.MultiBlock.CheckpointProgram

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the checked stages composed into
the {t.length}-byte body. -/
namespace {t.ns}
open Halo2 _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Semantics.WitnessCheckpointModel Semantics.WitnessCheckpointProgram MultiBlock.CheckpointProgram

set_option maxRecDepth 10000

" ++ String.join (["Output", "After", "Operations"].map fun k =>
    "attribute [local irreducible] " ++ " ".intercalate (names.map (· ++ k)) ++ "\n") ++ "\n"
  let mut chainName := "initialOutput offset"
  let mut prevAfter := "paddingAfter"
  for b in blocks do
    let p := s!"b{b}"
    let prepares := (List.range 16).map fun i => s!"{p}prepare{i}"
    let expands := (List.range' 16 48).map fun i => s!"{p}expand{i}"
    let rounds := (List.range 64).map fun i => s!"{p}round{i}"
    text := text ++
      s!"def {p}preparedOperations (offset : Nat) : Operations F :=\n  {chain prepares}\n\n" ++
      s!"theorem {p}preparedChecked (offset : Nat) :\n" ++
      s!"    Checked id ((List.range 16).foldlM (fun value item => prepareStep ({p}packingOutput offset) item value) #[])\n" ++
      s!"      ({p}packingAfter offset) ({p}prepare15Output offset) ({p}prepare15After offset) ({p}preparedOperations offset) := by\n" ++
      s!"  apply checked_foldlM\n  unfold {p}preparedOperations\n" ++ refines prepares ++ "\n" ++
      s!"def {p}expandedOperations (offset : Nat) : Operations F :=\n  {chain expands}\n\n" ++
      s!"theorem {p}expandedChecked (offset : Nat) :\n" ++
      s!"    Checked id ((List.range' 16 48).foldlM (fun value item => expandStep item value) ({p}prepare15Output offset))\n" ++
      s!"      ({p}prepare15After offset) ({p}expand63Output offset) ({p}expand63After offset) ({p}expandedOperations offset) := by\n" ++
      s!"  apply checked_foldlM\n  unfold {p}expandedOperations\n" ++ refines expands ++ "\n" ++
      s!"def {p}scheduledOperations (offset : Nat) : Operations F :=\n  {p}preparedOperations offset ++ ({p}expandedOperations offset ++ [])\n\n" ++
      s!"theorem {p}scheduledChecked (offset : Nat) :\n" ++
      s!"    Checked id (schedule ({p}packingOutput offset)) ({p}packingAfter offset)\n" ++
      s!"      (({p}expand63Output offset).map (·.combined.plain)) ({p}expand63After offset) ({p}scheduledOperations offset) := by\n" ++
      s!"  unfold schedule {p}scheduledOperations\n" ++
      s!"  refine checked_bind _ _ _ _ _ _ _ _ _ _ ({p}preparedChecked offset) ?_\n" ++
      s!"  refine checked_bind _ _ _ _ _ _ _ _ _ _ ({p}expandedChecked offset) ?_\n" ++
      s!"  exact checked_pure _ _ _\n\n" ++
      s!"def {p}roundsOperations (offset : Nat) : Operations F :=\n  {chain rounds}\n\n" ++
      s!"theorem {p}roundsChecked (offset : Nat) :\n" ++
      s!"    Checked id ((List.range 64).foldlM (fun value item => roundStep (({p}expand63Output offset).map (·.combined.plain)) item value) ({chainName}))\n" ++
      s!"      ({p}expand63After offset) ({p}round63Output offset) ({p}round63After offset) ({p}roundsOperations offset) := by\n" ++
      s!"  apply checked_foldlM\n  unfold {p}roundsOperations\n" ++ refines rounds ++ "\n" ++
      s!"def {p}blockOperations (offset : Nat) : Operations F :=\n" ++
      s!"  {p}packingOperations offset ++ ({p}scheduledOperations offset ++ ({p}roundsOperations offset ++ {p}feedforwardOperations offset))\n\n" ++
      s!"theorem {p}blockChecked (offset : Nat) :\n" ++
      s!"    Checked id (blockStep (paddingOutput offset) {b} ({chainName})) ({prevAfter} offset)\n" ++
      s!"      ({p}feedforwardOutput offset) ({p}feedforwardAfter offset) ({p}blockOperations offset) := by\n" ++
      s!"  unfold blockStep {p}blockOperations\n  simp only [compress_eq]\n" ++
      s!"  refine checked_bind _ _ _ _ _ _ _ _ _ _ ({p}packingChecked offset) ?_\n" ++
      s!"  refine checked_bind _ _ _ _ _ _ _ _ _ _ ({p}scheduledChecked offset) ?_\n" ++
      s!"  refine checked_bind _ _ _ _ _ _ _ _ _ _ ({p}roundsChecked offset) ?_\n" ++
      s!"  exact {p}feedforwardChecked offset\n\n"
    chainName := s!"{p}feedforwardOutput offset"
    prevAfter := s!"{p}feedforwardAfter"
  let serializes := (List.range 8).map fun i => s!"serialize{i}"
  text := text ++
    s!"def blocksOperations (offset : Nat) : Operations F :=\n  {chain (blockNames count)}\n\n" ++
    s!"theorem blocksChecked (offset : Nat) :
    Checked id ((List.range {count}).foldlM (fun value item => blockStep (paddingOutput offset) item value)
      (initialOutput offset)) (paddingAfter offset) (b{count - 1}feedforwardOutput offset) (b{count - 1}feedforwardAfter offset)
      (blocksOperations offset) := by
  apply checked_foldlM
  unfold blocksOperations
" ++ refines (blockNames count) ++ "\n" ++
    s!"def serializedOperations (offset : Nat) : Operations F :=\n  {chain serializes}\n\n" ++
    s!"theorem serializedChecked (offset : Nat) :
    Checked id ((plainState (b{count - 1}feedforwardOutput offset)).toList.foldlM
      (fun output word => serializeStep word output) #[]) (b{count - 1}feedforwardAfter offset)
      (serialize7Output offset) (serialize7After offset) (serializedOperations offset) := by
  apply checked_foldlM
  unfold serializedOperations
" ++ refines serializes ++ "\n" ++
    s!"def bodyOperations (offset : Nat) : Operations F :=
  inputOperations offset ++ (initialOperations offset ++ (paddingOperations offset ++
    (blocksOperations offset ++ serializedOperations offset)))

theorem bodyChecked (offset : Nat) :
    Checked id (MultiBlock.CheckpointProgram.program {t.programs}) (beginCursor offset) (serialize7Output offset)
      (serialize7After offset) (bodyOperations offset) := by
  unfold MultiBlock.CheckpointProgram.program bodyOperations
  refine checked_bind _ _ _ _ _ _ _ _ _ _ (inputChecked offset) ?_
  refine checked_bind _ _ _ _ _ _ _ _ _ _ (initialChecked offset) ?_
  refine checked_bind _ _ _ _ _ _ _ _ _ _ (paddingChecked offset) ?_
  rw [show (paddingOutput offset).size / 64 = {count} by unfold paddingOutput; simp]
  refine checked_bind _ _ _ _ _ _ _ _ _ _ (blocksChecked offset) ?_
  exact serializedChecked offset

end {t.ns}
"
  let _ := names
  return text

def shapesFile (t : Target) (stages : List Stage) : String :=
  s!"import {t.pre}.CheckpointData
import Midnight.SHA256.MultiBlock.CheckpointShapeReduction

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: each stage's region shapes, checked by
`cbv` against its operations. -/
namespace {t.ns}
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

" ++ String.join (stages.map fun st =>
    s!"def {st.name}Shapes : List RegionShapeSummary :=\n  {list (st.shapes.map shapeText)}\n\n") ++
  s!"end {t.ns}\n"

def shapeChecks (t : Target) (group : List Stage) : String :=
  s!"import {t.pre}.CheckpointShapes

namespace {t.ns}
open Halo2 Halo2.FloorPlanner _root_.Midnight.SHA256.WitnessCircuit _root_.Midnight.SHA256.WitnessCheckpoint
open Midnight.Math.FloorPlanner

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
multiblock_shape_attributes

" ++ String.join (group.map fun st =>
    s!"theorem {st.name}Shapes_eq (offset : Nat) :\n" ++
    s!"    SimpleShapes.observe ({st.name}Operations offset) = {st.name}Shapes := by\n" ++
    s!"  multiblock_unfold {st.name}\n  cbv\n\n") ++
  s!"end {t.ns}\n"

def checkpointPlacement (t : Target) (count : Nat) (stages : List Stage) : String := Id.run do
  let _ := stages
  let shapeChain (names : List String) : String :=
    names.foldr (fun n acc => s!"({n}Shapes ++ {acc})") "[]"
  let shapeLemma (name body : String) (parts : List String) : String :=
    s!"def {name}Shapes : List RegionShapeSummary :=\n  {body}\n\n" ++
    s!"theorem {name}Shapes_eq (offset : Nat) :\n    SimpleShapes.observe ({name}Operations offset) = {name}Shapes := by\n" ++
    s!"  unfold {name}Operations {name}Shapes\n" ++
    s!"  simp only [SimpleShapes.observe_append, observe_nil, " ++
      ", ".intercalate (parts.map (· ++ "Shapes_eq")) ++ "]\n\n"
  let mut text := s!"import {t.pre}.CheckpointComposition
import {t.pre}.CheckpointShapeChecks

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the body's region shapes, composed
from the checked stage shapes along the composition's operation chunks. -/
namespace {t.ns}
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner

private theorem observe_nil : SimpleShapes.observe ([] : Operations F) = [] := rfl

"
  for b in List.range count do
    let p := s!"b{b}"
    let prepares := (List.range 16).map fun i => s!"{p}prepare{i}"
    let expands := (List.range' 16 48).map fun i => s!"{p}expand{i}"
    let rounds := (List.range 64).map fun i => s!"{p}round{i}"
    text := text ++ shapeLemma s!"{p}prepared" (shapeChain prepares) prepares ++
      shapeLemma s!"{p}expanded" (shapeChain expands) expands ++
      shapeLemma s!"{p}scheduled" s!"{p}preparedShapes ++ ({p}expandedShapes ++ [])" [s!"{p}prepared", s!"{p}expanded"] ++
      shapeLemma s!"{p}rounds" (shapeChain rounds) rounds ++
      shapeLemma s!"{p}block" s!"{p}packingShapes ++ ({p}scheduledShapes ++ ({p}roundsShapes ++ {p}feedforwardShapes))"
        [s!"{p}packing", s!"{p}scheduled", s!"{p}rounds", s!"{p}feedforward"]
  let serializes := (List.range 8).map fun i => s!"serialize{i}"
  text := text ++ shapeLemma "blocks" (shapeChain (blockNames count)) (blockNames count) ++
    shapeLemma "serialized" (shapeChain serializes) serializes ++
    shapeLemma "body" "inputShapes ++ (initialShapes ++ (paddingShapes ++ (blocksShapes ++ serializedShapes)))"
      ["input", "initial", "padding", "blocks", "serialized"] ++
    s!"end {t.ns}\n"
  return text

def regionChecks (t : Target) (group : List Stage) : String :=
  s!"import {t.pre}.CheckpointData
import Midnight.SHA256.MultiBlock.RegionFacts

namespace {t.ns}
open Halo2

set_option Elab.async false
set_option maxRecDepth 10000
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 2000000
multiblock_region_attributes

" ++ String.join (group.map fun st =>
    s!"theorem {st.name}Regions (offset : Nat) :\n" ++
    s!"    ({st.name}Operations offset).Forall RegionFacts.RegionOK := by\n" ++
    s!"  multiblock_unfold {st.name}\n  cbv\n\n") ++
  s!"end {t.ns}\n"

def regions (t : Target) (count : Nat) (stages : List Stage) : String := Id.run do
  let names := stages.map (·.name)
  -- `chained` parts end in `[]`; the last part of an unchained list is its tail.
  let term (parts : List String) (chained : Bool) : String :=
    let last := if chained then "trivial" else s!"{parts.getLast!}Regions offset"
    let init := if chained then parts else parts.dropLast
    init.foldr (fun p acc => s!"List.forall_append.mpr ⟨{p}Regions offset, {acc}⟩") last
  let regionLemma (name : String) (parts : List String) (chained : Bool) : String :=
    s!"theorem {name}Regions (offset : Nat) :\n    ({name}Operations offset).Forall RegionFacts.RegionOK := by\n" ++
    s!"  unfold {name}Operations\n  exact {term parts chained}\n\n"
  let mut text := s!"import {t.pre}.CheckpointComposition
import {t.pre}.CheckpointRegionChecks

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the region facts of the body,
composed from the checked stages. -/
namespace {t.ns}
open Halo2

attribute [local irreducible] " ++ " ".intercalate (names.map (· ++ "Operations")) ++ "

"
  for b in List.range count do
    let p := s!"b{b}"
    let prepares := (List.range 16).map fun i => s!"{p}prepare{i}"
    let expands := (List.range' 16 48).map fun i => s!"{p}expand{i}"
    let rounds := (List.range 64).map fun i => s!"{p}round{i}"
    text := text ++ regionLemma s!"{p}prepared" prepares true ++ regionLemma s!"{p}expanded" expands true ++
      regionLemma s!"{p}scheduled" [s!"{p}prepared", s!"{p}expanded"] true ++
      regionLemma s!"{p}rounds" rounds true ++
      regionLemma s!"{p}block" [s!"{p}packing", s!"{p}scheduled", s!"{p}rounds", s!"{p}feedforward"] false
  let serializes := (List.range 8).map fun i => s!"serialize{i}"
  text := text ++ regionLemma "blocks" (blockNames count) true ++
    regionLemma "serialized" serializes true ++
    regionLemma "body" ["input", "initial", "padding", "blocks", "serialized"] false ++
    s!"end {t.ns}\n"
  return text

def boundsText (state : Midnight.Math.FloorPlanner.SimplePlacement.Bounds × List Nat) : String :=
  "(" ++ list (state.1.map fun (c, v) => s!"(({columnText c}), {v})") ++ ", " ++
    list (state.2.map toString) ++ ")"

/-- The planner fold over the body's shapes in chunks: the input, IV, padding and first block, then
one block per chunk, the last with the digest. The kernel checks each chunk from the state the
previous one ends in, which keeps its peak memory one chunk's. -/
def placement (t : Target) (count : Nat) (stages : List Stage) : String := Id.run do
  let shapesOf (prefixes : List String) : List Halo2.FloorPlanner.RegionShapeSummary :=
    (stages.filter fun st => prefixes.any fun p => st.name.startsWith p).flatMap (·.shapes)
  let blockPrefix (b : Nat) : List String :=
    [s!"b{b}packing", s!"b{b}prepare", s!"b{b}expand", s!"b{b}round", s!"b{b}feedforward"]
  let letter (i : Nat) : String := String.singleton (Char.ofNat (65 + i))
  let parts : List (List String × List Halo2.FloorPlanner.RegionShapeSummary) :=
    (List.range count).map fun b =>
      let first := if b = 0 then ["inputShapes", "initialShapes", "paddingShapes"] else []
      let last := if b + 1 = count then ["serializedShapes"] else []
      let names := first ++ [s!"b{b}blockShapes"] ++ last
      let shapes := (if b = 0 then shapesOf ["input", "initial", "padding"] else []) ++
        shapesOf (blockPrefix b) ++ (if b + 1 = count then shapesOf ["serialize"] else [])
      (names, shapes)
  let body := parts.flatMap (·.2)
  let starts := Midnight.Math.FloorPlanner.SimpleShapes.starts body
  let rows := Halo2.FloorPlanner.V1.slottedSummaryEndFrom body starts
  let rightNest (xs : List String) : String :=
    match xs.reverse with
    | [] => "[]"
    | last :: rest => rest.foldl (fun acc x =>
        s!"{x} ++ {if acc.contains '+' then s!"({acc})" else acc}") last
  let mut text := s!"import {t.pre}.CheckpointPlacement
import Midnight.SHA256.MultiBlock.PlacementCore

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the {t.length}-byte synthesis is the
composed checked stages, so its region shapes are `bodyShapes` and the Simple planner places it in
{rows} rows. -/
namespace {t.pre}.Placement
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner {t.ns}

attribute [local irreducible] serialize7Output serialize7After bodyOperations in
theorem body_run (offset : Nat) :
    MultiBlock.WitnessCircuit.body {t.programs} [] offset =
      ((serialize7Output offset, (serialize7After offset).1),
       (bodyOperations offset, (serialize7After offset).2)) :=
  PlacementCore.body_run bodyChecked offset

attribute [local irreducible] serialize7Output serialize7After bodyOperations in
theorem synthesize_operations (offset : Nat) :
    (MultiBlock.WitnessCircuit.synthesize {t.programs}).operations offset =
      bodyOperations offset :=
  PlacementCore.synthesize_operations bodyChecked offset

theorem synthesize_observe (offset : Nat) :
    SimpleShapes.observe ((MultiBlock.WitnessCircuit.synthesize {t.programs}).operations
      offset) = bodyShapes := by
  rw [synthesize_operations, bodyShapes_eq]

/-- {body.length} regions at every offset. -/
theorem synthesize_regions (offset : Nat) :
    ((MultiBlock.WitnessCircuit.synthesize {t.programs}).operations offset).regionCount =
      {body.length} := by
  rw [PlacementCore.regionCount_observe, synthesize_observe]
  decide +kernel

"
  let mut state : Midnight.Math.FloorPlanner.SimplePlacement.Bounds × List Nat := ⟨[], []⟩
  let mut index := 0
  let mut previous := "⟨[], []⟩"
  let mut i := 0
  for (names, shapes) in parts do
    let l := letter i
    state := (Halo2.FloorPlanner.indexRegionSummaries index shapes).foldl
      Midnight.Math.FloorPlanner.SimplePlacement.modelStep state
    text := text ++ s!"def part{l} : List RegionShapeSummary := {rightNest names}\n" ++
      "set_option maxRecDepth 100000 in\n" ++
      s!"def state{l} : SimplePlacement.Bounds × List Nat :=\n  {boundsText state}\n\n" ++
      "set_option maxRecDepth 100000 in\n" ++
      s!"theorem fold{l} : (indexRegionSummaries {index} part{l}).foldl SimplePlacement.modelStep {previous} =\n" ++
      s!"    state{l} := by\n  decide +kernel\n\n" ++
      s!"theorem part{l}_length : part{l}.length = {shapes.length} := by decide +kernel\n\n"
    previous := s!"state{l}"
    index := index + shapes.length
    i := i + 1
  let letters := (List.range count).map letter
  let partsText := rightNest (letters.map (s!"part{·}"))
  text := text ++ s!"theorem bodyShapes_split : bodyShapes = {partsText} := by
  simp only [bodyShapes, blocksShapes, {", ".intercalate (letters.map (s!"part{·}"))}, List.append_assoc,
    List.append_nil]

theorem starts_eq : SimpleShapes.starts bodyShapes = {previous}.2 := by
  unfold SimpleShapes.starts
  rw [bodyShapes_split]
" ++ String.join ((letters.dropLast).map fun l =>
      s!"  rw [PlacementCore.index_append, List.foldl_append, fold{l}, part{l}_length]\n") ++
    s!"  rw [fold{letters.getLast!}]

set_option maxRecDepth 100000 in
theorem planned_rows : V1.slottedSummaryEndFrom bodyShapes (SimpleShapes.starts bodyShapes) = {rows} := by
  rw [starts_eq]
  decide +kernel

end {t.pre}.Placement
"
  return text

/-- The length's `Generated` facts, from its checkpoint modules. -/
def factsFile (t : Target) : String :=
  let cases := " | ".intercalate ((List.range 32).map fun _ => "h")
  s!"import {t.pre}.Placement
import {t.pre}.CheckpointRegions
import Midnight.SHA256.MultiBlock.Generated

/-! GENERATED by `scripts/multiblock/GenerateCheckpoints.lean`: the {t.length}-byte synthesis's
`Generated` facts. -/
namespace {t.pre}.Facts
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner {t.ns}

attribute [local irreducible] MultiBlock.WitnessCircuit.body bodyOperations

theorem regionOK (offset : Nat) :
    ((MultiBlock.WitnessCircuit.synthesize {t.programs}).operations offset).Forall
      RegionFacts.RegionOK := by
  rw [Placement.synthesize_operations]
  exact bodyRegions offset

theorem synthesize_output :
    (MultiBlock.WitnessCircuit.synthesize {t.programs}).output 0 = serialize7Output 0 := by
  rw [MultiBlock.Preimage.synthesize_output]
  unfold Circuit.output
  rw [Placement.body_run]

theorem outputSize : ((MultiBlock.WitnessCircuit.synthesize {t.programs}).output 0).size = 32 := by
  rw [synthesize_output]
  unfold serialize7Output
  rfl

theorem outputColumns :
    ∀ c ∈ ((MultiBlock.WitnessCircuit.synthesize {t.programs}).output 0).toList,
      c.cell.column = (⟨1⟩ : Column .advice).toAny := by
  intro c member
  rw [synthesize_output] at member
  unfold serialize7Output at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with {cases} <;> (rw [h]; rfl)

set_option maxRecDepth 100000 in
theorem columnsBounded : bodyShapes.all (fun shape => shape.columns.all fun column =>
    decide (Admission.PhysicalPlacement.ColumnBound column)) = true := by
  decide +kernel

def facts : MultiBlock.Generated {t.length} where
  shapes := bodyShapes
  regionCount := _
  rows := _
  observe := Placement.synthesize_observe
  regions := Placement.synthesize_regions
  regionOK := regionOK
  plannedRows := Placement.planned_rows
  fits := by decide
  columnsBounded := columnsBounded
  outputSize := outputSize
  outputColumns := outputColumns

end {t.pre}.Facts
"

end Generate

#eval show IO Unit from do
  let length := ((← IO.getEnv "MB_LENGTH").bind String.toNat?).getD 134
  let t : Generate.Target := ⟨length⟩
  let stages := Generate.stages t
  let count := (stages.filter fun st => st.name.endsWith "feedforward").length
  let dir := t.dir
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/CheckpointData.lean"
    (Generate.header t ++ "\n".intercalate (stages.map Generate.stageText) ++
      s!"\nend {t.ns}\n")
  IO.FS.createDirAll s!"{dir}/CheckpointChecks"
  IO.FS.createDirAll s!"{dir}/CheckpointShapeChecks"
  IO.FS.createDirAll s!"{dir}/CheckpointRegionChecks"
  let groups := (List.range ((stages.length + 24) / 25)).map fun g => (stages.drop (25 * g)).take 25
  let mut index := 0
  for group in groups do
    IO.FS.writeFile s!"{dir}/CheckpointChecks/Group{index}.lean"
      (Generate.checksHeader t index none ++ String.join (group.map Generate.check) ++
        s!"end {t.ns}\n")
    IO.FS.writeFile s!"{dir}/CheckpointShapeChecks/Group{index}.lean" (Generate.shapeChecks t group)
    IO.FS.writeFile s!"{dir}/CheckpointRegionChecks/Group{index}.lean" (Generate.regionChecks t group)
    index := index + 1
  let imports (sub : String) := String.join ((List.range index).map fun g =>
    s!"import {t.pre}.{sub}.Group{g}\n")
  IO.FS.writeFile s!"{dir}/CheckpointChecks.lean" (imports "CheckpointChecks")
  IO.FS.writeFile s!"{dir}/CheckpointShapeChecks.lean" (imports "CheckpointShapeChecks")
  IO.FS.writeFile s!"{dir}/CheckpointRegionChecks.lean" (imports "CheckpointRegionChecks")
  IO.FS.writeFile s!"{dir}/CheckpointRegions.lean" (Generate.regions t count stages)
  IO.FS.writeFile s!"{dir}/CheckpointComposition.lean" (Generate.composition t count stages)
  IO.FS.writeFile s!"{dir}/CheckpointShapes.lean" (Generate.shapesFile t stages)
  IO.FS.writeFile s!"{dir}/CheckpointPlacement.lean" (Generate.checkpointPlacement t count stages)
  IO.FS.writeFile s!"{dir}/Placement.lean" (Generate.placement t count stages)
  IO.FS.writeFile s!"{dir}/Facts.lean" (Generate.factsFile t)
  IO.println (s!"{length} bytes: {stages.length} stages, {count} blocks, {index} groups, " ++
    s!"final region {(stages.getLast!).next}, {(stages.map (·.shapes.length)).sum} shapes")
