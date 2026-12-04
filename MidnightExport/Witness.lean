import MidnightExport.Export
import Clean.Circuit.WitnessExport
import Clean.Halo2.WitnessExecution
import Midnight.SHA256.WitnessInitial
import Std.Data.TreeMap

/-! The witness program of a SHA-256 contract circuit, for a prover without Lean
(`scripts/vk-export --witgen`, Rust's `examples/prove.rs`): `witgen.json` holds the contract's
flattened assignments (`Operations.assignments`) at the key's placement together with the seeded
fixed tables and explicit `assignFixed` cells matching `Rust.initial`. The export accepts every
structured `.ir` `WitgenIR F 1` program (rejecting only `.native` Lean closures), checks that every
`.advice` cell read was written by an earlier assignment (non-advice `.fixed` and `.instance` reads
come from the seeded initial environment), and allows idempotent/equal-valued rewrites checked for
consistency.

For each message it also evaluates them in Lean into `prove/HEX/witness.json`, a cross-check for
Rust's interpreter. Written cells are kept in a tree: `Execute.run`'s closure chain reads in
linear time. -/

namespace Midnight.Export.Witness
open Lean Halo2 Midnight.Keygen Midnight.Chips

attribute [local instance] lexOrd

abbrev Cells := Std.TreeMap Fast.Key F
abbrev FixedTables := Std.TreeMap Nat (Array F)

/-- Loaded nonempty lookup tables from `ops`, keeping the first nonempty load per fixed column
(matching `Rust.tableValues`). -/
def fixedTables (ops : Operations F) : FixedTables :=
  ops.foldl (init := ∅) fun tables op =>
    match op with
    | .loadTable table values =>
        if values.isEmpty || tables.contains table.inner.index then tables
        else tables.insert table.inner.index values.toArray
    | _ => tables

/-- Explicit `assignFixed` cells in `ops` at placement `place`, deduplicated per `(column, row)`
and checked for value agreement (matching `Rust.regionFixedValue`). -/
def fixedCells (place : RegionIndex → Nat) (ops : Operations F) :
    Except String (Array (Nat × Nat × F) × Cells) := do
  let mut self : RegionIndex := 0
  let mut entries : Array (Nat × Nat × F) := #[]
  let mut cells : Cells := ∅
  for op in ops do
    match op with
    | .region _ body =>
      for rop in body do
        match rop with
        | .assignFixed col row v =>
          let absRow := place self + row
          let key := Fast.key (col.toAny, (absRow : Int))
          match cells.get? key with
          | some prev =>
            unless prev == v do
              throw s!"fixed cell ({col.index}, {absRow}) assigned conflicting values"
          | none =>
            entries := entries.push (col.index, absRow, v)
            cells := cells.insert key v
        | _ => pure ()
      self := self + 1
    | _ => pure ()
  return (entries, cells)

/-- Prover environment matching `Rust.initial` plus the cells written so far: seeded fixed tables
(with row-0 default fill) and explicit `assignFixed` cells, public SHA-256 digest on instance
column 1 rows `0..31`, and written advice cells. -/
def environment (tables : FixedTables) (cells : Cells) (digest : Vector Nat 32)
    (usableRows : Nat) (hint : ProverHint F) : ProverEnvironment F where
  get column row := match column.kind with
    | .advice => cells.getD (Fast.key (column, row)) 0
    | .fixed =>
      if row < 0 then 0 else
        match tables.get? column.index with
        | some values =>
          if h : row.toNat < values.size then values[row.toNat] else values[0]!
        | none => cells.getD (Fast.key (column, row)) 0
    | .instance =>
      if column.index = 1 ∧ 0 ≤ row ∧ row.toNat < 32 then
        (digest.toArray[row.toNat]! : F)
      else 0
  usableRows := usableRows
  hint := hint

/-- Sequential witness execution matching `Execute.run` from `Rust.initial`. Verifies that any
repeat write to an already-written cell (or loaded table cell) produces the exact same value, and
returns the final cell map together with the deduplicated advice writes `(column, row, value)` in
first-write order. -/
def run (place : RegionIndex → Nat) (tables : FixedTables) (initialFixed : Cells)
    (digest : Vector Nat 32) (usableRows : Nat) (hint : ProverHint F)
    (assignments : List (Assignment F)) : Except String (Cells × Array (Nat × Int × F)) := do
  let mut cells := initialFixed
  let mut advice : Array (Nat × Int × F) := #[]
  for a in assignments do
    let key := Fast.key a.destination
    let value := (a.program.eval ⟨place, environment tables cells digest usableRows hint⟩)[0]
    let (column, row) := a.destination
    if column.kind == .fixed && row ≥ 0 then
      if let some values := tables.get? column.index then
        let expected := if h : row.toNat < values.size then values[row.toNat] else values[0]!
        unless expected == value do
          throw s!"fixed cell ({column.index}, {row}) conflicts with loaded table"
    match cells.get? key with
    | some prev =>
      unless prev == value do
        throw s!"cell {key} overwritten with conflicting value"
    | none =>
      cells := cells.insert key value
      if column.kind == .advice then
        advice := advice.push (column.index, row, value)
  return (cells, advice)

/-- Check that no assignment targets an instance column and every `.advice` cell read by an
assignment was written by an earlier assignment. Non-advice (`.fixed` and `.instance`) reads are
always permitted because they are seeded by `Rust.initial`; repeated writes to the same cell are
permitted here and checked for value consistency during execution. -/
def orderedAdviceReads (place : RegionIndex → Nat) (assignments : List (Assignment F)) : Bool := Id.run do
  let mut writtenAdvice : Std.TreeSet Fast.Key := ∅
  for a in assignments do
    if a.destination.1.kind == .instance then
      return false
    let ok := Witgen.readsAccepted
      (fun cell =>
        let addr := AssignedCell.address place cell
        addr.1.kind != .advice || writtenAdvice.contains (Fast.key addr))
      (Witgen.programReads a.program)
    if !ok then
      return false
    if a.destination.1.kind == .advice then
      writtenAdvice := writtenAdvice.insert (Fast.key a.destination)
  return true

mutual

private def fExprToJson [ToJson F] (enc : AssignedCell F → Json) : FExpr F → Json
  | .expr e => Json.mkObj [("type", "expr"), ("expr", enc e)]
  | .const c => Json.mkObj [("type", "const"), ("value", Lean.toJson c)]
  | .localVar i => Json.mkObj [("type", "localVar"), ("index", Lean.toJson i)]
  | .add x y => Json.mkObj [("type", "add"), ("lhs", fExprToJson enc x), ("rhs", fExprToJson enc y)]
  | .mul x y => Json.mkObj [("type", "mul"), ("lhs", fExprToJson enc x), ("rhs", fExprToJson enc y)]
  | .inv x => Json.mkObj [("type", "inv"), ("arg", fExprToJson enc x)]
  | .ofU64 n => Json.mkObj [("type", "ofU64"), ("arg", u64ExprToJson enc n)]
  | .ite c t e => Json.mkObj [("type", "ite"),
      ("cond", bExprToJson enc c), ("then", fExprToJson enc t), ("else", fExprToJson enc e)]
  | .listGet xs i => Json.mkObj [("type", "listGet"),
      ("items", Json.arr (fExprListToJson enc xs).toArray), ("index", u64ExprToJson enc i)]
  | .dataGet key n row col => Json.mkObj [("type", "dataGet"),
      ("table", Lean.toJson key), ("width", Lean.toJson n),
      ("row", u64ExprToJson enc row), ("col", Lean.toJson col.val)]
  | .hintGet key n row col => Json.mkObj [("type", "hintGet"),
      ("table", Lean.toJson key), ("width", Lean.toJson n),
      ("row", u64ExprToJson enc row), ("col", Lean.toJson col.val)]

private def fExprListToJson [ToJson F] (enc : AssignedCell F → Json) : List (FExpr F) → List Json
  | [] => []
  | x :: xs => fExprToJson enc x :: fExprListToJson enc xs

private def u64ExprToJson [ToJson F] (enc : AssignedCell F → Json) : U64Expr F → Json
  | .const n => Json.mkObj [("type", "const"), ("value", Lean.toJson n.toNat)]
  | .val x => Json.mkObj [("type", "val"), ("arg", fExprToJson enc x)]
  | .idx => Json.mkObj [("type", "idx")]
  | .localVar i => Json.mkObj [("type", "localVar"), ("index", Lean.toJson i)]
  | .add x y => Json.mkObj [("type", "add"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .mul x y => Json.mkObj [("type", "mul"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .div x y => Json.mkObj [("type", "div"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .mod x y => Json.mkObj [("type", "mod"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .land x y => Json.mkObj [("type", "and"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .lor x y => Json.mkObj [("type", "or"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .lxor x y => Json.mkObj [("type", "xor"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .shiftL x y => Json.mkObj [("type", "shiftLeft"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .shiftR x y => Json.mkObj [("type", "shiftRight"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .ite c t e => Json.mkObj [("type", "ite"),
      ("cond", bExprToJson enc c), ("then", u64ExprToJson enc t), ("else", u64ExprToJson enc e)]

private def bExprToJson [ToJson F] (enc : AssignedCell F → Json) : BExpr F → Json
  | .true => Json.mkObj [("type", "true")]
  | .false => Json.mkObj [("type", "false")]
  | .feq x y => Json.mkObj [("type", "eq"), ("lhs", fExprToJson enc x), ("rhs", fExprToJson enc y)]
  | .neq x y => Json.mkObj [("type", "u64Eq"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .lt x y => Json.mkObj [("type", "u64Lt"), ("lhs", u64ExprToJson enc x), ("rhs", u64ExprToJson enc y)]
  | .flt x y => Json.mkObj [("type", "lt"), ("lhs", fExprToJson enc x), ("rhs", fExprToJson enc y)]
  | .bit x i => Json.mkObj [("type", "bit"), ("arg", fExprToJson enc x), ("bit", Lean.toJson i)]
  | .not b => Json.mkObj [("type", "not"), ("arg", bExprToJson enc b)]
  | .and x y => Json.mkObj [("type", "and"), ("lhs", bExprToJson enc x), ("rhs", bExprToJson enc y)]

end

private def stepToJson [ToJson F] (enc : AssignedCell F → Json) :
    Witgen.StepOver F (AssignedCell F) → Json
  | .letF e => Json.mkObj [("kind", "field"), ("expr", fExprToJson enc e)]
  | .letU e => Json.mkObj [("kind", "u64"), ("expr", u64ExprToJson enc e)]

/-- Element 0 of a non-empty structured vector output at `idx = 0`, matching `VExprOver.eval` in
Halo2's `WitgenEnv` (`get _ _ = 0`). -/
def vExprHead : {n : Nat} → Witgen.VExprOver F (AssignedCell F) n → 0 < n → FExpr F
  | _, .lit es, h => es[0]'h
  | _, .mapRange _ body, _ => body
  | _, .envRange _, _ => .const 0
  | _, .bitsOf x, _ => .ite (.bit x 0) (.const 1) (.const 0)
  | _, .append (m := m) a b, h =>
      if hm : 0 < m then vExprHead a hm else vExprHead b (by omega)

/-- An assignment as `[kind, column, row, program]` (or `[kind, column, row, program, steps]` when
`let`-steps are present), in upstream Clean's expression schema with cells at absolute rows and
constants as decimal strings. Accepts every structured `.ir` program and rejects only `.native`
Lean closures. -/
def assignmentJson (place : RegionIndex → Nat) (a : Assignment F) : Except String Json := do
  let .ir steps out := a.program | throw "native witness closure cannot be exported"
  let e := vExprHead out (by omega)
  letI : ToJson F := ⟨fun c => toString (scalarNat c)⟩
  let cell (c : AssignedCell F) :=
    let (kind, column, row) := Fast.key (AssignedCell.address place c)
    Json.mkObj [("kind", kind), ("column", column), ("row", row)]
  let (kind, column, row) := Fast.key a.destination
  if steps.isEmpty then
    return Json.arr #[kind, column, row, fExprToJson cell e]
  else
    return Json.arr #[kind, column, row, fExprToJson cell e,
      Json.arr (steps.map (stepToJson cell)).toArray]

/-- Validate and serialize `ops` at placement `starts` into the `witgen.json` payload, returning
the JSON alongside the seeded fixed tables and fixed cells for Lean's evaluation cross-check. -/
def buildWitgen (ops : Operations F) (starts : List Nat) (placement : String) (hintWidth : Nat := 24) :
    Except String (Json × FixedTables × Cells) := do
  let place : RegionIndex → Nat := fun region => starts.toArray[region]!
  let assignments := Operations.assignments place ops 0
  unless orderedAdviceReads place assignments do
    throw "witness assignments read an unwritten advice cell or write an instance cell"
  let program ← assignments.toArray.mapM (assignmentJson place)
  let tables := fixedTables ops
  let fixedTablesJson := Json.mkObj (tables.toList.map fun (col, vals) =>
    (toString col, Json.arr (vals.map fun v => toJson (toString (scalarNat v)))))
  let (fixedEntries, initialFixed) ← fixedCells place ops
  let fixedCellsJson := Json.arr (fixedEntries.map fun (col, row, v) =>
    Json.arr #[col, row, toString (scalarNat v)])
  let json := Json.mkObj [
    ("schema", "midnight-vk-export-witgen-v1"), ("region_starts", toJson starts),
    ("contract_placement", placement),
    ("hint", Json.mkObj [("key", SHA256.Semantics.Preimage.hintKey), ("width", hintWidth)]),
    ("fixed_tables", fixedTablesJson), ("fixed_cells", fixedCellsJson),
    ("assignments", Json.arr program)]
  return (json, tables, initialFixed)

def parseMessage (hex : String) : Except String SHA256.Spec.Message := do
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"message {hex}: not lowercase hex"
  let cs := hex.toList
  unless cs.length = 48 do throw s!"message {hex}: not 24 bytes"
  let bytes ← (List.range 24).mapM fun i => return 16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)
  return Vector.ofFn fun i => bytes[i.val]!

/-- `OUT/witgen.json`, then `OUT/prove/HEX/witness.json` for each message HEX (every advice
assignment as `[column, absolute row, value]`, in first-write order). `contract` is the contract's
own placement when it uses this planner, so `contract_placement` says whether the witness is the
contract's `generated`. `hintWidth` is the message length the circuit reads; HEX messages are 24-byte only. -/
def main (source : CS) (k : Nat) (ops : Operations F) (planner : Layout.Planner) (contract : Option (List Nat))
    (args : List String) (hintWidth : Nat := 24) : IO UInt32 := do
  let out :: hexes := args | throw (IO.userError "usage: OUT_DIR HEX...")
  let out : System.FilePath := out
  let messages ← hexes.mapM fun hex => return (hex, ← IO.ofExcept (parseMessage hex))
  let start ← IO.monoMsNow
  let starts := (layout source ops k planner).regionStarts
  let place : RegionIndex → Nat := fun region => starts.toArray[region]!
  let assignments := Operations.assignments place ops 0
  -- Rust's stream may add an instance read before an otherwise unassigned instance-copied cell.
  unless (Operations.assignments place (Canonical.rustOps source ops) 0).map (·.destination) ==
      assignments.map (·.destination) do
    throw (IO.userError "the key's stream assigns cells the contract's does not")
  let usableRows := 2 ^ k - source.blindingFactors - 1
  for (column, row) in assignments.map (·.destination) do
    if column.kind == .advice && (column.index ≥ source.numAdvice || row < 0 || row.toNat ≥ usableRows) then
      throw (IO.userError s!"advice cell {column.index} {row} outside {source.numAdvice} columns, {usableRows} rows")
  let placement := if contract == some starts then "same" else "differs"
  let (witgen, tables, initialFixed) ← IO.ofExcept (buildWitgen ops starts placement hintWidth)
  IO.FS.writeFile (out / "witgen.json") witgen.compress
  let planned ← IO.monoMsNow
  IO.println s!"witgen: {assignments.length} assignments, contract placement {placement}, exported in {planned - start} ms"
  for (hex, message) in messages do
    let t0 ← IO.monoMsNow
    let digest := SHA256.Spec.digest message
    let (_, adviceEntries) ← IO.ofExcept (run place tables initialFixed digest usableRows
      (SHA256.WitnessInitial.hintFor message) assignments)
    let advice := adviceEntries.map fun (col, row, val) =>
      Json.arr #[col, row, toString (scalarNat val)]
    let t1 ← IO.monoMsNow
    let dir := out / "prove" / hex
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "witness.json") (Json.mkObj [
      ("schema", "midnight-vk-export-witness-v1"), ("message", toJson message.toArray), ("digest", toJson digest.toArray),
      ("region_starts", toJson starts), ("contract_placement", placement), ("advice", Json.arr advice),
      ("ms", Json.mkObj [("witness", t1 - t0)])]).compress
    IO.println s!"witness {hex}: {advice.size} advice cells in {t1 - t0} ms"
  return 0

end Midnight.Export.Witness
