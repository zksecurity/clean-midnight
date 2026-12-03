import Midnight.SHA256.MultiBlock.Inputs
import Midnight.SHA256.MultiBlock.Padding
import Midnight.SHA256.MultiBlock.Compress
import Midnight.SHA256.MultiBlock.Spec
import Midnight.SHA256.Semantics.BodyInput

/-! The body at any message length: the input regions, the IV, the padding, the block loop and the digest
serialisation. Each block is `Compress.compress_sound` from the previous chaining state, so the
loop computes Clean's `foldl compressBlock H0` over the padded blocks. -/
namespace Midnight.SHA256.MultiBlock.Body
open Halo2 hiding Cell
open Midnight.SHA256 Midnight.SHA256.WitnessCircuit WitnessBuild
open Semantics Semantics.Initialize Semantics.RoundGadgets Semantics.PrepareCircuit

abbrev Cell := WitnessCircuit.Cell
abbrev Cache := WitnessCircuit.Cache

/-! ## The source, regrouped -/

/-- Block `b` of a padded byte list, as Clean's `pad` cuts it. -/
def blockOf (padded : List Nat) (b : Nat) : Vector Nat 16 :=
  Specs.SHA256.bytesToBlock (Vector.mapFinRange 64 fun j => padded.getD (64 * b + j.val) 0)

def step (padded : Array Cell) (b : Nat) (state : Compression) : Build Compression := do
  let block ← WitnessCircuit.blockFromBytes (padded.extract (64 * b) (64 * b + 64))
  MultiBlock.WitnessCircuit.compress state block

def blocks (padded : Array Cell) (indices : List Nat) (state : Compression) : Build Compression :=
  forIn indices state fun b state => do return .yield (← step padded b state)

def suffix (bytes : Array Cell) : Build (Array Cell) := do
  let initial ← WitnessCircuit.initialState
  let padded ← MultiBlock.WitnessCircuit.pad bytes
  let final ← blocks padded (List.range (padded.size / 64)) initial
  Digest.serialize (plainState final)

theorem source_body {n : Nat} (input : Vector (WitgenIR F 1) n) :
    MultiBlock.WitnessCircuit.body input =
      (do let bytes ← MultiBlock.WitnessCircuit.assignBytes input; suffix bytes) := by
  have range : ∀ k, List.range' 0 [:k].size = List.range k := fun k => by
    simp [List.range'_eq_map_range]
  unfold MultiBlock.WitnessCircuit.body suffix blocks step Digest.serialize
  simp only [WitnessBuild.bind_assoc, WitnessBuild.bind_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', range]

attribute [local irreducible] MultiBlock.WitnessCircuit.body MultiBlock.WitnessCircuit.assignBytes
  WitnessCircuit.initialState MultiBlock.WitnessCircuit.pad WitnessCircuit.blockFromBytes
  MultiBlock.WitnessCircuit.compress Digest.serialize

theorem step_lawful (padded : Array Cell) (b : Nat) (state : Compression) :
    Lawful (step padded b state) :=
  lawful_bind (Block.blockFromBytes_lawful _) fun block => Compress.compress_lawful state block

theorem blocks_lawful (padded : Array Cell) (indices : List Nat) (state : Compression) :
    Lawful (blocks padded indices state) :=
  lawful_forIn_list indices state _ fun b _ state =>
    lawful_bind (step_lawful padded b state) fun _ => lawful_pure _

theorem suffix_lawful (bytes : Array Cell) : Lawful (suffix bytes) := by
  unfold suffix
  refine lawful_bind Initialize.initialState_lawful fun initial => ?_
  refine lawful_bind (Padding.pad_lawful bytes) fun padded => ?_
  exact lawful_bind (blocks_lawful _ _ _) fun _ => Digest.serialize_lawful _

theorem body_lawful {n : Nat} (input : Vector (WitgenIR F 1) n) :
    Lawful (MultiBlock.WitnessCircuit.body input) := by
  rw [source_body]
  exact lawful_bind (Inputs.assignBytes_lawful input) suffix_lawful

/-! ## The block loop -/

/-- The padded cells hold the byte list `padded`. -/
def PaddedRep (env : Placed Environment F) (cells : Array Cell) (padded : List Nat) : Prop :=
  (cells.map (cellValue env.place env.env)).toList = padded ∧ ∀ x ∈ padded, x < 256

theorem PaddedRep.size {env : Placed Environment F} {cells : Array Cell} {padded : List Nat}
    (rep : PaddedRep env cells padded) : cells.size = padded.length := by
  have h := congrArg List.length rep.1
  simpa using h

theorem PaddedRep.value {env : Placed Environment F} {cells : Array Cell} {padded : List Nat}
    (rep : PaddedRep env cells padded) (i : Nat) (hi : i < cells.size) :
    cellValue env.place env.env cells[i] = padded.getD i 0 := by
  have h := congrArg (fun list : List Nat => list.getD i 0) rep.1
  rw [← h]
  simp [hi]

/-- A 64-byte slice of the padded cells is a block's byte input. -/
theorem slice_rep {env : Placed Environment F} {cells : Array Cell} {padded : List Nat}
    (rep : PaddedRep env cells padded) (b : Nat) (hb : 64 * b + 64 ≤ padded.length) :
    (cells.extract (64 * b) (64 * b + 64)).size = 64 ∧
      Block.ByteInputs env (cells.extract (64 * b) (64 * b + 64)) ∧
      Block.byteVector env (cells.extract (64 * b) (64 * b + 64)) =
        Vector.mapFinRange 64 fun j => padded.getD (64 * b + j.val) 0 := by
  have hsize := rep.size
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro cell member
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp member
    have hj' : j < 64 := by simp at hj; omega
    have value := rep.value (64 * b + j) (by omega)
    change cellValue env.place env.env _ < 256
    rw [Array.getElem_extract, value]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact rep.2 _ (List.getElem_mem _)
  · apply Vector.ext
    intro j hj
    have value := rep.value (64 * b + j) (by omega)
    simp only [Block.byteVector, Vector.getElem_mapFinRange]
    rw [getElem!_pos _ j (by simp; omega), Array.getElem_extract]
    exact value

theorem blockOf_lt (padded : List Nat) (bytes : ∀ x ∈ padded, x < 256) (b : Nat) (i : Fin 16) :
    (blockOf padded b)[i] < 2 ^ 32 := by
  have byte : ∀ k, padded.getD k 0 < 256 := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    cases h : padded[k]? with
    | none => simp
    | some x => exact bytes x (List.mem_of_getElem? h)
  simp only [blockOf, Specs.SHA256.bytesToBlock, Vector.getElemFin_mapFinRange,
    Vector.getElem_mapFinRange, Specs.SHA256.bytesToWord32BE]
  have h0 := byte (64 * b + 4 * i.val)
  have h1 := byte (64 * b + (4 * i.val + 1))
  have h2 := byte (64 * b + (4 * i.val + 2))
  have h3 := byte (64 * b + (4 * i.val + 3))
  omega

section Sound
variable (env : Placed Environment F) (table : Gates.SpreadTable env.env)
  {cells : Array Cell} {padded : List Nat} (rep : PaddedRep env cells padded)
include rep

theorem block_sound (b : Nat) (hb : 64 * b + 64 ≤ padded.length) :
    Sound env (WitnessCircuit.blockFromBytes (cells.extract (64 * b) (64 * b + 64)))
      (fun block => block.map (cellValue env.place env.env) = (blockOf padded b).toArray ∧
        ∀ cell ∈ block, cellValue env.place env.env cell < 2 ^ 32) := by
  intro cache self valid satisfied
  obtain ⟨size, bytes, vector⟩ := slice_rep rep b hb
  obtain ⟨_, reference, nextCache⟩ :=
    Block.blockFromBytes_reference _ size env bytes cache self valid satisfied
  have values : (((WitnessCircuit.blockFromBytes (cells.extract (64 * b) (64 * b + 64))).run
      cache).output self).1.map (cellValue env.place env.env) = (blockOf padded b).toArray := by
    rw [blockOf, ← vector]
    exact reference
  refine ⟨⟨values, ?_⟩, nextCache⟩
  intro cell member
  have hm : cellValue env.place env.env cell ∈ (blockOf padded b).toArray := by
    rw [← values]
    exact Array.mem_map.mpr ⟨cell, member, rfl⟩
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hm
  rw [← heq]
  exact blockOf_lt padded rep.2 b ⟨i, by simpa using hi⟩

include table in
theorem step_sound (b : Nat) (hb : 64 * b + 64 ≤ padded.length) (state : Compression)
    (h : Vector Nat 8) (stateRep : StateRep env state h) :
    Sound env (step cells b state)
      (fun next => StateRep env next (Specs.SHA256.compressBlock h (blockOf padded b))) := by
  unfold step
  apply sound_bind (Block.blockFromBytes_lawful _) (block_sound env rep b hb)
  intro block blockRep
  exact Compress.compress_sound env table state h stateRep block _ blockRep.1 blockRep.2

include table in
theorem blocks_sound (indices : List Nat) (hb : ∀ b ∈ indices, 64 * b + 64 ≤ padded.length)
    (state : Compression) (h : Vector Nat 8) (stateRep : StateRep env state h) :
    Sound env (blocks cells indices state)
      (fun final => StateRep env final
        ((indices.map (blockOf padded)).foldl Specs.SHA256.compressBlock h)) := by
  induction indices generalizing state h with
  | nil => exact sound_pure env state _ stateRep
  | cons b rest ih =>
    unfold blocks
    rw [forIn_yield_cons]
    apply sound_bind (step_lawful cells b state)
      (step_sound env table rep b (hb b List.mem_cons_self) state h stateRep)
    intro next nextRep
    exact ih (fun b member => hb b (List.mem_cons_of_mem _ member)) next _ nextRep

end Sound

section Complete
variable (env : Placed ProverEnvironment F) (table : Gates.SpreadTable env.env.toEnvironment)
  {cells : Array Cell} {padded : List Nat} (rep : PaddedRep env.toEnvironment cells padded)
include table rep

theorem step_complete (b : Nat) (hb : 64 * b + 64 ≤ padded.length) (state : Compression)
    (h : Vector Nat 8) (stateRep : StateRep env.toEnvironment state h) :
    Complete env (step cells b state)
      (fun next => StateRep env.toEnvironment next
        (Specs.SHA256.compressBlock h (blockOf padded b))) := by
  unfold step
  apply complete_bind (Block.blockFromBytes_lawful _) (middle := fun block =>
    block.map (cellValue env.place env.env.toEnvironment) = (blockOf padded b).toArray ∧
      ∀ cell ∈ block, cellValue env.place env.env.toEnvironment cell < 2 ^ 32)
  · intro cache self valid witnesses
    have hc := (Block.blockFromBytes_complete _ cache self env valid witnesses).1
    exact ⟨hc, block_sound env.toEnvironment rep b hb cache self valid hc⟩
  · intro block blockRep
    exact Compress.compress_complete env table state h stateRep block _ blockRep.1 blockRep.2

theorem blocks_complete (indices : List Nat) (hb : ∀ b ∈ indices, 64 * b + 64 ≤ padded.length)
    (state : Compression) (h : Vector Nat 8) (stateRep : StateRep env.toEnvironment state h) :
    Complete env (blocks cells indices state)
      (fun final => StateRep env.toEnvironment final
        ((indices.map (blockOf padded)).foldl Specs.SHA256.compressBlock h)) := by
  induction indices generalizing state h with
  | nil => exact complete_pure env state _ stateRep
  | cons b rest ih =>
    unfold blocks
    rw [forIn_yield_cons]
    apply complete_bind (step_lawful cells b state)
      (step_complete env table rep b (hb b List.mem_cons_self) state h stateRep)
    intro next nextRep
    exact ih (fun b member => hb b (List.mem_cons_of_mem _ member)) next _ nextRep

end Complete

/-! ## The suffix at any length -/

/-- The input cells hold the message. -/
def InputRep {n : Nat} (env : Placed Environment F) (cells : Array Cell) (message : Spec.Message n) :
    Prop :=
  Spec.Bytes message ∧ cells.map (cellValue env.place env.env) = message.toArray

theorem InputRep.size {n : Nat} {env : Placed Environment F} {cells : Array Cell}
    {message : Spec.Message n} (rep : InputRep env cells message) : cells.size = n := by
  have h := congrArg Array.size rep.2
  simpa using h

theorem paddedBytes_bytes {n : Nat} (message : Spec.Message n) (bytes : Spec.Bytes message) :
    ∀ x ∈ Spec.paddedBytes message, x < 256 := by
  intro x member
  simp only [Spec.paddedBytes, Spec.lengthBytes, List.mem_append, List.mem_cons, List.mem_replicate,
    List.not_mem_nil, or_false] at member
  rcases member with ((member | rfl) | ⟨_, rfl⟩) | member
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
    simpa using bytes ⟨i, by simpa using hi⟩
  · decide
  · decide
  · rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)

private theorem val_byte (x : Nat) (h : x < 256) : (x : F).val = x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h.trans (by norm_num [BLS12_381.scalarFieldSize]))]

/-- Rust's padding, read back as bytes, is Clean's. -/
theorem paddedFields_values (bytes : Array F) :
    ((Padding.paddedFields bytes).map ZMod.val).toList =
      (bytes.map ZMod.val).toList ++ [128] ++ List.replicate (Spec.zeroCount bytes.size) 0 ++
        Spec.lengthBytes bytes.size := by
  have zeros : MultiBlock.WitnessCircuit.zeroCount (8 * bytes.size) = Spec.zeroCount bytes.size := by
    unfold MultiBlock.WitnessCircuit.zeroCount Spec.zeroCount
    omega
  have length : (((MultiBlock.WitnessCircuit.lengthBytes (8 * bytes.size)).map
      (fun n : Nat => (n : F))).map ZMod.val).toList = Spec.lengthBytes bytes.size := by
    rw [Nat.mul_comm 8 bytes.size]
    simp only [MultiBlock.WitnessCircuit.lengthBytes, Spec.lengthBytes, List.map_toArray,
      List.map_cons, List.map_nil, List.toList_toArray, Nat.pow_zero, Nat.div_one]
    simp only [val_byte _ (Nat.mod_lt _ (by decide : 256 > 0))]
  have h128 : (128 : F).val = 128 := val_byte 128 (by decide)
  simp only [Padding.paddedFields, Array.map_append, Array.map_push, Array.map_replicate,
    Array.toList_append, Array.toList_push, Array.toList_replicate, ZMod.val_zero, h128, zeros,
    length]

theorem padded_rep {n : Nat} (env : Placed Environment F) {bytes padded : Array Cell}
    {message : Spec.Message n} (rep : InputRep env bytes message)
    (value : Block.readArray env padded = Padding.paddedFields (Block.readArray env bytes)) :
    PaddedRep env padded (Spec.paddedBytes message) := by
  refine ⟨?_, paddedBytes_bytes message rep.1⟩
  have hsize : (Block.readArray env bytes).size = n := by simpa [Block.readArray] using rep.size
  have hv := congrArg (fun values : Array F => (values.map ZMod.val).toList) value
  simp only [paddedFields_values, hsize] at hv
  have hm : (Block.readArray env bytes).map ZMod.val = message.toArray := by
    rw [← rep.2]
    simp [Block.readArray, Function.comp_def, cellValue, Block.read]
  rw [hm] at hv
  simp only [Block.readArray, Array.map_map, Function.comp_def] at hv
  have unfold : cellValue env.place env.env = fun x => (x.eval env.place env.env).val := rfl
  simpa [Spec.paddedBytes, unfold, Block.read, Vector.toList] using hv

theorem blocks_eq {n : Nat} (message : Spec.Message n) :
    (List.range (Spec.blockCount n)).map (blockOf (Spec.paddedBytes message)) =
      Spec.blocks message := rfl

private theorem block_fits {n : Nat} (message : Spec.Message n) :
    ∀ b ∈ List.range (Spec.blockCount n), 64 * b + 64 ≤ (Spec.paddedBytes message).length := by
  intro b member
  rw [List.mem_range] at member
  rw [Spec.paddedBytes_length]
  omega

theorem suffix_sound {n : Nat} (env : Placed Environment F) (range : Range.ByteTable env.env)
    (spread : Gates.SpreadTable env.env) (bytes : Array Cell) (message : Spec.Message n)
    (rep : InputRep env bytes message) :
    Sound env (suffix bytes)
      (fun output => Digest.values env output = (Spec.digest message).toArray) := by
  unfold suffix
  apply sound_bind Initialize.initialState_lawful (Initialize.initialState_sound env)
  intro initial initialRep
  apply sound_bind (Padding.pad_lawful bytes) (firstPost := fun padded =>
    PaddedRep env padded (Spec.paddedBytes message))
  · intro cache self valid satisfied
    obtain ⟨value, nextCache⟩ := Padding.pad_sound bytes cache self env valid satisfied
    exact ⟨padded_rep env rep value, nextCache⟩
  intro padded paddedRep
  have count : padded.size / 64 = Spec.blockCount n := by
    rw [paddedRep.size, Spec.paddedBytes_length]; omega
  rw [count]
  apply sound_bind (blocks_lawful _ _ _) (blocks_sound env spread paddedRep _
    (block_fits message) initial _ initialRep)
  intro final finalRep
  rw [blocks_eq, ← Spec.hashWords_eq_fold] at finalRep
  intro cache self valid satisfied
  obtain ⟨value, cacheEq⟩ := Digest.serialize_sound (plainState final) _ env range
    finalRep.plainValues finalRep.bounded cache self satisfied
  exact ⟨value, cacheEq.symm ▸ valid⟩

theorem suffix_complete {n : Nat} (env : Placed ProverEnvironment F)
    (range : Range.ByteTable env.env.toEnvironment)
    (spread : Gates.SpreadTable env.env.toEnvironment) (bytes : Array Cell)
    (message : Spec.Message n) (rep : InputRep env.toEnvironment bytes message) :
    Complete env (suffix bytes)
      (fun output => Digest.values env.toEnvironment output = (Spec.digest message).toArray) := by
  unfold suffix
  apply complete_bind Initialize.initialState_lawful (BodyInput.initialState_complete_action env)
  intro initial initialRep
  apply complete_bind (Padding.pad_lawful bytes) (middle := fun padded =>
    PaddedRep env.toEnvironment padded (Spec.paddedBytes message))
  · intro cache self valid witnesses
    obtain ⟨hc, value, nextCache⟩ := Padding.pad_complete bytes cache self env valid witnesses
    exact ⟨hc, padded_rep env.toEnvironment rep value, nextCache⟩
  intro padded paddedRep
  have count : padded.size / 64 = Spec.blockCount n := by
    rw [paddedRep.size, Spec.paddedBytes_length]; omega
  rw [count]
  apply complete_bind (blocks_lawful _ _ _) (blocks_complete env spread paddedRep _
    (block_fits message) initial _ initialRep)
  intro final finalRep
  rw [blocks_eq, ← Spec.hashWords_eq_fold] at finalRep
  intro cache self valid witnesses
  obtain ⟨hc, value, cacheEq⟩ := Digest.serialize_complete (plainState final) _ env range
    finalRep.plainValues finalRep.bounded cache self witnesses
  exact ⟨hc, value, cacheEq.symm ▸ valid⟩

/-! ## The body -/

/-- The message from the cells the input regions return. -/
def extractMessage (n : Nat) (env : Placed Environment F) (cells : Array Cell) : Spec.Message n :=
  Vector.mapFinRange n fun i => cellValue env.place env.env cells[i.val]!

theorem extract_rep {n : Nat} (env : Placed Environment F) (cells : Array Cell) (size : cells.size = n)
    (bytes : Block.ByteInputs env cells) : InputRep env cells (extractMessage n env cells) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [extractMessage, Vector.getElem_mapFinRange, Fin.getElem_fin]
    rw [getElem!_pos cells i.val (by omega)]
    exact bytes _ (Array.getElem_mem _)
  · apply Array.ext
    · simp [size]
    · intro i hi _
      simp [extractMessage, Vector.getElem_mapFinRange, getElem!_pos cells i (by simpa using hi)]

theorem inputRep_extract {n : Nat} {env : Placed Environment F} {cells : Array Cell}
    {message : Spec.Message n} (rep : InputRep env cells message) :
    extractMessage n env cells = message := by
  apply Vector.ext
  intro i hi
  have h := congrArg (fun values : Array Nat => values[i]!) rep.2
  have hc : i < cells.size := by rw [rep.size]; exact hi
  rw [getElem!_pos _ i (by simpa using hc), getElem!_pos _ i (by simpa using hi)] at h
  simpa [extractMessage, Vector.getElem_mapFinRange, getElem!_pos cells i hc] using h

/-- The message the body's input regions hold, at the actual region index and cache. -/
def extractedMessage {n : Nat} (input : Vector (WitgenIR F 1) n) (cache : Cache) (self : RegionIndex)
    (env : Placed Environment F) : Spec.Message n :=
  extractMessage n env ((MultiBlock.WitnessCircuit.assignBytes input cache).output self).1

theorem body_sound {n : Nat} (input : Vector (WitgenIR F 1) n) (cache : Cache) (self : RegionIndex)
    (env : Placed Environment F) (range : Range.ByteTable env.env)
    (spread : Gates.SpreadTable env.env) (cacheValid : Linear.CacheMeaning env cache)
    (satisfied : Constraints env.place env.env
      ((MultiBlock.WitnessCircuit.body input cache).operations self) self) :
    let output := (MultiBlock.WitnessCircuit.body input cache).output self
    Spec.Bytes (extractedMessage input cache self env) ∧
      Digest.values env output.1 = (Spec.digest (extractedMessage input cache self env)).toArray ∧
      Linear.CacheMeaning env output.2 := by
  rw [source_body] at satisfied ⊢
  rw [bind_constraints _ _ (Inputs.assignBytes_lawful input)] at satisfied
  obtain ⟨bytes, size, cacheEq⟩ :=
    Inputs.assignBytes_sound input cache self env range satisfied.1
  have rep := extract_rep env _ size bytes
  have cacheEq' : ((MultiBlock.WitnessCircuit.assignBytes input cache).output self).2 = cache :=
    cacheEq
  obtain ⟨value, finalCache⟩ := suffix_sound env range spread _ _ rep _ _
    (by rw [cacheEq']; exact cacheValid) satisfied.2
  simp only [bind_output]
  exact ⟨rep.1, value, finalCache⟩

/-- The prover's message: the input programs' values. -/
def honestMessage {n : Nat} (input : Vector (WitgenIR F 1) n) (env : Placed ProverEnvironment F) :
    Spec.Message n :=
  input.map fun program => (program.eval env)[0].val

theorem assignBytes_complete {n : Nat} (input : Vector (WitgenIR F 1) n) (env : Placed ProverEnvironment F)
    (table : Range.ByteTable env.env.toEnvironment)
    (honest : Semantics.Inputs.HonestBytes env input.toList) :
    Complete env (MultiBlock.WitnessCircuit.assignBytes input)
      (fun cells => InputRep env.toEnvironment cells (honestMessage input env)) := by
  intro cache self valid witnesses
  obtain ⟨hc, hv, hk⟩ := Inputs.assignBytes_complete input cache self env table honest witnesses
  refine ⟨hc, ⟨fun i => ?_, ?_⟩, hk.symm ▸ valid⟩
  · simp only [honestMessage, Fin.getElem_fin, Vector.getElem_map]
    exact honest input[i] (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt))
  · have h := congrArg (fun xs : Array F => xs.map ZMod.val) hv
    change (((MultiBlock.WitnessCircuit.assignBytes input) cache).output self).1.map
      (fun cell => cellValue env.toEnvironment.place env.toEnvironment.env cell) = _
    simpa only [Block.readArray, honestMessage, Vector.toArray_map, Array.map_map,
      Function.comp_def, cellValue, Block.read, StateT.run] using h

theorem body_complete {n : Nat} (input : Vector (WitgenIR F 1) n) (env : Placed ProverEnvironment F)
    (range : Range.ByteTable env.env.toEnvironment)
    (spread : Gates.SpreadTable env.env.toEnvironment)
    (honest : Semantics.Inputs.HonestBytes env input.toList) :
    Complete env (MultiBlock.WitnessCircuit.body input)
      (fun output => Digest.values env.toEnvironment output =
        (Spec.digest (honestMessage input env)).toArray) := by
  rw [source_body]
  apply complete_bind (Inputs.assignBytes_lawful input) (assignBytes_complete input env range honest)
  intro bytes rep
  exact suffix_complete env range spread bytes _ rep

end Midnight.SHA256.MultiBlock.Body
