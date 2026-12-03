import Midnight.SHA256.MultiBlock.Body
import Midnight.SHA256.Semantics.Preimage

/-! The preimage circuit at any message length `n`: the body over `n` hint bytes, the public digest copies on
instance column 1 and the tables. Its own table loads give the lookup meanings, as at 24 bytes. -/
namespace Midnight.SHA256.MultiBlock.Preimage
open Halo2 hiding Cell
open Midnight.SHA256 Midnight.SHA256.WitnessCircuit
open Semantics Semantics.Preimage

abbrev Cell := WitnessCircuit.Cell

variable {n : Nat}

attribute [local irreducible] MultiBlock.WitnessCircuit.body MultiBlock.WitnessCircuit.synthesize
  MultiBlock.WitnessCircuit.assignBytes Spec.digest

/-! ## The hint -/

/-- The `n` message bytes, one hint row under the 24-byte circuit's key. -/
def privatePrograms (n : Nat) : Vector (WitgenIR F 1) n :=
  Vector.ofFn fun i : Fin n => .ofFExpr (.hintGet hintKey n (.const 0) i)

def hintFields (n : Nat) (hint : ProverHint F) : Vector F n :=
  (hint hintKey n)[0]?.getD default

def hintMessage (n : Nat) (hint : ProverHint F) : Spec.Message n :=
  (hintFields n hint).map ZMod.val

theorem privatePrograms_eval (env : Placed ProverEnvironment F) (i : Fin n) :
    (((privatePrograms n)[i]).eval env)[0] = (hintFields n env.env.hint)[i] := by
  simp only [privatePrograms, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [eval_ofFExpr_zero]
  rfl

theorem privatePrograms_honest (env : Placed ProverEnvironment F)
    (bytes : Spec.Bytes (hintMessage n env.env.hint)) :
    Semantics.Inputs.HonestBytes env (privatePrograms n).toList := by
  intro program member
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  have bound : i < n := by simpa using hi
  have eq' : (privatePrograms n)[i] = program := by simpa using eq
  rw [← eq']
  have value := privatePrograms_eval env ⟨i, bound⟩
  simp only [Fin.getElem_fin] at value
  rw [value]
  simpa only [hintMessage, Vector.getElem_map, Fin.getElem_fin] using bytes ⟨i, bound⟩

theorem honestMessage_eq (env : Placed ProverEnvironment F) :
    Body.honestMessage (privatePrograms n) env = hintMessage n env.env.hint := by
  apply Vector.ext
  intro i hi
  simp only [Body.honestMessage, hintMessage, Vector.getElem_map]
  have := privatePrograms_eval env ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  exact congrArg ZMod.val this

/-! ## The circuit, split at the public copies -/

private theorem circuit_bind_assoc {α β γ : Type} (first : Circuit F α)
    (next : α → Circuit F β) (last : β → Circuit F γ) :
    ((first >>= next) >>= last) = (first >>= fun value => next value >>= last) := by
  funext self
  change (_, (_ ++ _) ++ _, _) = (_, _ ++ (_ ++ _), _)
  simp only [List.append_assoc]

private theorem circuit_pure_bind {α β : Type} (value : α) (next : α → Circuit F β) :
    (pure value >>= next) = next value := rfl

private theorem finish_source (source : Circuit F (Array Cell)) :
    (do
      let outputs ← source
      for i in [:outputs.size] do constrainInstance outputs[i]! ⟨1⟩ i
      shaTables
      return outputs) = (do
      let outputs ← source
      Semantics.Preimage.finish outputs) := by
  unfold Semantics.Preimage.finish expose tables
  simp only [circuit_bind_assoc, circuit_pure_bind]

theorem preimage_source (input : Vector (WitgenIR F 1) n) :
    MultiBlock.WitnessCircuit.preimageCircuit input = (do
      let outputs ← MultiBlock.WitnessCircuit.synthesize input
      Semantics.Preimage.finish outputs) :=
  finish_source (MultiBlock.WitnessCircuit.synthesize input)

private theorem returnFirst_operations {α β : Type} (program : Circuit F (α × β))
    (self : RegionIndex) :
    (do let (value, _) ← program; pure value : Circuit F α).operations self =
      program.operations self := by
  change _ ++ [] = _
  exact List.append_nil _

theorem synthesize_operations (input : Vector (WitgenIR F 1) n) (self : RegionIndex) :
    (MultiBlock.WitnessCircuit.synthesize input).operations self =
      (MultiBlock.WitnessCircuit.body input []).operations self := by
  unfold MultiBlock.WitnessCircuit.synthesize
  exact returnFirst_operations (MultiBlock.WitnessCircuit.body input []) self

theorem synthesize_output (input : Vector (WitgenIR F 1) n) (self : RegionIndex) :
    (MultiBlock.WitnessCircuit.synthesize input).output self =
      ((MultiBlock.WitnessCircuit.body input []).output self).1 := by
  unfold MultiBlock.WitnessCircuit.synthesize
  rfl

theorem synthesize_next (input : Vector (WitgenIR F 1) n) (self : RegionIndex) :
    (MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self =
      (MultiBlock.WitnessCircuit.body input []).nextRegionIndex self := by
  unfold MultiBlock.WitnessCircuit.synthesize
  rfl

theorem synthesize_lawful (input : Vector (WitgenIR F 1) n) (self : RegionIndex) :
    (MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self =
      self + ((MultiBlock.WitnessCircuit.synthesize input).operations self).regionCount := by
  rw [synthesize_next, synthesize_operations]
  exact Body.body_lawful input [] self

private theorem bindFinish_output (program : Circuit F (Array Cell)) (self : RegionIndex) :
    (do let outputs ← program; Semantics.Preimage.finish outputs).output self =
      program.output self := rfl

theorem preimage_output (input : Vector (WitgenIR F 1) n) (self : RegionIndex) :
    (MultiBlock.WitnessCircuit.preimageCircuit input).output self =
      (MultiBlock.WitnessCircuit.synthesize input).output self := by
  rw [preimage_source]
  exact bindFinish_output (MultiBlock.WitnessCircuit.synthesize input) self

theorem preimage_constraints (input : Vector (WitgenIR F 1) n)
    (env : Placed Environment F) (self : RegionIndex) :
    Constraints env.place env.env
        ((MultiBlock.WitnessCircuit.preimageCircuit input).operations self) self ↔
      Constraints env.place env.env ((MultiBlock.WitnessCircuit.body input []).operations self) self ∧
      (∀ i, i < ((MultiBlock.WitnessCircuit.synthesize input).output self).size →
        ((MultiBlock.WitnessCircuit.synthesize input).output self)[i]!.eval env.place env.env =
          env.env.inst ⟨1⟩ i) ∧
      Constraints env.place env.env
        (tables.operations ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self))
        ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self) := by
  rw [preimage_source]
  change Constraints env.place env.env
    ((MultiBlock.WitnessCircuit.synthesize input).operations self ++
      (Semantics.Preimage.finish ((MultiBlock.WitnessCircuit.synthesize input).output self)).operations
        ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self)) self ↔ _
  rw [constraints_append, ← synthesize_lawful input self, finish_constraints, synthesize_operations]

theorem preimage_witnesses (input : Vector (WitgenIR F 1) n)
    (env : Placed ProverEnvironment F) (self : RegionIndex) :
    ExtendsWitnesses env.place env.env
        ((MultiBlock.WitnessCircuit.preimageCircuit input).operations self) self ↔
      ExtendsWitnesses env.place env.env
        ((MultiBlock.WitnessCircuit.body input []).operations self) self ∧
      ExtendsWitnesses env.place env.env
        (tables.operations ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self))
        ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self) := by
  rw [preimage_source]
  change ExtendsWitnesses env.place env.env
    ((MultiBlock.WitnessCircuit.synthesize input).operations self ++
      (Semantics.Preimage.finish ((MultiBlock.WitnessCircuit.synthesize input).output self)).operations
        ((MultiBlock.WitnessCircuit.synthesize input).nextRegionIndex self)) self ↔ _
  rw [extendsWitnesses_append, ← synthesize_lawful input self, finish_witnesses,
    synthesize_operations]

/-! ## Soundness and completeness -/

/-- The circuit with its `n` input recipes fixed to hint reads. -/
def circuit (n : Nat) : Circuit F (Array Cell) := MultiBlock.WitnessCircuit.preimageCircuit (privatePrograms n)

/-- The message the input regions hold. No hint is read. -/
def extractedMessage (n : Nat) (self : RegionIndex) (env : Placed Environment F) : Spec.Message n :=
  Body.extractedMessage (privatePrograms n) [] self env

private theorem public_of_output (outputs : Array Cell) (message : Spec.Message n)
    (env : Placed Environment F)
    (value : Digest.values env outputs = (Spec.digest message).toArray)
    (copies : ∀ i, i < outputs.size → outputs[i]!.eval env.place env.env = env.env.inst ⟨1⟩ i) :
    publicDigest env.env = Spec.digest message := by
  have size : outputs.size = 32 := by
    have := congrArg Array.size value
    simpa only [Digest.values, Array.size_map, Vector.size_toArray] using this
  apply Vector.ext
  intro i hi
  have inOutputs : i < outputs.size := by omega
  have valueAt := congrArg (fun xs : Array Nat => xs[i]!) value
  change (Digest.values env outputs)[i]! = (Spec.digest message).toArray[i]! at valueAt
  rw [getElem!_pos (Digest.values env outputs) i (by simpa [Digest.values] using inOutputs),
    getElem!_pos (Spec.digest message).toArray i (by simpa using hi)] at valueAt
  simp only [Digest.values, Array.getElem_map] at valueAt
  have copy := copies i inOutputs
  simp only [getElem!_pos outputs i inOutputs] at copy
  simpa only [publicDigest, Vector.getElem_ofFn, PrepareCircuit.cellValue, copy,
    Vector.getElem_toArray] using valueAt

private theorem copies_of_output (outputs : Array Cell) (message : Spec.Message n)
    (env : Placed Environment F) (value : Digest.values env outputs = (Spec.digest message).toArray)
    (claim : publicDigest env.env = Spec.digest message) :
    ∀ i, i < outputs.size → outputs[i]!.eval env.place env.env = env.env.inst ⟨1⟩ i := by
  have size : outputs.size = 32 := by
    have := congrArg Array.size value
    simpa only [Digest.values, Array.size_map, Vector.size_toArray] using this
  intro i hi
  have bound : i < 32 := by omega
  have valueAt := congrArg (fun xs : Array Nat => xs[i]!) value
  change (Digest.values env outputs)[i]! = (Spec.digest message).toArray[i]! at valueAt
  rw [getElem!_pos (Digest.values env outputs) i (by simpa [Digest.values] using hi),
    getElem!_pos (Spec.digest message).toArray i (by simpa using bound)] at valueAt
  simp only [Digest.values, Array.getElem_map] at valueAt
  have hp := congrArg (fun vector : Vector Nat 32 => vector[i]) claim
  simp only [publicDigest, Vector.getElem_ofFn] at hp
  apply ZMod.val_injective
  simpa only [getElem!_pos outputs i hi, PrepareCircuit.cellValue] using valueAt.trans hp.symm

/-- The circuit holds only if instance column 1 carries the SHA-256 of the bytes its input
regions hold, and its output cells carry that digest. -/
theorem sound (self : RegionIndex) (env : Placed Environment F) (capacity : Capacity env.env)
    (satisfied : Constraints env.place env.env ((circuit n).operations self) self) :
    Spec.Bytes (extractedMessage n self env) ∧
      publicDigest env.env = Spec.digest (extractedMessage n self env) ∧
      Digest.values env ((circuit n).output self) = (Spec.digest (extractedMessage n self env)).toArray := by
  have parts := (preimage_constraints (privatePrograms n) env self).mp satisfied
  obtain ⟨range, spread⟩ := tables_sound _ env capacity parts.2.2
  obtain ⟨bytes, value, _⟩ := Body.body_sound (privatePrograms n) [] self env range spread
    (Linear.cacheMeaning_nil env) parts.1
  have result : Digest.values env ((MultiBlock.WitnessCircuit.synthesize (privatePrograms n)).output self) =
      (Spec.digest (extractedMessage n self env)).toArray := by
    rw [synthesize_output]
    exact value
  refine ⟨bytes, public_of_output _ _ env result parts.2.1, ?_⟩
  change Digest.values env ((MultiBlock.WitnessCircuit.preimageCircuit (privatePrograms n)).output self) = _
  rw [preimage_output]
  exact result

/-- From the hint's byte message and its digest on instance column 1, the honest witness
satisfies the circuit and its output cells carry the digest. -/
theorem complete (self : RegionIndex) (env : Placed ProverEnvironment F)
    (capacity : Capacity env.env.toEnvironment)
    (bytes : Spec.Bytes (hintMessage n env.env.hint))
    (claim : publicDigest env.env.toEnvironment = Spec.digest (hintMessage n env.env.hint))
    (witnesses : ExtendsWitnesses env.place env.env ((circuit n).operations self) self) :
    Constraints env.place env.env.toEnvironment ((circuit n).operations self) self ∧
      Digest.values env.toEnvironment ((circuit n).output self) =
        (Spec.digest (hintMessage n env.env.hint)).toArray := by
  have parts := (preimage_witnesses (privatePrograms n) env self).mp witnesses
  have loaded := tables_complete _ env parts.2
  obtain ⟨range, spread⟩ := tables_sound _ env.toEnvironment capacity loaded
  obtain ⟨satisfied, value, _⟩ := Body.body_complete (privatePrograms n) env range spread
    (privatePrograms_honest env bytes) [] self (Linear.cacheMeaning_nil _) parts.1
  rw [honestMessage_eq] at value
  have result : Digest.values env.toEnvironment
      ((MultiBlock.WitnessCircuit.synthesize (privatePrograms n)).output self) =
      (Spec.digest (hintMessage n env.env.hint)).toArray := by
    rw [synthesize_output]
    exact value
  refine ⟨(preimage_constraints (privatePrograms n) env.toEnvironment self).mpr
    ⟨satisfied, copies_of_output _ _ _ result claim, loaded⟩, ?_⟩
  change Digest.values env.toEnvironment
    ((MultiBlock.WitnessCircuit.preimageCircuit (privatePrograms n)).output self) = _
  rw [preimage_output]
  exact result

/-- Under the honest witness the input regions hold the hint's message. Proved, not assumed. -/
theorem extractedMessage_honest (self : RegionIndex) (env : Placed ProverEnvironment F)
    (capacity : Capacity env.env.toEnvironment)
    (bytes : Spec.Bytes (hintMessage n env.env.hint))
    (witnesses : ExtendsWitnesses env.place env.env ((circuit n).operations self) self) :
    extractedMessage n self env.toEnvironment = hintMessage n env.env.hint := by
  have parts := (preimage_witnesses (privatePrograms n) env self).mp witnesses
  have loaded := tables_complete _ env parts.2
  have range := (tables_sound _ env.toEnvironment capacity loaded).1
  have before := parts.1
  rw [Body.source_body,
    WitnessBuild.bind_extendsWitnesses _ _ (Inputs.assignBytes_lawful (privatePrograms n))] at before
  obtain ⟨_, rep, _⟩ := Body.assignBytes_complete (privatePrograms n) env range
    (privatePrograms_honest env bytes) [] self (Linear.cacheMeaning_nil _) before.1
  exact (Body.inputRep_extract rep).trans (honestMessage_eq env)

/-- Byte `i` sits in region `self + i`, advice column 1, row 0. -/
theorem extractedMessage_cells (self : RegionIndex) (env : Placed Environment F) :
    extractedMessage n self env = Vector.ofFn fun i : Fin n =>
      ((AssignedCell.of (self + i.val) 0 (⟨1⟩ : Column .advice)).eval env.place env.env).val := by
  apply Vector.ext
  intro i hi
  simp only [extractedMessage, Body.extractedMessage, Body.extractMessage,
    Vector.getElem_mapFinRange, Vector.getElem_ofFn, PrepareCircuit.cellValue]
  rw [Inputs.assignBytes_cell (privatePrograms n) [] self ⟨i, hi⟩]

/-- A message as the hint; every other query returns no row. -/
def hintFor (message : Spec.Message n) : ProverHint F := fun key count =>
  if key = hintKey ∧ count = n then
    #[Vector.ofFn fun i => (message.toArray[i.val]! : F)] else #[]

theorem hintFor_message (message : Spec.Message n) (bytes : Spec.Bytes message) :
    hintMessage n (hintFor message) = message := by
  unfold hintMessage
  apply Vector.ext
  intro i hi
  have bound : message[i] < BLS12_381.scalarFieldSize :=
    (bytes ⟨i, hi⟩).trans (by norm_num [BLS12_381.scalarFieldSize])
  simp only [hintFields, hintFor, and_self, ↓reduceIte, Array.getElem?_eq_getElem,
    Array.size_singleton, Nat.zero_lt_succ, Array.getElem_singleton, Option.getD_some,
    Vector.getElem_map, Vector.getElem_ofFn, getElem!_pos message.toArray i (by simpa using hi),
    ZMod.val_natCast, Vector.getElem_toArray, Nat.mod_eq_of_lt bound]

end Midnight.SHA256.MultiBlock.Preimage
