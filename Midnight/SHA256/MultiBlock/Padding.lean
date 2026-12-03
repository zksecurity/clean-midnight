import Midnight.SHA256.MultiBlock.WitnessCircuit
import Midnight.SHA256.Semantics.Padding

/-! Rust's padding at any length: the input cells, `0x80`, the zero bytes and the big-endian bit
length, all constants through the shared cache. -/
namespace Midnight.SHA256.MultiBlock.Padding
open Halo2 hiding Cell
open Midnight.SHA256 Semantics Semantics.Linear Semantics.Block Semantics.Padding

abbrev Cell := WitnessCircuit.Cell

def paddedFields (bytes : Array F) : Array F :=
  bytes.push 128 ++ Array.replicate (MultiBlock.WitnessCircuit.zeroCount (8 * bytes.size)) 0 ++
    (MultiBlock.WitnessCircuit.lengthBytes (8 * bytes.size)).map fun n : Nat => (n : F)

def sourcePad (bytes : Array Cell) : WitnessCircuit.Build (Array Cell) := do
  let one ← WitnessCircuit.constant 128
  let zero ← WitnessCircuit.constant 0
  constantLoop (MultiBlock.WitnessCircuit.lengthBytes (8 * bytes.size)).toList
    (bytes.push one ++ Array.replicate (MultiBlock.WitnessCircuit.zeroCount (8 * bytes.size)) zero)

theorem source_pad (bytes : Array Cell) :
    MultiBlock.WitnessCircuit.pad bytes = sourcePad bytes := by
  unfold MultiBlock.WitnessCircuit.pad sourcePad constantLoop appendConstant
  simp only [WitnessBuild.bind_assoc, WitnessBuild.pure_bind, WitnessBuild.bind_pure,
    Array.forIn_toList]

attribute [local irreducible] MultiBlock.WitnessCircuit.pad constantLoop WitnessCircuit.constant

theorem pad_lawful (bytes : Array Cell) :
    WitnessBuild.Lawful (MultiBlock.WitnessCircuit.pad bytes) := by
  rw [source_pad]
  exact WitnessBuild.lawful_bind (constant_lawful 128) (fun _ =>
    WitnessBuild.lawful_bind (constant_lawful 0) (fun _ => constantLoop_lawful _ _))

theorem pad_sound (bytes : Array Cell) (cache : Cache) (self : RegionIndex)
    (env : Placed Environment F) (hcache : CacheMeaning env cache)
    (hc : Constraints env.place env.env
      (((MultiBlock.WitnessCircuit.pad bytes).run cache).operations self) self) :
    let output := ((MultiBlock.WitnessCircuit.pad bytes).run cache).output self
    readArray env output.1 = paddedFields (readArray env bytes) ∧ CacheMeaning env output.2 := by
  rw [source_pad] at hc ⊢
  unfold sourcePad StateT.run at hc ⊢
  rw [WitnessBuild.bind_constraints _ _ (constant_lawful _) _ _ _ _] at hc
  have h1 := constant_sound 128 cache self env hcache hc.1
  have hc2 := hc.2
  rw [WitnessBuild.bind_constraints _ _ (constant_lawful _) _ _ _ _] at hc2
  have h2 := constant_sound 0 _ _ env h1.2 hc2.1
  have h3 := constantLoop_sound _ _ _ _ env h2.2 hc2.2
  simp only [WitnessBuild.bind_output]
  refine ⟨h3.1.trans ?_, h3.2⟩
  simp only [readArray, Array.map_append, Array.map_push, Array.map_replicate, Block.read,
    paddedFields, Array.size_map]
  dsimp only [StateT.run] at h1 h2
  rw [h1.1, h2.1]
  norm_num

theorem pad_complete (bytes : Array Cell) (cache : Cache) (self : RegionIndex)
    (env : Placed ProverEnvironment F) (hcache : CacheMeaning env.toEnvironment cache)
    (hw : ExtendsWitnesses env.place env.env
      (((MultiBlock.WitnessCircuit.pad bytes).run cache).operations self) self) :
    Constraints env.place env.env.toEnvironment
      (((MultiBlock.WitnessCircuit.pad bytes).run cache).operations self) self ∧
    (let output := ((MultiBlock.WitnessCircuit.pad bytes).run cache).output self
     readArray env.toEnvironment output.1 = paddedFields (readArray env.toEnvironment bytes) ∧
       CacheMeaning env.toEnvironment output.2) := by
  have hc : Constraints env.place env.env.toEnvironment
      (((MultiBlock.WitnessCircuit.pad bytes).run cache).operations self) self := by
    rw [source_pad] at hw ⊢
    unfold sourcePad StateT.run at hw ⊢
    rw [WitnessBuild.bind_extendsWitnesses _ _ (constant_lawful _) _ _ _ _] at hw
    rw [WitnessBuild.bind_constraints _ _ (constant_lawful _) _ _ _ _]
    have h1 := constant_complete 128 cache self env hcache hw.1
    refine ⟨h1.1, ?_⟩
    have hw2 := hw.2
    rw [WitnessBuild.bind_extendsWitnesses _ _ (constant_lawful _) _ _ _ _] at hw2
    rw [WitnessBuild.bind_constraints _ _ (constant_lawful _) _ _ _ _]
    have h2 := constant_complete 0 _ _ env h1.2.2 hw2.1
    exact ⟨h2.1, (constantLoop_complete _ _ _ _ env h2.2.2 hw2.2).1⟩
  exact ⟨hc, pad_sound bytes cache self env.toEnvironment hcache hc⟩

end Midnight.SHA256.MultiBlock.Padding
