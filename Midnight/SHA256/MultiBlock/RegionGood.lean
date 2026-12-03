import Midnight.SHA256.MultiBlock.Preimage
import Midnight.SHA256.Admission.Activation

/-! Admission's region facts for the 134-byte circuit, by composition over the gadgets : every
region's selector activations are closed (each enable emits all its gates and lookups), lookups are
enabled by their master selector only, and no region has a deferred constant or an instance copy.
All four hold of `enable` and of single assignments and copies, and survive concatenation. -/
namespace Midnight.SHA256.MultiBlock.RegionGood
open Halo2 Chips.OperationsLawful

def LookupShape : RegionOperation F → Prop
  | .enableLookup lookup enabled _ => enabled = [lookup.masterSelector.toSelector]
  | _ => True

def Plain : RegionOperation F → Prop
  | .constrainConstant _ _ | .constrainInstance _ _ _ => False
  | _ => True

def Good (body : RegionOperations F) : Prop :=
  ActivationClosed cleanGates cleanLookups body ∧ body.Forall LookupShape ∧ body.Forall Plain

theorem localActivations_append (left right : RegionOperations F) :
    localActivations (left ++ right) = localActivations left ++ localActivations right := by
  simp [localActivations, Halo2.activations, List.flatMap_append]

theorem closed_append {left right : RegionOperations F}
    (hl : ActivationClosed cleanGates cleanLookups left)
    (hr : ActivationClosed cleanGates cleanLookups right) :
    ActivationClosed cleanGates cleanLookups (left ++ right) := by
  apply List.forall_iff_forall_mem.mpr
  intro active member
  rw [localActivations_append, List.mem_append] at member
  rcases member with member | member
  · have closed := List.forall_iff_forall_mem.mp hl active member
    exact ⟨closed.1.imp fun gate hgate hn hs => List.mem_append_left right (hgate hn hs),
      closed.2.imp fun lookup hlookup hs => by
        obtain ⟨enabled, member⟩ := hlookup hs
        exact ⟨enabled, List.mem_append_left right member⟩⟩
  · have closed := List.forall_iff_forall_mem.mp hr active member
    exact ⟨closed.1.imp fun gate hgate hn hs => List.mem_append_right left (hgate hn hs),
      closed.2.imp fun lookup hlookup hs => by
        obtain ⟨enabled, member⟩ := hlookup hs
        exact ⟨enabled, List.mem_append_right left member⟩⟩

theorem good_nil : Good ([] : RegionOperations F) :=
  ⟨by simp [ActivationClosed, localActivations, Halo2.activations], trivial, trivial⟩

theorem good_append {left right : RegionOperations F} (hl : Good left) (hr : Good right) :
    Good (left ++ right) :=
  ⟨closed_append hl.1 hr.1, List.forall_append.mpr ⟨hl.2.1, hr.2.1⟩,
    List.forall_append.mpr ⟨hl.2.2, hr.2.2⟩⟩

theorem good_single {op : RegionOperation F} (inactive : ∀ s r, ¬ op.ActivatesSelectorAt s r)
    (shape : LookupShape op) (plain : Plain op) : Good [op] := by
  refine ⟨?_, by simpa [List.Forall] using shape, by simpa [List.Forall] using plain⟩
  apply List.forall_iff_forall_mem.mpr
  rintro ⟨s, r⟩ member
  obtain ⟨_, _, operation, _, region, opMember, enabled, _⟩ :=
    (mem_activations_iff [0] [(0, [op])] s r).mp member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp region)
  obtain rfl := List.mem_singleton.mp opMember
  exact (inactive _ _ enabled).elim

theorem good_activation (s r : Nat) : Good (SHA256.activation s r) := by
  refine ⟨Admission.activation_closed s r, ?_, ?_⟩
  · apply List.forall_iff_forall_mem.mpr
    intro op member
    simp only [SHA256.activation, List.mem_append, List.mem_map, List.mem_filter] at member
    rcases member with ⟨_, _, rfl⟩ | ⟨lookup, ⟨_, hs⟩, rfl⟩
    · trivial
    · have same : lookup.masterSelector.index = s := beq_iff_eq.mp hs
      show [(⟨s, false⟩ : Selector)] = [lookup.masterSelector.toSelector]
      simp [ComplexSelector.toSelector, same]
  · apply List.forall_iff_forall_mem.mpr
    intro op member
    simp only [SHA256.activation, List.mem_append, List.mem_map, List.mem_filter] at member
    rcases member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

/-! ## Region bodies -/

def RGood {α : Type} (x : RegionCircuit F α) : Prop := ∀ self, Good (x.operations self)

theorem RGood.bind {α β : Type} {x : RegionCircuit F α} {f : α → RegionCircuit F β}
    (hx : RGood x) (hf : ∀ a, RGood (f a)) : RGood (x >>= f) :=
  fun self => good_append (hx self) (hf _ self)

theorem RGood.pure {α : Type} (a : α) : RGood (Pure.pure a : RegionCircuit F α) := fun _ => good_nil

theorem RGood.forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → RegionCircuit F (ForInStep β)) (h : ∀ x acc, RGood (step x acc)) :
    RGood (forIn xs init step) := by
  induction xs generalizing init with
  | nil => exact RGood.pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine RGood.bind (h x init) fun res => ?_
    cases res with
    | done b => exact RGood.pure b
    | yield b => exact ih b

theorem RGood.forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → RegionCircuit F (ForInStep β)) (h : ∀ x acc, RGood (step x acc)) :
    RGood (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact RGood.forIn_list _ _ _ h

theorem RGood.forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : Nat → β → RegionCircuit F (ForInStep β)) (h : ∀ x acc, RGood (step x acc)) :
    RGood (forIn r init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact RGood.forIn_list _ _ _ h

theorem RGood.enable (s r : Nat) : RGood (WitnessCircuit.enable s r) := fun _ => good_activation s r

theorem RGood.assignAdvice (c : Column .advice) (r : Nat) (p : WitgenIR F 1) :
    RGood (Halo2.assignAdvice c r p) :=
  fun _ => good_single (fun _ _ h => h) trivial trivial

theorem RGood.assignFixed (c : Column .fixed) (r : Nat) (v : F) :
    RGood (Halo2.assignFixed c r v) :=
  fun _ => good_single (fun _ _ h => h) trivial trivial

theorem RGood.constrainEqual (a b : AssignedCell F) : RGood (Halo2.constrainEqual a b) :=
  fun _ => good_single (fun _ _ h => h) trivial trivial

macro "rgood_step" : tactic => `(tactic| first | with_reducible exact RGood.pure _ | with_reducible exact RGood.enable _ _ | with_reducible exact RGood.assignAdvice _ _ _ | with_reducible exact RGood.assignFixed _ _ _ | with_reducible exact RGood.constrainEqual _ _ | apply RGood.forIn_list | apply RGood.forIn_array | apply RGood.forIn_range | with_reducible apply RGood.bind | (dsimp (config := { proj := false, iota := false }) only) | (split) | (intro))

syntax "rgood" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| rgood) => `(tactic| repeat rgood_step)
  | `(tactic| rgood [$ts,*]) => do
    let mut step ← `(tactic| rgood_step)
    for t in ts.getElems do
      step ← `(tactic| first | (focus (with_reducible apply $t; done)) | $step:tactic)
    `(tactic| repeat $step:tactic)

theorem custom (coeffs : Array F) (next : F) (row : Nat) :
    RGood (WitnessCircuit.custom coeffs next row) := by
  unfold WitnessCircuit.custom; rgood

theorem linearAux (terms : Array (F × FExpr F)) (initial : FExpr F) (cols : Nat) :
    RGood (WitnessCircuit.linearAux terms initial cols) := by
  unfold WitnessCircuit.linearAux; rgood [custom]

theorem sa (index row : Nat) (v : U64Expr F) : RGood (WitnessCircuit.sa index row v) := by
  unfold WitnessCircuit.sa; rgood

theorem copyAdvice (source : AssignedCell F) (column : Column .advice) (row : Nat) :
    RGood (Halo2.copyAdvice source column row) := fun self =>
  good_append (left := [RegionOperation.assignAdvice _ _ _])
    (right := [RegionOperation.constrainEqual _ _])
    (good_single (fun _ _ h => h) trivial trivial) (good_single (fun _ _ h => h) trivial trivial)

theorem scopy (source : AssignedCell F) (index row : Nat) :
    RGood (WitnessCircuit.scopy source index row) := by
  unfold WitnessCircuit.scopy; exact copyAdvice _ _ _

theorem plainAndSpread (width offset index : Nat) (v : U64Expr F) :
    RGood (WitnessCircuit.plainAndSpread width offset index v) := by
  unfold WitnessCircuit.plainAndSpread; rgood [sa]

theorem addMod (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RGood (WitnessCircuit.addMod summands zero) := by
  unfold WitnessCircuit.addMod; rgood [sa, scopy, plainAndSpread]

theorem prepareRegion (selector : Nat) (widths : Array Nat) (summands : Array WitnessCircuit.Cell)
    (zero : WitnessCircuit.Cell) :
    RGood (WitnessCircuit.prepareRegion selector widths summands zero) := by
  unfold WitnessCircuit.prepareRegion; rgood [sa, addMod, plainAndSpread]

theorem prepareMessageRegion (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RGood (WitnessCircuit.prepareMessageRegion summands zero) := by
  unfold WitnessCircuit.prepareMessageRegion; rgood [sa, addMod, plainAndSpread]

theorem spread111110 (odd : Bool) (offset : Nat) (v : U64Expr F) :
    RGood (WitnessCircuit.spread111110 odd offset v) := by
  unfold WitnessCircuit.spread111110; rgood [sa, plainAndSpread]

theorem wordToBytesRegion (word : WitnessCircuit.Cell) :
    RGood (WitnessCircuit.wordToBytesRegion word) := by
  unfold WitnessCircuit.wordToBytesRegion; rgood [linearAux]

/-! ## Builds -/

def OpGood : Operation F → Prop
  | .region _ body => Good body
  | _ => True

def BGood {α : Type} (x : WitnessCircuit.Build α) : Prop :=
  ∀ cache self, ((x.run cache).operations self).Forall OpGood

theorem BGood.bind {α β : Type} {x : WitnessCircuit.Build α} {f : α → WitnessCircuit.Build β} (hx : BGood x)
    (hf : ∀ a, BGood (f a)) : BGood (x >>= f) := by
  intro cache self
  change (((x.run cache) >>= fun p => (f p.1).run p.2).operations self).Forall OpGood
  rw [Circuit.operations_bind, List.forall_append]
  exact ⟨hx cache self, hf _ _ _⟩

theorem BGood.pure {α : Type} (a : α) : BGood (Pure.pure a : WitnessCircuit.Build α) := fun _ _ => trivial

theorem BGood.get : BGood (get : WitnessCircuit.Build WitnessCircuit.Cache) := fun _ _ => trivial

theorem BGood.modify (g : WitnessCircuit.Cache → WitnessCircuit.Cache) :
    BGood (modify g : WitnessCircuit.Build PUnit) := fun _ _ => trivial

theorem BGood.region {α : Type} (name : String) {body : WitnessCircuit.Region α}
    (h : RGood body) : BGood (WitnessCircuit.region name body) :=
  fun _ self => (h self : Good _)

theorem BGood.forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → WitnessCircuit.Build (ForInStep β)) (h : ∀ x acc, BGood (step x acc)) :
    BGood (forIn xs init step) := by
  induction xs generalizing init with
  | nil => exact BGood.pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine BGood.bind (h x init) fun res => ?_
    cases res with
    | done b => exact BGood.pure b
    | yield b => exact ih b

theorem BGood.forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → WitnessCircuit.Build (ForInStep β)) (h : ∀ x acc, BGood (step x acc)) :
    BGood (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact BGood.forIn_list _ _ _ h

theorem BGood.forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : Nat → β → WitnessCircuit.Build (ForInStep β)) (h : ∀ x acc, BGood (step x acc)) :
    BGood (forIn r init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact BGood.forIn_list _ _ _ h

macro "bgood_step" : tactic => `(tactic| first | with_reducible exact BGood.pure _ | with_reducible exact BGood.get | with_reducible exact BGood.modify _ | with_reducible apply BGood.region | apply BGood.forIn_list | apply BGood.forIn_array | apply BGood.forIn_range | with_reducible apply BGood.bind | with_reducible exact RGood.pure _ | with_reducible exact RGood.enable _ _ | with_reducible exact RGood.assignAdvice _ _ _ | with_reducible exact RGood.assignFixed _ _ _ | with_reducible exact RGood.constrainEqual _ _ | apply RGood.forIn_list | apply RGood.forIn_array | apply RGood.forIn_range | with_reducible apply RGood.bind | (dsimp (config := { proj := false, iota := false }) only) | (split) | (intro))

syntax "bgood" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| bgood) => `(tactic| repeat bgood_step)
  | `(tactic| bgood [$ts,*]) => do
    let mut step ← `(tactic| bgood_step)
    for t in ts.getElems do
      step ← `(tactic| first | (focus (with_reducible apply $t; done)) | $step:tactic)
    `(tactic| repeat $step:tactic)

theorem constant (n : Nat) : BGood (WitnessCircuit.constant n) := by
  unfold WitnessCircuit.constant
  bgood

theorem constantPair (n : Nat) : BGood (WitnessCircuit.constantPair n) := by
  unfold WitnessCircuit.constantPair; bgood [constant]

theorem constantWord (n : Nat) (widths : Array Nat) : BGood (WitnessCircuit.constantWord n widths) := by
  unfold WitnessCircuit.constantWord; bgood [constant, constantPair]

theorem linearCombination (input : Array (F × WitnessCircuit.Cell)) :
    BGood (WitnessCircuit.linearCombination input) := by
  unfold WitnessCircuit.linearCombination
  bgood [constant, linearAux]

theorem prepare (name : String) (selector : Nat) (widths : Array Nat)
    (summands : Array WitnessCircuit.Cell) :
    BGood (WitnessCircuit.prepare name selector widths summands) := by
  unfold WitnessCircuit.prepare; bgood [constant, prepareRegion]

theorem prepareMessage (summands : Array WitnessCircuit.Cell) :
    BGood (WitnessCircuit.prepareMessage summands) := by
  unfold WitnessCircuit.prepareMessage; bgood [constant, prepareMessageRegion]

theorem sigma {n : Nat} (name : String) (selector : Nat) (word : WitnessCircuit.Word)
    (targets : Vector (Nat × Nat) n) (recipe : Witness.Recipe n) :
    BGood (WitnessCircuit.sigma name selector word targets recipe) := by
  unfold WitnessCircuit.sigma; bgood [scopy, spread111110]

theorem messageSchedule (block : Array WitnessCircuit.Cell) :
    BGood (WitnessCircuit.messageSchedule block) := by
  unfold WitnessCircuit.messageSchedule WitnessCircuit.sigma0 WitnessCircuit.sigma1
  bgood [prepareMessage, sigma]

theorem prepareA (summands : Array WitnessCircuit.Cell) : BGood (WitnessCircuit.prepareA summands) := by
  unfold WitnessCircuit.prepareA; exact prepare _ _ _ _

theorem prepareE (summands : Array WitnessCircuit.Cell) : BGood (WitnessCircuit.prepareE summands) := by
  unfold WitnessCircuit.prepareE; exact prepare _ _ _ _

theorem majority (a b c : WitnessCircuit.Cell) : BGood (WitnessCircuit.majority a b c) := by
  unfold WitnessCircuit.majority
  apply BGood.region
  rgood [scopy, spread111110]

theorem choice (e f g : WitnessCircuit.Cell) : BGood (WitnessCircuit.choice e f g) := by
  unfold WitnessCircuit.choice
  apply BGood.bind (constant _)
  intro mask
  apply BGood.region
  rgood [scopy, sa, spread111110]

theorem compressionRound (state : WitnessCircuit.Compression) (k : Nat) (w : WitnessCircuit.Cell) :
    BGood (WitnessCircuit.compressionRound state k w) := by
  unfold WitnessCircuit.compressionRound WitnessCircuit.bigSigma0 WitnessCircuit.bigSigma1
  bgood [constant, prepareA, prepareE, sigma, majority, choice]

set_option maxHeartbeats 2000000 in
theorem compress (state : WitnessCircuit.Compression) (block : Array WitnessCircuit.Cell) :
    BGood (MultiBlock.WitnessCircuit.compress state block) := by
  unfold MultiBlock.WitnessCircuit.compress
  refine BGood.bind (messageSchedule block) fun words => ?_
  refine BGood.bind (BGood.forIn_range _ _ _ fun i cur => ?_) fun final => ?_
  · exact BGood.bind (compressionRound _ _ _) fun _ => BGood.pure _
  · unfold MultiBlock.WitnessCircuit.addStatesFull
    refine BGood.bind (prepareA _) fun _ => BGood.bind (prepareA _) fun _ =>
      BGood.bind (prepareA _) fun _ => BGood.bind (prepareA _) fun _ =>
      BGood.bind (prepareE _) fun _ => BGood.bind (prepareE _) fun _ =>
      BGood.bind (prepareE _) fun _ => BGood.bind (prepareE _) fun _ => BGood.pure _

theorem wordToBytes (word : WitnessCircuit.Cell) : BGood (WitnessCircuit.wordToBytes word) := by
  unfold WitnessCircuit.wordToBytes; bgood [wordToBytesRegion]

theorem serialize (digest : Array WitnessCircuit.Cell) :
    BGood (SHA256.Semantics.Digest.serialize digest) := by
  rw [SHA256.Semantics.Digest.source_loop]
  unfold SHA256.Semantics.Digest.loop SHA256.Semantics.Digest.appendBytes
  bgood [wordToBytes]

theorem assignBytes {n : Nat} (input : Vector (WitgenIR F 1) n) :
    BGood (MultiBlock.WitnessCircuit.assignBytes input) := by
  unfold MultiBlock.WitnessCircuit.assignBytes; bgood

theorem pad (bytes : Array WitnessCircuit.Cell) : BGood (MultiBlock.WitnessCircuit.pad bytes) := by
  unfold MultiBlock.WitnessCircuit.pad
  refine BGood.bind (constant _) fun _ => ?_
  refine BGood.bind (constant _) fun _ => ?_
  refine BGood.bind (BGood.forIn_array _ _ _ fun _ _ => ?_) fun _ => ?_
  · refine BGood.bind (constant _) fun _ => ?_
    exact BGood.pure _
  · exact BGood.pure _

theorem blockFromBytes (bytes : Array WitnessCircuit.Cell) :
    BGood (WitnessCircuit.blockFromBytes bytes) := by
  unfold WitnessCircuit.blockFromBytes
  refine BGood.bind (BGood.forIn_range _ _ _ fun _ _ => ?_) fun _ => ?_
  · refine BGood.bind (linearCombination _) fun _ => ?_
    exact BGood.pure _
  · exact BGood.pure _

attribute [local irreducible] BGood WitnessCircuit.constant WitnessCircuit.constantPair
  WitnessCircuit.constantWord WitnessCircuit.linearCombination WitnessCircuit.blockFromBytes
  MultiBlock.WitnessCircuit.compress MultiBlock.WitnessCircuit.pad
  MultiBlock.WitnessCircuit.assignBytes SHA256.Semantics.Digest.serialize in
theorem initialState : BGood WitnessCircuit.initialState := by
  unfold WitnessCircuit.initialState
  refine BGood.bind (constantWord _ _) fun _ => ?_
  refine BGood.bind (constantPair _) fun _ => ?_
  refine BGood.bind (constantPair _) fun _ => ?_
  refine BGood.bind (constant _) fun _ => ?_
  refine BGood.bind (constantWord _ _) fun _ => ?_
  refine BGood.bind (constantPair _) fun _ => ?_
  refine BGood.bind (constantPair _) fun _ => ?_
  refine BGood.bind (constant _) fun _ => ?_
  exact BGood.pure _

attribute [local irreducible] BGood WitnessCircuit.constant WitnessCircuit.constantPair
  WitnessCircuit.constantWord WitnessCircuit.linearCombination WitnessCircuit.blockFromBytes
  MultiBlock.WitnessCircuit.compress MultiBlock.WitnessCircuit.pad
  MultiBlock.WitnessCircuit.assignBytes SHA256.Semantics.Digest.serialize in
theorem body {n : Nat} (input : Vector (WitgenIR F 1) n) : BGood (MultiBlock.WitnessCircuit.body input) := by
  rw [MultiBlock.Body.source_body]
  refine BGood.bind (assignBytes input) fun bytes => ?_
  unfold MultiBlock.Body.suffix
  refine BGood.bind initialState fun init => ?_
  refine BGood.bind (pad bytes) fun padded => ?_
  refine BGood.bind ?_ fun final => serialize _
  unfold MultiBlock.Body.blocks
  refine BGood.forIn_list _ _ _ fun b state => ?_
  refine BGood.bind ?_ fun _ => BGood.pure _
  unfold MultiBlock.Body.step
  refine BGood.bind (blockFromBytes _) fun block => ?_
  exact compress _ _

attribute [local irreducible] MultiBlock.WitnessCircuit.body in
/-- Every region of the synthesis is good, at any length and offset. -/
theorem synthesize_good (n : Nat) (self : RegionIndex) :
    ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).operations
      self).Forall OpGood := by
  rw [MultiBlock.Preimage.synthesize_operations]
  exact body (MultiBlock.Preimage.privatePrograms n) [] self

end Midnight.SHA256.MultiBlock.RegionGood
