import Midnight.SHA256.Semantics.Preimage
import Midnight.SHA256.MultiBlock.Preimage
import Clean.Halo2.Operations.Consumption

/-! Compositional witness-read provenance (`Operations.AssignedFrom RegionOperation.Consumes`) for
Every advice expression in the SHA-256 circuit is structured `WitgenIR` (`.ofFExpr`), so its
syntactic read support (`Witgen.fieldReads`) certifies `WitnessFunctionSupport` via
`witnessFunctionSupport_ofFExpr` without reducing the 690-region trace. -/
namespace Midnight.SHA256.Semantics.Consumption
open Halo2
open WitnessCircuit (Region Build Cache PlainSpread Word Compression plainState region
  constant constantPair constantWord initialState linearCombination assignBytes pad
  blockFromBytes plainAndSpread addMod prepareRegion prepare prepareMessageRegion
  prepareMessage spread111110 sigma sigma0 sigma1 bigSigma0 bigSigma1 messageSchedule
  majority choice compressionRound addStates wordToBytesRegion wordToBytes body
  sa scopy custom enable)

/-! ## Expression-level read support -/

def FExprSupported (available : List Cell) (e : FExpr F) : Prop :=
  ∀ c ∈ Witgen.fieldReads e, c.cell ∈ available

def U64Supported (available : List Cell) (e : U64Expr F) : Prop :=
  ∀ c ∈ Witgen.u64Reads e, c.cell ∈ available

private theorem fExprSupported_mono {e : FExpr F} {a b : List Cell} (hsub : ∀ c ∈ a, c ∈ b)
    (h : FExprSupported a e) : FExprSupported b e :=
  fun c hc => hsub _ (h c hc)

private theorem u64Supported_mono {e : U64Expr F} {a b : List Cell} (hsub : ∀ c ∈ a, c ∈ b)
    (h : U64Supported a e) : U64Supported b e :=
  fun c hc => hsub _ (h c hc)

private theorem fExprSupported_const (a : List Cell) (v : F) :
    FExprSupported a (.const v) := by
  intro c hc; cases hc

private theorem fExprSupported_expr {a : List Cell} {cell : AssignedCell F}
    (h : cell.cell ∈ a) : FExprSupported a (.expr cell) := by
  intro c hc
  simp only [Witgen.fieldReads, List.mem_singleton] at hc
  exact hc ▸ h

private theorem fExprSupported_add {a : List Cell} {l r : FExpr F}
    (hl : FExprSupported a l) (hr : FExprSupported a r) : FExprSupported a (l + r) := by
  intro c hc
  change c ∈ Witgen.fieldReads (.add l r) at hc
  simp only [Witgen.fieldReads, List.mem_append] at hc
  exact hc.elim (hl c) (hr c)

private theorem fExprSupported_mul {a : List Cell} {l r : FExpr F}
    (hl : FExprSupported a l) (hr : FExprSupported a r) : FExprSupported a (l * r) := by
  intro c hc
  change c ∈ Witgen.fieldReads (.mul l r) at hc
  simp only [Witgen.fieldReads, List.mem_append] at hc
  exact hc.elim (hl c) (hr c)

private theorem fExprSupported_sub {a : List Cell} {l r : FExpr F}
    (hl : FExprSupported a l) (hr : FExprSupported a r) : FExprSupported a (l - r) :=
  fExprSupported_add hl (fExprSupported_mul (fExprSupported_const a (-1)) hr)

private theorem fExprSupported_ofU64 {a : List Cell} {v : U64Expr F}
    (h : U64Supported a v) : FExprSupported a (.ofU64 v) := h

private theorem u64Supported_const (a : List Cell) (v : UInt64) :
    U64Supported a (.const v) := by
  intro c hc; cases hc

private theorem u64Supported_readNat {a : List Cell} {cell : AssignedCell F}
    (h : cell.cell ∈ a) : U64Supported a (WitnessIR.readNat cell) := by
  intro c hc
  simp only [WitnessIR.readNat, Witgen.u64Reads, Witgen.fieldReads, List.mem_singleton] at hc
  exact hc ▸ h

private theorem u64Supported_add {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.add l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_mul {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.mul l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_div {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.div l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_mod {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.mod l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_land {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.land l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_lor {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.lor l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_lxor {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.lxor l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_shiftL {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.shiftL l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_shiftR {a : List Cell} {l r : U64Expr F}
    (hl : U64Supported a l) (hr : U64Supported a r) : U64Supported a (.shiftR l r) := by
  intro c hc; simp only [Witgen.u64Reads, List.mem_append] at hc; exact hc.elim (hl c) (hr c)

private theorem u64Supported_spread32 {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) : U64Supported a (WitnessIR.spread32 v) := by
  unfold WitnessIR.spread32
  suffices ∀ (xs : List Nat) (acc : U64Expr F), U64Supported a acc →
      U64Supported a (xs.foldl (fun acc i =>
        .lor acc (.shiftL (.land (.shiftR v (.const (UInt64.ofNat i))) (.const 1))
          (.const (UInt64.ofNat (2 * i))))) acc) from
    this (List.range 32) (.const 0) (u64Supported_const a 0)
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons x rest ih =>
    intro acc hacc
    exact ih _ (u64Supported_lor hacc (u64Supported_shiftL
      (u64Supported_land (u64Supported_shiftR hv (u64Supported_const a _)) (u64Supported_const a 1))
      (u64Supported_const a _)))

private theorem u64Supported_compactEven {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) : U64Supported a (WitnessIR.compactEven v) := by
  have step : ∀ {x : U64Expr F} (s m : UInt64), U64Supported a x →
      U64Supported a (.land (.lor x (.shiftR x (.const s))) (.const m)) := fun s m hx =>
    u64Supported_land (u64Supported_lor hx (u64Supported_shiftR hx (u64Supported_const a s)))
      (u64Supported_const a m)
  unfold WitnessIR.compactEven
  exact step _ _ (step _ _ (step _ _ (step _ _ (step _ _
    (u64Supported_land hv (u64Supported_const a _))))))

private theorem u64Supported_evenBits {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) : U64Supported a (WitnessIR.evenBits v) :=
  u64Supported_compactEven hv

private theorem u64Supported_oddBits {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) : U64Supported a (WitnessIR.oddBits v) :=
  u64Supported_compactEven (u64Supported_shiftR hv (u64Supported_const a 1))

private theorem u64Supported_negateSpread {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) : U64Supported a (WitnessIR.negateSpread v) :=
  u64Supported_lxor hv (u64Supported_const a _)

private theorem u64Supported_limb {a : List Cell} {v : U64Expr F}
    (hv : U64Supported a v) (slice : Witness.Slice) :
    U64Supported a (WitnessIR.limb v slice) :=
  u64Supported_mod (u64Supported_shiftR hv (u64Supported_const a _)) (u64Supported_const a _)

private theorem u64Supported_limbs_getElem {n : Nat} {a : List Cell}
    (layout : Vector Witness.Slice n) {v : U64Expr F} (hv : U64Supported a v)
    (i : Nat) (hi : i < n) : U64Supported a (WitnessIR.limbs layout v)[i] := by
  simp only [WitnessIR.limbs, Vector.getElem_map]
  exact u64Supported_limb hv layout[i]

private theorem u64Supported_limbs_getElem! {n : Nat} {a : List Cell}
    (layout : Vector Witness.Slice n) {v : U64Expr F} (hv : U64Supported a v) (i : Nat) :
    U64Supported a (WitnessIR.limbs layout v)[i]! := by
  by_cases hi : i < n
  · rw [getElem!_pos _ i hi]
    exact u64Supported_limbs_getElem layout hv i hi
  · rw [getElem!_neg _ i hi]
    exact u64Supported_const a 0

private theorem u64Supported_weighted {n : Nat} {a : List Cell}
    (recipe : Witness.Recipe n) {vs : Vector (U64Expr F) n}
    (hvs : ∀ i : Fin n, U64Supported a vs[i]) :
    U64Supported a (WitnessIR.weighted recipe vs) := by
  induction recipe with
  | nil => exact u64Supported_const a 0
  | cons term rest ih =>
    rcases term with ⟨exponent, index⟩
    exact u64Supported_add (u64Supported_mul (u64Supported_const a _) (hvs index)) ih

private theorem u64Supported_sum {a : List Cell} {vs : List (U64Expr F)}
    (hvs : ∀ v ∈ vs, U64Supported a v) : U64Supported a (WitnessIR.sum vs) := by
  induction vs with
  | nil => exact u64Supported_const a 0
  | cons v rest ih =>
    exact u64Supported_add (hvs v List.mem_cons_self)
      (ih fun w hw => hvs w (List.mem_cons_of_mem _ hw))

private theorem u64Supported_sum32 {a : List Cell} {vs : List (U64Expr F)}
    (hvs : ∀ v ∈ vs, U64Supported a v) : U64Supported a (WitnessIR.sum32 vs) :=
  u64Supported_mod (u64Supported_sum hvs) (u64Supported_const a _)

private theorem u64Supported_carry32 {a : List Cell} {vs : List (U64Expr F)}
    (hvs : ∀ v ∈ vs, U64Supported a v) : U64Supported a (WitnessIR.carry32 vs) :=
  u64Supported_div (u64Supported_sum hvs) (u64Supported_const a _)

/-! ## Region-level compositional read provenance -/

private theorem consumesReads_ofFExpr {a : List Cell} {col : Column .advice} {row : Nat}
    {e : FExpr F} (he : FExprSupported a e) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes a
      (.assignAdvice col row (.ofFExpr e)) := by
  rw [RegionOperation.consumesFrom_consumes_iff]
  refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, ?_⟩
  rw [RegionOperation.consumesFrom_reads_iff]
  exact ⟨Witgen.fieldReads e, witnessFunctionSupport_ofFExpr e, fun c hc _ => he c hc⟩

private theorem consumes_trivial {a : List Cell} {op : RegionOperation F}
    (copies : op.copiedCells = []) (reads : RegionOperation.ConsumesFrom RegionOperation.Reads a op) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes a op := by
  rw [RegionOperation.consumesFrom_consumes_iff]
  exact ⟨⟨[], copies.symm, fun _ h => nomatch h⟩, reads⟩

private def RegionLawful {α : Type} (Pre : List Cell → Prop) (Post : List Cell → α → Prop)
    (body : Region α) : Prop :=
  ∀ (self : RegionIndex) (available : List Cell), Pre available →
    (body.operations self).AssignedFrom RegionOperation.Consumes self available ∧
    Post ((body.operations self).assignedCellsAfter self available) (body.output self)

private theorem regionLawful_weaken {α : Type}
    {Pre Pre' : List Cell → Prop} {Post Post' : List Cell → α → Prop} {body : Region α}
    (h : RegionLawful Pre Post body)
    (hpre : ∀ a, Pre' a → Pre a) (hpost : ∀ a x, Post a x → Post' a x) :
    RegionLawful Pre' Post' body := fun self a ha =>
  let ⟨hr, hp⟩ := h self a (hpre a ha)
  ⟨hr, hpost _ _ hp⟩

private theorem regionLawful_frame {α : Type}
    {Pre : List Cell → Prop} {Post : List Cell → α → Prop} {Frame : List Cell → Prop}
    {body : Region α} (h : RegionLawful Pre Post body)
    (hframe : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Frame a → Frame b) :
    RegionLawful (fun a => Frame a ∧ Pre a) (fun a x => Frame a ∧ Post a x) body :=
  fun self a ⟨hf, hp⟩ =>
    let ⟨hr, hpost⟩ := h self a hp
    ⟨hr, hframe (fun _ hc => RegionOperations.mem_assignedCellsAfter_of_mem _ _ _ _ hc) hf, hpost⟩

private theorem regionLawful_pure {α : Type} {Pre : List Cell → Prop} {Post : List Cell → α → Prop}
    {v : α} (h : ∀ a, Pre a → Post a v) : RegionLawful Pre Post (pure v) := by
  intro self a ha
  exact ⟨.nil a, h a ha⟩

private theorem regionLawful_bind {α β : Type}
    {Pre : List Cell → Prop} {Mid : List Cell → α → Prop} {Post : List Cell → β → Prop}
    {first : Region α} {next : α → Region β}
    (hfirst : RegionLawful Pre Mid first)
    (hnext : ∀ x, RegionLawful (fun a => Mid a x) Post (next x)) :
    RegionLawful Pre Post (first >>= next) := by
  intro self a ha
  obtain ⟨hf, hmid⟩ := hfirst self a ha
  obtain ⟨hn, hpost⟩ := hnext (first.output self) self _ hmid
  refine ⟨?_, ?_⟩
  · change RegionOperations.AssignedFrom RegionOperation.Consumes self a
      ((first.operations self) ++ ((next (first.output self)).operations self))
    rw [RegionOperations.assignedFrom_append_iff]
    exact ⟨hf, hn⟩
  · change Post (RegionOperations.assignedCellsAfter self a
      ((first.operations self) ++ ((next (first.output self)).operations self)))
      ((next (first.output self)).output self)
    rw [RegionOperations.assignedCellsAfter_append]
    exact hpost

private theorem regionLawful_forIn_list {α β : Type}
    (items : List α) (Inv : List Cell → List α → β → Prop)
    {step : α → β → Region (ForInStep β)}
    (hstep : ∀ item rest state,
      RegionLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (initial : β) :
    RegionLawful (fun a => Inv a items initial) (fun a res => Inv a [] res)
      (forIn items initial step) := by
  induction items generalizing initial with
  | nil => exact regionLawful_pure fun _ h => h
  | cons item rest ih =>
    simp only [List.forIn_cons]
    refine regionLawful_bind (hstep item rest initial) fun res => ?_
    cases res with
    | done next => exact regionLawful_pure fun _ h => h
    | yield next => exact ih next

private theorem regionLawful_forIn_array {α β : Type}
    {Pre : List Cell → Prop} {Post : List Cell → β → Prop}
    (items : Array α) (Inv : List Cell → List α → β → Prop) {initial : β}
    {step : α → β → Region (ForInStep β)}
    (hinit : ∀ a, Pre a → Inv a items.toList initial)
    (hstep : ∀ item rest state,
      RegionLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (hpost : ∀ a res, Inv a [] res → Post a res) :
    RegionLawful Pre Post (forIn items initial step) := by
  rw [← Array.forIn_toList]
  exact regionLawful_weaken (regionLawful_forIn_list items.toList Inv hstep initial) hinit hpost

private theorem regionLawful_forIn_range {β : Type}
    {Pre : List Cell → Prop} {Post : List Cell → β → Prop}
    (r : Std.Legacy.Range) (Inv : List Cell → List Nat → β → Prop) {initial : β}
    {step : Nat → β → Region (ForInStep β)}
    (hinit : ∀ a, Pre a → Inv a (List.range' r.start r.size r.step) initial)
    (hstep : ∀ item rest state,
      RegionLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (hpost : ∀ a res, Inv a [] res → Post a res) :
    RegionLawful Pre Post (forIn r initial step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact regionLawful_weaken (regionLawful_forIn_list (List.range' r.start r.size r.step) Inv hstep initial)
    hinit hpost

private theorem regionLawful_enable (selector row : Nat) {P : List Cell → Prop} :
    RegionLawful P (fun a _ => P a) (enable selector row) := by
  intro self a ha
  have hact : ∀ op ∈ SHA256.activation selector row,
      op.assignedCells self = [] ∧ [] ∈ RegionOperation.Consumes op := by
    intro op hop
    simp only [SHA256.activation, List.mem_append, List.mem_map, List.mem_filter] at hop
    rcases hop with ⟨g, _, rfl⟩ | ⟨l, _, rfl⟩
    · exact ⟨rfl, (RegionOperation.nil_mem_consumes_iff _).mpr ⟨rfl, Language.nil_mem_one⟩⟩
    · exact ⟨rfl, (RegionOperation.nil_mem_consumes_iff _).mpr ⟨rfl, Language.nil_mem_one⟩⟩
  have hreads : RegionOperations.AssignedFrom RegionOperation.Consumes self a
      (SHA256.activation selector row) :=
    RegionOperations.assignedFrom_of_forall_consumes_nil _ _ _ _
      (List.forall_iff_forall_mem.mpr fun op hop => (hact op hop).2)
  have hafter : RegionOperations.assignedCellsAfter self a (SHA256.activation selector row) = a := by
    suffices ∀ (ops : RegionOperations F),
        (∀ op ∈ ops, op.assignedCells self = []) → ops.assignedCellsAfter self a = a from
      this _ fun op hop => (hact op hop).1
    intro ops hops
    induction ops with
    | nil => rfl
    | cons op rest ih =>
      simp only [RegionOperations.assignedCellsAfter_cons, hops op List.mem_cons_self,
        List.nil_append]
      exact ih fun x hx => hops x (List.mem_cons_of_mem _ hx)
  exact ⟨hreads, by
    change P (RegionOperations.assignedCellsAfter self a (SHA256.activation selector row))
    rw [hafter]
    exact ha⟩

private theorem regionLawful_assignFixed (col : Column .fixed) (row : Nat) (val : F) :
    RegionLawful (fun _ => True) (fun a res => res.cell ∈ a) (Halo2.assignFixed col row val) := by
  intro self a _
  refine ⟨?_, List.mem_cons_self⟩
  change RegionOperations.AssignedFrom RegionOperation.Consumes self a
    [RegionOperation.assignFixed col row val]
  rw [RegionOperations.assignedFrom_cons_iff, RegionOperations.assignedFrom_nil_iff]
  exact ⟨consumes_trivial rfl ((RegionOperation.consumesFrom_reads_iff _ _).mpr trivial), trivial⟩

private theorem regionLawful_assignAdvice (col : Column .advice) (row : Nat) (e : FExpr F) :
    RegionLawful (fun a => FExprSupported a e) (fun a res => res.cell ∈ a)
      (Halo2.assignAdvice col row (.ofFExpr e)) := by
  intro self a he
  refine ⟨?_, List.mem_cons_self⟩
  change RegionOperations.AssignedFrom RegionOperation.Consumes self a
    [RegionOperation.assignAdvice col row (.ofFExpr e)]
  rw [RegionOperations.assignedFrom_cons_iff, RegionOperations.assignedFrom_nil_iff]
  exact ⟨consumesReads_ofFExpr he, trivial⟩

/-- A copy consumes its two endpoints. -/
private theorem regionLawful_constrainEqual (left right : AssignedCell F)
    {P : List Cell → Prop} :
    RegionLawful (fun a => left.cell ∈ a ∧ right.cell ∈ a ∧ P a) (fun a _ => P a)
      (Halo2.constrainEqual left right) := by
  intro self a ⟨hl, hr, ha⟩
  refine ⟨?_, ha⟩
  change RegionOperations.AssignedFrom RegionOperation.Consumes self a
    [RegionOperation.constrainEqual left.cell right.cell]
  rw [RegionOperations.assignedFrom_cons_iff, RegionOperations.assignedFrom_nil_iff,
    RegionOperation.consumesFrom_consumes_iff]
  refine ⟨⟨⟨[left.cell, right.cell], rfl, ?_⟩, (RegionOperation.consumesFrom_reads_iff _ _).mpr trivial⟩,
    trivial⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hl
  · exact hr

private theorem regionLawful_sa (index row : Nat) (v : U64Expr F) :
    RegionLawful (fun a => U64Supported a v) (fun a res => res.cell ∈ a) (sa index row v) := by
  unfold sa WitnessIR.program
  exact regionLawful_weaken (regionLawful_assignAdvice _ _ (.ofU64 v)) (fun _ h => h) (fun _ _ h => h)

private theorem regionLawful_scopy (source : WitnessCircuit.Cell) (index row : Nat) :
    RegionLawful (fun a => source.cell ∈ a) (fun a res => res.cell ∈ a)
      (scopy source index row) := by
  unfold scopy Halo2.copyAdvice
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_assignAdvice _ _ (.expr source))
        (Frame := fun a => source.cell ∈ a) (fun hsub h => hsub _ h))
      (fun _ hs => ⟨hs, fExprSupported_expr hs⟩) (fun _ _ h => h)) fun res =>
    regionLawful_bind
      (regionLawful_weaken (regionLawful_constrainEqual res source (P := fun a => res.cell ∈ a))
        (fun _ h => ⟨h.2, h.1, h.2⟩) (fun _ _ h => h)) fun _ =>
      regionLawful_pure fun _ h => h

/-! ## Cell-collection predicates -/

private def AllIn (a : List Cell) (cells : Array WitnessCircuit.Cell) : Prop :=
  ∀ c ∈ cells.toList, c.cell ∈ a

private theorem allIn_empty (a : List Cell) : AllIn a #[] := fun _ h => False.elim (List.not_mem_nil h)

private theorem allIn_mono {cells : Array WitnessCircuit.Cell} {a b : List Cell}
    (hsub : ∀ c ∈ a, c ∈ b) (h : AllIn a cells) : AllIn b cells :=
  fun c hc => hsub _ (h c hc)

private theorem allIn_getElem! {a : List Cell} {cells : Array WitnessCircuit.Cell}
    (h : AllIn a cells) {i : Nat} (hi : i < cells.size) : cells[i]!.cell ∈ a := by
  rw [getElem!_pos cells i hi]
  exact h _ (Array.getElem_mem_toList hi)

private theorem allIn_push {a : List Cell} {cells : Array WitnessCircuit.Cell}
    {c : WitnessCircuit.Cell} (hcells : AllIn a cells) (hc : c.cell ∈ a) :
    AllIn a (cells.push c) := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (hcells x) (fun h => h ▸ hc)

private theorem allIn_append {a : List Cell} {l r : Array WitnessCircuit.Cell}
    (hl : AllIn a l) (hr : AllIn a r) : AllIn a (l ++ r) := by
  intro x hx
  simp only [Array.toList_append, List.mem_append] at hx
  exact hx.elim (hl x) (hr x)

private theorem allIn_replicate {a : List Cell} (n : Nat) {c : WitnessCircuit.Cell}
    (hc : c.cell ∈ a) : AllIn a (Array.replicate n c) := by
  intro x hx
  simp only [Array.toList_replicate, List.mem_replicate] at hx
  exact hx.2 ▸ hc

private def PlainSpreadIn (a : List Cell) (ps : PlainSpread) : Prop :=
  ps.plain.cell ∈ a ∧ ps.spread.cell ∈ a

private theorem plainSpreadIn_mono {ps : PlainSpread} {a b : List Cell}
    (hsub : ∀ c ∈ a, c ∈ b) (h : PlainSpreadIn a ps) : PlainSpreadIn b ps :=
  ⟨hsub _ h.1, hsub _ h.2⟩

private def WordIn (minLimbs : Nat) (a : List Cell) (w : Word) : Prop :=
  PlainSpreadIn a w.combined ∧ AllIn a w.limbs ∧ minLimbs ≤ w.limbs.size

private theorem wordIn_mono {minLimbs : Nat} {w : Word} {a b : List Cell}
    (hsub : ∀ c ∈ a, c ∈ b) (h : WordIn minLimbs a w) : WordIn minLimbs b w :=
  ⟨plainSpreadIn_mono hsub h.1, allIn_mono hsub h.2.1, h.2.2⟩

private def CompressionIn (a : List Cell) (s : Compression) : Prop :=
  WordIn 4 a s.a ∧ PlainSpreadIn a s.b ∧ PlainSpreadIn a s.c ∧ s.d.cell ∈ a ∧
  WordIn 5 a s.e ∧ PlainSpreadIn a s.f ∧ PlainSpreadIn a s.g ∧ s.h.cell ∈ a

private theorem compressionIn_mono {s : Compression} {a b : List Cell}
    (hsub : ∀ c ∈ a, c ∈ b) (h : CompressionIn a s) : CompressionIn b s :=
  ⟨wordIn_mono hsub h.1, plainSpreadIn_mono hsub h.2.1, plainSpreadIn_mono hsub h.2.2.1,
    hsub _ h.2.2.2.1, wordIn_mono hsub h.2.2.2.2.1, plainSpreadIn_mono hsub h.2.2.2.2.2.1,
    plainSpreadIn_mono hsub h.2.2.2.2.2.2.1, hsub _ h.2.2.2.2.2.2.2⟩

private def CacheIn (a : List Cell) (cache : Cache) : Prop :=
  ∀ entry ∈ cache, entry.2.cell ∈ a

private theorem cacheIn_mono {cache : Cache} {a b : List Cell}
    (hsub : ∀ c ∈ a, c ∈ b) (h : CacheIn a cache) : CacheIn b cache :=
  fun e he => hsub _ (h e he)

/-! ## Region gadgets in `WitnessCircuit` -/

private theorem regionLawful_custom (coeffs : Array F) (next : F) (row : Nat) :
    RegionLawful (fun _ => True) (fun _ _ => True) (custom coeffs next row) := by
  unfold custom
  refine regionLawful_bind (regionLawful_enable 0 row) fun _ => ?_
  refine regionLawful_bind (Mid := fun _ _ => True) ?_ fun _ => ?_
  · apply regionLawful_forIn_range [:5] (fun _ _ _ => True) (fun _ _ => trivial) _ (fun _ _ _ => trivial)
    intro _ _ _
    refine regionLawful_bind (regionLawful_assignFixed _ _ _) fun _ =>
      regionLawful_pure fun _ _ => trivial
  · refine regionLawful_bind (regionLawful_assignFixed ⟨0⟩ row next) fun _ => ?_
    refine regionLawful_bind (Mid := fun _ _ => True) ?_ fun _ => regionLawful_pure fun _ _ => trivial
    apply regionLawful_weaken (Pre := fun _ => True) (Post := fun _ _ => True)
    · apply regionLawful_forIn_list [1, 2, 3] (fun _ _ _ => True)
      intro _ _ _
      refine regionLawful_bind (regionLawful_assignFixed _ _ _) fun _ =>
        regionLawful_pure fun _ _ => trivial
    · exact fun _ _ => trivial
    · exact fun _ _ _ => trivial

/-- The rows of `linearAux` take every term once. -/
private theorem sum_counts (c : Nat) (hc : 0 < c) : ∀ n,
    ((List.range' 0 ((n + c - 1) / c)).map fun r => min c (n - r * c)).sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      have : (0 + c - 1) / c = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    by_cases hsmall : n ≤ c
    · have : (n + c - 1) / c = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [this]
      omega
    · have hrows : (n + c - 1) / c = (n - c + c - 1) / c + 1 := by
        rw [show n + c - 1 = (n - c + c - 1) + c by omega, Nat.add_div_right _ hc]
      rw [hrows, List.range'_succ, List.map_cons, List.sum_cons]
      have shift : ((List.range' 1 ((n - c + c - 1) / c)).map fun r => min c (n - r * c)) =
          ((List.range' 0 ((n - c + c - 1) / c)).map fun r => min c (n - c - r * c)) := by
        rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply, Nat.zero_add]
        rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
      rw [show (1 : Nat) = 0 + 1 from rfl, shift, ih (n - c) (by omega)]
      simp
      omega

private theorem regionLawful_linearAux (terms : Array (F × FExpr F)) (initial : FExpr F)
    (colsUsed : Nat) (hcols : 0 < colsUsed) (hterms : 0 < terms.size) :
    RegionLawful
      (fun a => FExprSupported a initial ∧ ∀ t ∈ terms.toList, FExprSupported a t.2)
      (fun a res => res.1.cell ∈ a ∧ AllIn a res.2 ∧ res.2.size = terms.size)
      (WitnessCircuit.linearAux terms initial colsUsed) := by
  let rows := (terms.size + colsUsed - 1) / colsUsed
  have hrows : 0 < rows := Nat.div_pos (by omega) hcols
  unfold WitnessCircuit.linearAux
  let termProp (a : List Cell) : Prop := ∀ t ∈ terms.toList, FExprSupported a t.2
  have htermMono : ∀ {a b : List Cell}, (∀ c ∈ a, c ∈ b) → termProp a → termProp b :=
    fun hsub h t ht => fExprSupported_mono hsub (h t ht)
  let cnt (r : Nat) : Nat := min colsUsed (terms.size - r * colsUsed)
  let Inv (a : List Cell) (rem : List Nat)
      (st : Array WitnessCircuit.Cell × WitnessCircuit.Cell × FExpr F) : Prop :=
    termProp a ∧ FExprSupported a st.2.2 ∧ AllIn a st.1 ∧ (0 ∉ rem → st.2.1.cell ∈ a) ∧
    st.1.size + (rem.map cnt).sum = terms.size
  refine regionLawful_bind (Mid := fun a st => Inv a [] st) ?_
    (fun st => regionLawful_pure fun _ ⟨_, _, hall, hout, hsz⟩ =>
      ⟨hout (by simp), hall, by simpa using hsz⟩)
  refine regionLawful_forIn_range [:rows] Inv
    (fun _ ⟨hinit, hts⟩ => ⟨hts, hinit, allIn_empty _, fun h0 => by
      exfalso; apply h0
      change 0 ∈ List.range' 0 [:rows].size 1
      rw [List.mem_range'_1]
      exact ⟨Nat.le_refl 0, by simpa [Std.Legacy.Range.size, rows] using hrows⟩, by
      change 0 + ((List.range' 0 [:rows].size 1).map cnt).sum = terms.size
      have hsize : [:rows].size = rows := by simp [Std.Legacy.Range.size]
      rw [hsize, Nat.zero_add]
      exact sum_counts colsUsed hcols terms.size⟩)
    ?_ (fun _ _ h => h)
  intro r rest st
  have hFrameMono : ∀ {a b : List Cell}, (∀ c ∈ a, c ∈ b) →
      Inv a (r :: rest) st → Inv b (r :: rest) st :=
    fun hsub ⟨ht, hf, hall, hout, hsz⟩ =>
      ⟨htermMono hsub ht, fExprSupported_mono hsub hf, allIn_mono hsub hall,
        fun h => hsub _ (hout h), hsz⟩
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_assignAdvice ⟨0⟩ r st.2.2) hFrameMono)
      (fun _ h => ⟨h, h.2.1⟩) (fun _ _ h => h)) fun result => ?_
  suffices hjp : ∀ (output : WitnessCircuit.Cell),
      (r = 0 → output = result) → (r ≠ 0 → output = st.2.1) →
      RegionLawful (fun a => Inv a (r :: rest) st ∧ result.cell ∈ a)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (let coeffs : Array F := #[-1, 0, 0, 0, 0]
         let chunk : FExpr F := .const 0
         let count := min colsUsed (terms.size - r * colsUsed)
         do
           let (assigned, coeffs, chunk) ←
             forIn [:count] (st.1, coeffs, chunk) fun i (assigned, coeffs, chunk) => do
               let (coefficient, value) := terms[r * colsUsed + i]!
               let assigned := assigned.push (← assignAdvice ⟨i + 1⟩ r (.ofFExpr value))
               let coeffs := coeffs.set! (i + 1) coefficient
               let chunk := chunk + .const coefficient * value
               pure (ForInStep.yield (assigned, coeffs, chunk))
           custom coeffs (if r + 1 < rows then 1 else 0) r
           let resultValue := st.2.2 - chunk
           pure (ForInStep.yield (assigned, output, resultValue))) by
    dsimp only
    split
    · rename_i hbeq
      exact hjp result (fun _ => rfl) (fun hne => absurd (beq_iff_eq.mp hbeq) hne)
    · rename_i hbeq
      exact hjp st.2.1 (fun heq => absurd (beq_iff_eq.mpr heq) hbeq) (fun _ => rfl)
  intro output hEq0 hNe0
  let count := min colsUsed (terms.size - r * colsUsed)
  let InnerInv (a : List Cell) (irem : List Nat)
      (ist : Array WitnessCircuit.Cell × Array F × FExpr F) : Prop :=
    termProp a ∧ FExprSupported a st.2.2 ∧ FExprSupported a ist.2.2 ∧
    AllIn a ist.1 ∧ (0 ∉ rest → output.cell ∈ a) ∧
    (∀ i ∈ irem, r * colsUsed + i < terms.size) ∧
    ist.1.size + irem.length + (rest.map cnt).sum = terms.size
  refine regionLawful_bind (Mid := fun a ist => InnerInv a [] ist) ?_ fun ist =>
    regionLawful_bind
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_custom ist.2.1 (if r + 1 < rows then 1 else 0) r)
          (Frame := fun a => InnerInv a [] ist)
          fun hsub ⟨ht, hf1, hf2, hall, hout, hbd, hsz⟩ =>
            ⟨htermMono hsub ht, fExprSupported_mono hsub hf1, fExprSupported_mono hsub hf2,
              allIn_mono hsub hall, fun h => hsub _ (hout h), hbd, hsz⟩)
        (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1))
      fun _ => regionLawful_pure fun _ ⟨ht, hf1, hf2, hall, hout, _, hsz⟩ =>
        ⟨ht, fExprSupported_sub hf1 hf2, hall, hout, by simpa using hsz⟩
  refine regionLawful_forIn_range [:count] InnerInv
    (fun a ⟨⟨ht, hf, hall, hout, hsz⟩, hres⟩ => by
      refine ⟨ht, hf, fExprSupported_const a 0, hall, ?_, ?_, ?_⟩
      · intro h0
        by_cases hr : r = 0
        · rw [hEq0 hr]; exact hres
        · rw [hNe0 hr]
          exact hout fun hm => (List.mem_cons.mp hm).elim (fun h => hr h.symm) h0
      · intro i hi
        change i ∈ List.range' 0 [:count].size 1 at hi
        rw [List.mem_range'_1] at hi
        have hc : i < count := by simpa [Std.Legacy.Range.size] using hi.2
        omega
      · change st.1.size + (List.range' 0 [:count].size 1).length + (rest.map cnt).sum = _
        simp only [List.length_range', List.map_cons, List.sum_cons] at hsz ⊢
        have : [:count].size = cnt r := by simp [Std.Legacy.Range.size, count, cnt]
        rw [this]
        omega)
    ?_ (fun _ _ h => h)
  intro i irest ist
  have hIMono : ∀ {a b : List Cell}, (∀ c ∈ a, c ∈ b) →
      InnerInv a (i :: irest) ist → InnerInv b (i :: irest) ist :=
    fun hsub ⟨ht, hf1, hf2, hall, hout, hbd, hsz⟩ =>
      ⟨htermMono hsub ht, fExprSupported_mono hsub hf1, fExprSupported_mono hsub hf2,
        allIn_mono hsub hall, fun h => hsub _ (hout h), hbd, hsz⟩
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_assignAdvice ⟨i + 1⟩ r (terms[r * colsUsed + i]!).2) hIMono)
      (fun a h => by
        have hlt : r * colsUsed + i < terms.size := h.2.2.2.2.2.1 i List.mem_cons_self
        have hval : FExprSupported a (terms[r * colsUsed + i]!).2 := by
          rw [getElem!_pos terms _ hlt]
          exact h.1 _ (Array.getElem_mem_toList hlt)
        exact ⟨h, hval⟩)
      (fun _ _ h => h))
    fun cell => regionLawful_pure fun a ⟨⟨ht, hf1, hf2, hall, hout, hbd, hsz⟩, hcell⟩ => by
      have hlt : r * colsUsed + i < terms.size := hbd i List.mem_cons_self
      have hval : FExprSupported a (terms[r * colsUsed + i]!).2 := by
        rw [getElem!_pos terms _ hlt]
        exact ht _ (Array.getElem_mem_toList hlt)
      exact ⟨ht, hf1,
        fExprSupported_add hf2 (fExprSupported_mul (fExprSupported_const a _) hval),
        allIn_push hall hcell, hout, fun j hj => hbd j (List.mem_cons_of_mem _ hj),
        by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega⟩

private theorem regionLawful_plainAndSpread (width offset index : Nat) (v : U64Expr F) :
    RegionLawful (fun a => U64Supported a v) (fun a ps => PlainSpreadIn a ps)
      (plainAndSpread width offset index v) := by
  unfold plainAndSpread
  refine regionLawful_bind (regionLawful_enable 4 offset) fun _ => ?_
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_assignFixed ⟨index⟩ offset (width : F))
        (Frame := fun a => U64Supported a v) u64Supported_mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_sa (2 * index) offset v) fun plain => ?_
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_sa (2 * index + 1) offset (WitnessIR.spread32 (WitnessIR.readNat plain)))
        (Frame := fun a => plain.cell ∈ a) (fun hsub h => hsub _ h))
      (fun _ h => ⟨h, u64Supported_spread32 (u64Supported_readNat h)⟩)
      (fun _ _ h => h))
    fun expanded => regionLawful_pure fun _ h => h

private theorem regionLawful_addMod (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RegionLawful (fun a => AllIn a summands ∧ zero.cell ∈ a) (fun a res => res.cell ∈ a)
      (addMod summands zero) := by
  unfold addMod
  let terms := summands ++ Array.replicate (7 - summands.size) zero
  have htermsSize : 7 ≤ terms.size := by simp [terms]; omega
  have hvals : ∀ {a}, AllIn a terms → ∀ v ∈ terms.toList.map WitnessIR.readNat, U64Supported a v := by
    intro a hp v hv
    rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩
    exact u64Supported_readNat (hp c hc)
  refine regionLawful_weaken (Pre := fun a => AllIn a terms) ?_
    (fun a ⟨hs, hz⟩ => allIn_append hs (allIn_replicate (7 - summands.size) hz)) (fun _ _ h => h)
  refine regionLawful_bind (regionLawful_enable 15 1) fun _ => ?_
  refine regionLawful_bind (Mid := fun a _ => AllIn a terms) ?_ fun _ => ?_
  · refine regionLawful_forIn_range [:7] (fun a rem _ => AllIn a terms ∧ ∀ i ∈ rem, i < terms.size)
      (fun _ hp => ⟨hp, fun i hi => by
        change i ∈ List.range' 0 [:7].size 1 at hi
        rw [List.mem_range'_1] at hi
        have : i < 7 := by simpa [Std.Legacy.Range.size] using hi.2
        omega⟩)
      ?_ (fun _ _ h => h.1)
    intro i rest _
    refine regionLawful_bind
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_scopy terms[i]! _ _)
          (Frame := fun a => AllIn a terms ∧ ∀ j ∈ i :: rest, j < terms.size)
          (fun hsub ⟨hp', hbd'⟩ => ⟨allIn_mono hsub hp', hbd'⟩))
        (fun _ ⟨hp, hbd⟩ => ⟨⟨hp, hbd⟩, allIn_getElem! hp (hbd i List.mem_cons_self)⟩)
        (fun _ _ h => h.1))
      fun _ => regionLawful_pure fun _ ⟨hp, hbd⟩ =>
        ⟨hp, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  · refine regionLawful_bind
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_plainAndSpread 3 2 1 (WitnessIR.carry32 (terms.toList.map WitnessIR.readNat)))
          (Frame := fun a => AllIn a terms) allIn_mono)
        (fun _ hp => ⟨hp, u64Supported_carry32 (hvals hp)⟩)
        (fun _ _ h => h.1)) fun _ => ?_
    exact regionLawful_weaken
      (regionLawful_sa 4 0 (WitnessIR.sum32 (terms.toList.map WitnessIR.readNat)))
      (fun _ hp => u64Supported_sum32 (hvals hp))
      (fun _ _ h => h)

private theorem regionLawful_prepareRegion (selector : Nat) (widths : Array Nat)
    (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RegionLawful (fun a => AllIn a summands ∧ zero.cell ∈ a)
      (fun a w => WordIn widths.size a w)
      (prepareRegion selector widths summands zero) := by
  unfold prepareRegion
  refine regionLawful_bind (regionLawful_enable selector 1) fun _ => ?_
  refine regionLawful_bind (regionLawful_addMod summands zero) fun plain => ?_
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame (regionLawful_sa 4 1 (WitnessIR.spread32 (WitnessIR.readNat plain)))
        (Frame := fun a => plain.cell ∈ a) (fun hsub h => hsub _ h))
      (fun _ h => ⟨h, u64Supported_spread32 (u64Supported_readNat h)⟩)
      (fun _ _ h => h)) fun expanded => ?_
  let Inv (a : List Cell) (rem : List Nat) (st : Array WitnessCircuit.Cell × Nat) : Prop :=
    plain.cell ∈ a ∧ expanded.cell ∈ a ∧ AllIn a st.1 ∧ st.1.size + rem.length = widths.size
  refine regionLawful_bind (Mid := fun a st => Inv a [] st) ?_
    (fun st => regionLawful_pure fun _ ⟨hpl, hexp, hall, hsz⟩ =>
      ⟨⟨hpl, hexp⟩, hall, by dsimp only; simp only [List.length_nil, Nat.add_zero] at hsz; omega⟩)
  refine regionLawful_forIn_range [:widths.size] Inv
    (fun _ ⟨hpl, hexp⟩ => ⟨hpl, hexp, allIn_empty _, by simp [Std.Legacy.Range.size]⟩)
    ?_ (fun _ _ h => h)
  intro i rest st
  refine regionLawful_bind
    (regionLawful_weaken
      (regionLawful_frame
        (regionLawful_plainAndSpread widths[i]! (i / 2) (i % 2)
          (WitnessIR.limb (WitnessIR.readNat plain) (st.2 - widths[i]!, widths[i]!)))
        (Frame := fun a => Inv a (i :: rest) st)
        (fun hsub ⟨hpl, hexp, hall, hsz⟩ => ⟨hsub _ hpl, hsub _ hexp, allIn_mono hsub hall, hsz⟩))
      (fun _ h => ⟨h, u64Supported_limb (u64Supported_readNat h.1) _⟩)
      (fun _ _ h => h))
    fun ps => regionLawful_pure fun _ ⟨⟨hpl, hexp, hall, hsz⟩, hps⟩ =>
      ⟨hpl, hexp, allIn_push hall hps.2, by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega⟩

private theorem regionLawful_prepareMessageRegion
    (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RegionLawful (fun a => AllIn a summands ∧ zero.cell ∈ a)
      (fun a w => WordIn 8 a w)
      (prepareMessageRegion summands zero) := by
  unfold prepareMessageRegion
  refine regionLawful_bind (regionLawful_enable 14 1) fun _ => ?_
  refine regionLawful_bind (regionLawful_addMod summands zero) fun plain => ?_
  let stepPS (width offset index i : Nat) (hi : i < 8) {P : List Cell → Prop}
      (hmono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → P a → P b)
      (hpl : ∀ {a}, P a → plain.cell ∈ a) :
      RegionLawful P (fun a ps => P a ∧ ps.spread.cell ∈ a)
        (plainAndSpread width offset index (WitnessIR.limbs Witness.messageLayout (WitnessIR.readNat plain))[i]) :=
    regionLawful_weaken
      (regionLawful_frame (regionLawful_plainAndSpread width offset index _) hmono)
      (fun _ hp => ⟨hp, u64Supported_limbs_getElem Witness.messageLayout (u64Supported_readNat (hpl hp)) i hi⟩)
      (fun _ _ ⟨hp, hps⟩ => ⟨hp, hps.2⟩)
  let stepSA (index row i : Nat) (hi : i < 8) {P : List Cell → Prop}
      (hmono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → P a → P b)
      (hpl : ∀ {a}, P a → plain.cell ∈ a) :
      RegionLawful P (fun a c => P a ∧ c.cell ∈ a)
        (sa index row (WitnessIR.limbs Witness.messageLayout (WitnessIR.readNat plain))[i]) :=
    regionLawful_weaken
      (regionLawful_frame (regionLawful_sa index row _) hmono)
      (fun _ hp => ⟨hp, u64Supported_limbs_getElem Witness.messageLayout (u64Supported_readNat (hpl hp)) i hi⟩)
      (fun _ _ h => h)
  refine regionLawful_bind (stepPS 12 0 0 0 (by decide) (fun hsub h => hsub _ h) (fun h => h)) fun w12 => ?_
  refine regionLawful_bind (stepPS 7 0 1 4 (by decide) (fun hsub ⟨h1, h2⟩ => ⟨hsub _ h1, hsub _ h2⟩) (fun h => h.1)) fun w07 => ?_
  refine regionLawful_bind (stepPS 3 1 0 5 (by decide) (fun hsub ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩) (fun h => h.1.1)) fun w3a => ?_
  refine regionLawful_bind (stepPS 4 1 1 6 (by decide) (fun hsub ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩) (fun h => h.1.1.1)) fun w04 => ?_
  refine regionLawful_bind (stepPS 3 2 0 7 (by decide) (fun hsub ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩, hsub _ h5⟩) (fun h => h.1.1.1.1)) fun w3b => ?_
  refine regionLawful_bind (stepSA 7 0 1 (by decide) (fun hsub ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨⟨⟨⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩, hsub _ h5⟩, hsub _ h6⟩) (fun h => h.1.1.1.1.1)) fun w1a => ?_
  refine regionLawful_bind (stepSA 7 1 2 (by decide) (fun hsub ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ => ⟨⟨⟨⟨⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩, hsub _ h5⟩, hsub _ h6⟩, hsub _ h7⟩) (fun h => h.1.1.1.1.1.1)) fun w1b => ?_
  refine regionLawful_bind (stepSA 7 2 3 (by decide) (fun hsub ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ => ⟨⟨⟨⟨⟨⟨⟨hsub _ h1, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩, hsub _ h5⟩, hsub _ h6⟩, hsub _ h7⟩, hsub _ h8⟩) (fun h => h.1.1.1.1.1.1.1)) fun w1c => ?_
  refine regionLawful_pure fun a ⟨⟨⟨⟨⟨⟨⟨⟨hpl, h12⟩, h07⟩, h3a⟩, h04⟩, h3b⟩, h1a⟩, h1b⟩, h1c⟩ => ?_
  refine ⟨⟨hpl, hpl⟩, ?_, Nat.le_refl 8⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem regionLawful_spread111110 (odd : Bool) (offset : Nat) (v : U64Expr F) :
    RegionLawful (fun a => U64Supported a v) (fun a res => res.cell ∈ a)
      (spread111110 odd offset v) := by
  unfold spread111110
  refine regionLawful_bind (regionLawful_enable 11 (offset + 1)) fun _ => ?_
  refine regionLawful_bind (Mid := fun a _ => U64Supported a v) ?_ fun _ => ?_
  · refine regionLawful_forIn_range [:3] (fun a _ _ => U64Supported a v)
      (fun _ h => h) ?_ (fun _ _ h => h)
    intro i _ _
    refine regionLawful_bind
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_plainAndSpread _ _ _ _)
          (Frame := fun a => U64Supported a v) u64Supported_mono)
        (fun _ hv => ⟨hv, u64Supported_limbs_getElem! Witness.parityLayout (u64Supported_evenBits hv) i⟩)
        (fun _ _ h => h.1))
      fun _ => regionLawful_pure fun _ h => h
  · refine regionLawful_bind (Mid := fun a _ => U64Supported a v) ?_ fun _ => ?_
    · refine regionLawful_forIn_range [:3] (fun a _ _ => U64Supported a v)
        (fun _ h => h) ?_ (fun _ _ h => h)
      intro i _ _
      refine regionLawful_bind
        (regionLawful_weaken
          (regionLawful_frame (regionLawful_plainAndSpread _ _ _ _)
            (Frame := fun a => U64Supported a v) u64Supported_mono)
          (fun _ hv => ⟨hv, u64Supported_limbs_getElem! Witness.parityLayout (u64Supported_oddBits hv) i⟩)
          (fun _ _ h => h.1))
        fun _ => regionLawful_pure fun _ h => h
    · exact regionLawful_weaken
        (regionLawful_sa 4 offset (if odd then WitnessIR.oddBits v else WitnessIR.evenBits v))
        (fun _ hv => by cases odd <;> simp [u64Supported_evenBits hv, u64Supported_oddBits hv])
        (fun _ _ h => h)

private theorem regionLawful_wordToBytesRegion (word : WitnessCircuit.Cell) :
    RegionLawful (fun a => word.cell ∈ a) (fun a pair => pair.1.cell ∈ a ∧ AllIn a pair.2)
      (wordToBytesRegion word) := by
  unfold wordToBytesRegion
  let terms := (Array.range 4).map fun i =>
    (((256 ^ i : Nat) : F), (.ofU64 (WitnessIR.limb (WitnessIR.readNat word) (8 * i, 8)) : FExpr F))
  refine regionLawful_bind
    (regionLawful_weaken (regionLawful_linearAux terms (.expr word) 1 (by decide) (by simp [terms]))
      (fun a hw => ⟨fExprSupported_expr hw, fun t ht => by
        simp only [terms, Array.toList_map, List.mem_map] at ht
        rcases ht with ⟨i, _, rfl⟩
        exact fExprSupported_ofU64 (u64Supported_limb (u64Supported_readNat hw) _)⟩)
      (fun _ _ h => And.intro h.1 h.2.1)) fun pair => ?_
  have hPmono : ∀ {a b : List Cell}, (∀ c ∈ a, c ∈ b) →
      (pair.1.cell ∈ a ∧ AllIn a pair.2) → (pair.1.cell ∈ b ∧ AllIn b pair.2) :=
    fun hsub ⟨h1, h2⟩ => ⟨hsub _ h1, allIn_mono hsub h2⟩
  refine regionLawful_bind (Mid := fun a _ => pair.1.cell ∈ a ∧ AllIn a pair.2) ?_
    (fun _ => regionLawful_pure fun _ h => h)
  refine regionLawful_forIn_array #[3, 2, 1, 0] (fun a _ _ => pair.1.cell ∈ a ∧ AllIn a pair.2)
    (fun _ h => h) ?_ (fun _ _ h => h)
  intro r _ _
  refine regionLawful_bind (regionLawful_enable 3 r) fun _ =>
    regionLawful_bind
      (regionLawful_weaken (regionLawful_frame (regionLawful_assignFixed ⟨10⟩ r 8) hPmono)
        (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)) fun _ =>
      regionLawful_pure fun _ h => h

/-! ## Build-level compositional read provenance -/

private def BuildLawful {α : Type} (Pre : List Cell → Prop) (Post : List Cell → α → Prop)
    (action : Build α) : Prop :=
  ∀ (cache : Cache) (self : RegionIndex) (available : List Cell),
    CacheIn available cache → Pre available →
    ((action cache).operations self).AssignedFrom RegionOperation.Consumes self available ∧
    (action cache).nextRegionIndex self = self + ((action cache).operations self).regionCount ∧
    CacheIn (available ++ ((action cache).operations self).assignedCellsFrom self)
      ((action cache).output self).2 ∧
    Post (available ++ ((action cache).operations self).assignedCellsFrom self)
      ((action cache).output self).1

private theorem buildLawful_weaken {α : Type}
    {Pre Pre' : List Cell → Prop} {Post Post' : List Cell → α → Prop} {action : Build α}
    (h : BuildLawful Pre Post action)
    (hpre : ∀ a, Pre' a → Pre a) (hpost : ∀ a x, Post a x → Post' a x) :
    BuildLawful Pre' Post' action := fun cache self a hc ha =>
  let ⟨hr, hnext, hc', hp⟩ := h cache self a hc (hpre a ha)
  ⟨hr, hnext, hc', hpost _ _ hp⟩

private theorem buildLawful_frame {α : Type}
    {Pre : List Cell → Prop} {Post : List Cell → α → Prop} {Frame : List Cell → Prop}
    {action : Build α} (h : BuildLawful Pre Post action)
    (hframe : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Frame a → Frame b) :
    BuildLawful (fun a => Frame a ∧ Pre a) (fun a x => Frame a ∧ Post a x) action :=
  fun cache self a hc ⟨hf, hp⟩ =>
    let ⟨hr, hnext, hc', hpost⟩ := h cache self a hc hp
    ⟨hr, hnext, hc', hframe (fun _ hmem => List.mem_append_left _ hmem) hf, hpost⟩

private theorem buildLawful_pure {α : Type} {Pre : List Cell → Prop} {Post : List Cell → α → Prop}
    {v : α} (h : ∀ a, Pre a → Post a v) : BuildLawful Pre Post (pure v) := by
  intro cache self a hc ha
  refine ⟨.nil self a, ?_, ?_, ?_⟩
  · change self = self + Operations.regionCount ([] : Operations F)
    rfl
  · change CacheIn (a ++ Operations.assignedCellsFrom ([] : Operations F) self) cache
    simpa [Operations.assignedCellsFrom] using hc
  · change Post (a ++ Operations.assignedCellsFrom ([] : Operations F) self) v
    simpa [Operations.assignedCellsFrom] using h a ha

private theorem buildLawful_bind {α β : Type}
    {Pre : List Cell → Prop} {Mid : List Cell → α → Prop} {Post : List Cell → β → Prop}
    {first : Build α} {next : α → Build β}
    (hfirst : BuildLawful Pre Mid first)
    (hnext : ∀ x, BuildLawful (fun a => Mid a x) Post (next x)) :
    BuildLawful Pre Post (first >>= next) := by
  intro cache self a hc ha
  obtain ⟨hr1, hnext1, hc1, hmid⟩ := hfirst cache self a hc ha
  set out1 := ((first cache).output self).1
  set cache1 := ((first cache).output self).2
  set ops1 := (first cache).operations self
  set nextIdx := (first cache).nextRegionIndex self
  obtain ⟨hr2, hnext2, hc2, hpost⟩ := hnext out1 cache1 nextIdx (a ++ ops1.assignedCellsFrom self) hc1 hmid
  have hops : ((first >>= next) cache).operations self = ops1 ++ (next out1 cache1).operations nextIdx := rfl
  have hnextEq : ((first >>= next) cache).nextRegionIndex self = (next out1 cache1).nextRegionIndex nextIdx := rfl
  have houtEq : ((first >>= next) cache).output self = (next out1 cache1).output nextIdx := rfl
  have hassign : a ++ Operations.assignedCellsFrom (ops1 ++ (next out1 cache1).operations nextIdx) self =
      (a ++ ops1.assignedCellsFrom self) ++
        Operations.assignedCellsFrom ((next out1 cache1).operations nextIdx) nextIdx := by
    rw [Operations.assignedCellsFrom_append, ← hnext1, List.append_assoc]
  rw [hops, hnextEq, houtEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Operations.AssignedFrom.append hr1
    rw [← hnext1]
    exact hr2
  · rw [Operations.regionCount_append, hnext2, hnext1, Nat.add_assoc]
  · rw [hassign]
    exact hc2
  · rw [hassign]
    exact hpost

private theorem buildLawful_forIn_list {α β : Type}
    (items : List α) (Inv : List Cell → List α → β → Prop)
    {step : α → β → Build (ForInStep β)}
    (hstep : ∀ item rest state,
      BuildLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (initial : β) :
    BuildLawful (fun a => Inv a items initial) (fun a res => Inv a [] res)
      (forIn items initial step) := by
  induction items generalizing initial with
  | nil => exact buildLawful_pure fun _ h => h
  | cons item rest ih =>
    simp only [List.forIn_cons]
    refine buildLawful_bind (hstep item rest initial) fun res => ?_
    cases res with
    | done next => exact buildLawful_pure fun _ h => h
    | yield next => exact ih next

private theorem buildLawful_forIn_array {α β : Type}
    {Pre : List Cell → Prop} {Post : List Cell → β → Prop}
    (items : Array α) (Inv : List Cell → List α → β → Prop) {initial : β}
    {step : α → β → Build (ForInStep β)}
    (hinit : ∀ a, Pre a → Inv a items.toList initial)
    (hstep : ∀ item rest state,
      BuildLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (hpost : ∀ a res, Inv a [] res → Post a res) :
    BuildLawful Pre Post (forIn items initial step) := by
  rw [← Array.forIn_toList]
  exact buildLawful_weaken (buildLawful_forIn_list items.toList Inv hstep initial) hinit hpost

private theorem buildLawful_forIn_range {β : Type}
    {Pre : List Cell → Prop} {Post : List Cell → β → Prop}
    (r : Std.Legacy.Range) (Inv : List Cell → List Nat → β → Prop) {initial : β}
    {step : Nat → β → Build (ForInStep β)}
    (hinit : ∀ a, Pre a → Inv a (List.range' r.start r.size r.step) initial)
    (hstep : ∀ item rest state,
      BuildLawful (fun a => Inv a (item :: rest) state)
        (fun a res => match res with
          | .yield next => Inv a rest next
          | .done next => Inv a [] next)
        (step item state))
    (hpost : ∀ a res, Inv a [] res → Post a res) :
    BuildLawful Pre Post (forIn r initial step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact buildLawful_weaken (buildLawful_forIn_list (List.range' r.start r.size r.step) Inv hstep initial)
    hinit hpost

private theorem buildLawful_region {α : Type} {Pre : List Cell → Prop} {Post : List Cell → α → Prop}
    (name : String) {body : Region α} (hbody : RegionLawful Pre Post body)
    (hmono : ∀ {a b x}, (∀ c ∈ a, c ∈ b) → Post a x → Post b x) :
    BuildLawful Pre Post (region name body) := by
  intro cache self a hc ha
  obtain ⟨hr, hpost⟩ := hbody self a ha
  have hops : (region name body cache).operations self = [Operation.region name (body.operations self)] := rfl
  have hnext : (region name body cache).nextRegionIndex self = self + 1 := rfl
  have hout : (region name body cache).output self = (body.output self, cache) := rfl
  have hmem : a ++ Operations.assignedCellsFrom [Operation.region name (body.operations self)] self =
      a ++ (body.operations self).assignedCells self := by
    simp [Operations.assignedCellsFrom]
  have hsub : ∀ c ∈ (body.operations self).assignedCellsAfter self a,
      c ∈ a ++ (body.operations self).assignedCells self := fun c hc =>
    (RegionOperations.mem_assignedCellsAfter_iff _ _ _ _).mp hc
  rw [hops, hnext, hout]
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [Operations.assignedFrom_region_iff, Operations.assignedFrom_nil_iff]
    exact ⟨hr, trivial⟩
  · rw [hmem]
    exact cacheIn_mono (fun c hc => List.mem_append_left _ hc) hc
  · rw [hmem]
    exact hmono hsub hpost

private theorem buildLawful_constant (n : Nat) :
    BuildLawful (fun _ => True) (fun a cell => cell.cell ∈ a) (constant n) := by
  intro cache self a hc _
  unfold constant
  have hget : ∀ (s : Cache) (i : RegionIndex),
      (get (m := Build) s i) = ((s, s), [], i) := fun _ _ => rfl
  have hmod : ∀ (f : Cache → Cache) (s : Cache) (i : RegionIndex),
      (modify (m := Build) f s i) = (((), f s), [], i) := fun _ _ _ => rfl
  have hreg : ∀ (s : Cache) (i : RegionIndex),
      region "Assign fixed" (assignFixed ⟨9⟩ 0 (n : F)) s i =
        ((⟨Cell.of i 0 (⟨9⟩ : Column .fixed)⟩, s),
          [Operation.region "Assign fixed" [RegionOperation.assignFixed ⟨9⟩ 0 (n : F)]], i + 1) :=
    fun _ _ => rfl
  cases hfind : cache.find? (fun entry => entry.1 == (n : F).val) with
  | some entry =>
    have hmem : entry ∈ cache := List.mem_of_find?_eq_some hfind
    simp only [StateT.bind, Bind.bind, StateT.pure, Pure.pure, hget, hfind,
      Circuit.operations, Circuit.nextRegionIndex, Circuit.output, List.nil_append]
    exact ⟨.nil self a, rfl, by simpa [Operations.assignedCellsFrom] using hc,
      by simpa [Operations.assignedCellsFrom] using hc entry hmem⟩
  | none =>
    simp only [StateT.bind, Bind.bind, StateT.pure, Pure.pure, hget, hmod, hreg, hfind,
      Circuit.operations, Circuit.nextRegionIndex, Circuit.output,
      List.nil_append, List.append_nil]
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [Operations.assignedFrom_region_iff, Operations.assignedFrom_nil_iff,
        RegionOperations.assignedFrom_cons_iff, RegionOperations.assignedFrom_nil_iff]
      exact ⟨⟨consumes_trivial rfl ((RegionOperation.consumesFrom_reads_iff _ _).mpr trivial),
        trivial⟩, trivial⟩
    · intro entry hentry
      simp only [Operations.assignedCellsFrom, RegionOperations.assignedCells,
        RegionOperation.assignedCells, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append, List.mem_singleton]
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact Or.inr rfl
      · exact Or.inl (hc entry htail)
    · simp [Operations.assignedCellsFrom, RegionOperations.assignedCells,
        RegionOperation.assignedCells]

private theorem buildLawful_constantPair (n : Nat) :
    BuildLawful (fun _ => True) (fun a ps => PlainSpreadIn a ps) (constantPair n) := by
  unfold constantPair
  refine buildLawful_bind (buildLawful_constant n) fun plain => ?_
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_constant (SHA256.spread n))
        (Frame := fun a => plain.cell ∈ a) (fun hsub h => hsub _ h))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h))
    fun expanded => buildLawful_pure fun _ h => h

private theorem buildLawful_constantWord (n : Nat) (widths : Array Nat) :
    BuildLawful (fun _ => True) (fun a w => WordIn widths.size a w) (constantWord n widths) := by
  unfold constantWord
  refine buildLawful_bind (buildLawful_constantPair n) fun pair => ?_
  let Inv (a : List Cell) (rem : List Nat) (st : Nat × Array WitnessCircuit.Cell) : Prop :=
    PlainSpreadIn a pair ∧ AllIn a st.2 ∧ st.2.size + rem.length = widths.size
  refine buildLawful_bind (Mid := fun a st => Inv a [] st) ?_
    (fun st => buildLawful_pure fun _ ⟨hps, hall, hsz⟩ =>
      ⟨hps, hall, by dsimp only; simp only [List.length_nil, Nat.add_zero] at hsz; omega⟩)
  refine buildLawful_forIn_array widths Inv
    (fun _ hps => ⟨hps, allIn_empty _, by simp⟩) (fun width rest st => ?_) (fun _ _ h => h)
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_constant _)
        (Frame := fun a => Inv a (width :: rest) st)
        (fun hsub ⟨hps, hall, hsz⟩ => ⟨plainSpreadIn_mono hsub hps, allIn_mono hsub hall, hsz⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h))
    fun c => buildLawful_pure fun _ ⟨⟨hps, hall, hsz⟩, hc⟩ =>
      ⟨hps, allIn_push hall hc,
        by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega⟩

private theorem buildLawful_initialState :
    BuildLawful (fun _ => True) (fun a s => CompressionIn a s) initialState := by
  unfold initialState
  refine buildLawful_bind (buildLawful_constantWord _ _) fun a => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constantPair _) (Frame := fun x => WordIn 4 x a) wordIn_mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun b => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constantPair _)
      (Frame := fun x => WordIn 4 x a ∧ PlainSpreadIn x b)
      (fun hsub ⟨h1, h2⟩ => ⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun c => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant _)
      (Frame := fun x => (WordIn 4 x a ∧ PlainSpreadIn x b) ∧ PlainSpreadIn x c)
      (fun hsub ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩, plainSpreadIn_mono hsub h3⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun d => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constantWord _ _)
      (Frame := fun x => ((WordIn 4 x a ∧ PlainSpreadIn x b) ∧ PlainSpreadIn x c) ∧ d.cell ∈ x)
      (fun hsub ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩, plainSpreadIn_mono hsub h3⟩, hsub _ h4⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun e => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constantPair _)
      (Frame := fun x => (((WordIn 4 x a ∧ PlainSpreadIn x b) ∧ PlainSpreadIn x c) ∧ d.cell ∈ x) ∧ WordIn 5 x e)
      (fun hsub ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨⟨⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩, plainSpreadIn_mono hsub h3⟩, hsub _ h4⟩, wordIn_mono hsub h5⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun f => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constantPair _)
      (Frame := fun x => ((((WordIn 4 x a ∧ PlainSpreadIn x b) ∧ PlainSpreadIn x c) ∧ d.cell ∈ x) ∧ WordIn 5 x e) ∧ PlainSpreadIn x f)
      (fun hsub ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨⟨⟨⟨⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩, plainSpreadIn_mono hsub h3⟩, hsub _ h4⟩, wordIn_mono hsub h5⟩, plainSpreadIn_mono hsub h6⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun g => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant _)
      (Frame := fun x => (((((WordIn 4 x a ∧ PlainSpreadIn x b) ∧ PlainSpreadIn x c) ∧ d.cell ∈ x) ∧ WordIn 5 x e) ∧ PlainSpreadIn x f) ∧ PlainSpreadIn x g)
      (fun hsub ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ => ⟨⟨⟨⟨⟨⟨wordIn_mono hsub h1, plainSpreadIn_mono hsub h2⟩, plainSpreadIn_mono hsub h3⟩, hsub _ h4⟩, wordIn_mono hsub h5⟩, plainSpreadIn_mono hsub h6⟩, plainSpreadIn_mono hsub h7⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun h => ?_
  exact buildLawful_pure fun _ ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hh⟩ =>
    ⟨ha, hb, hc, hd, he, hf, hg, hh⟩

private theorem buildLawful_linearCombination (input : Array (F × WitnessCircuit.Cell)) :
    BuildLawful (fun a => ∀ t ∈ input.toList, t.2.cell ∈ a) (fun a res => res.cell ∈ a)
      (linearCombination input) := by
  unfold linearCombination
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_constant 0)
        (Frame := fun a => ∀ t ∈ input.toList, t.2.cell ∈ a)
        (fun hsub hi t ht => hsub _ (hi t ht)))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun zero => ?_
  dsimp only
  generalize hterms : (input.filter fun (coeff, cell) => coeff != 0 && cell != zero) = terms
  have htermsSub : ∀ {a : List Cell}, (∀ t ∈ input.toList, t.2.cell ∈ a) → ∀ t ∈ terms.toList, t.2.cell ∈ a := by
    intro a hi t ht
    rw [← hterms, Array.toList_filter] at ht
    exact hi t (List.mem_filter.mp ht).1
  split
  · exact buildLawful_pure fun _ h => h.2
  · rename_i hempty
    have hpos : 0 < terms.size := by
      cases hsz : terms.size with
      | zero => exact absurd (by simp [Array.isEmpty, hsz]) hempty
      | succ n => omega
    split
    · exact buildLawful_pure fun _ ⟨hi, _⟩ => by
        rw [getElem!_pos terms 0 hpos]
        exact htermsSub hi _ (Array.getElem_mem_toList hpos)
    · let values := terms.map fun (coefficient, cell) => (coefficient, (.expr cell : FExpr F))
      let resultValue : FExpr F := values.foldl (fun acc (coeff, value) => acc + .const coeff * value) (.const 0)
      have hvals : ∀ {a : List Cell}, (∀ t ∈ input.toList, t.2.cell ∈ a) →
          ∀ v ∈ values.toList, FExprSupported a v.2 := by
        intro a hi v hv
        simp only [values, Array.toList_map, List.mem_map] at hv
        rcases hv with ⟨t, ht, rfl⟩
        exact fExprSupported_expr (htermsSub hi t ht)
      have hfold : ∀ {a : List Cell}, (∀ v ∈ values.toList, FExprSupported a v.2) →
          FExprSupported a resultValue := by
        intro a hv
        unfold resultValue
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (F × FExpr F)) (acc : FExpr F),
            (∀ x ∈ xs, FExprSupported a x.2) → FExprSupported a acc →
            FExprSupported a (xs.foldl (fun acc (c, v) => acc + .const c * v) acc) from
          this values.toList (.const 0) hv (fExprSupported_const a 0)
        intro xs
        induction xs with
        | nil => intro acc _ hacc; exact hacc
        | cons x rest ih =>
          intro acc hxs hacc
          exact ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
            (fExprSupported_add hacc (fExprSupported_mul (fExprSupported_const a x.1)
              (hxs x List.mem_cons_self)))
      refine buildLawful_region "Linear combination" ?_ (fun hsub h => hsub _ h)
      let TermsIn (a : List Cell) : Prop := ∀ t ∈ terms.toList, t.2.cell ∈ a
      have termsMono : ∀ {a b : List Cell}, (∀ c ∈ a, c ∈ b) → TermsIn a → TermsIn b :=
        fun hsub h t ht => hsub _ (h t ht)
      refine regionLawful_bind
        (regionLawful_weaken
          (regionLawful_frame
            (regionLawful_linearAux values resultValue 4 (by decide) (by simpa [values] using hpos))
            (Frame := TermsIn) termsMono)
          (fun _ h => And.intro (htermsSub h.1) (And.intro (hfold (hvals h.1)) (hvals h.1)))
          (fun _ _ h => And.intro h.2.1 (And.intro h.2.2.1
            (And.intro (by simpa [values] using h.2.2.2) h.1))))
        fun pair => ?_
      let Inv (a : List Cell) (rem : List Nat) (_ : PUnit) : Prop :=
        pair.1.cell ∈ a ∧ AllIn a pair.2 ∧ pair.2.size = terms.size ∧ TermsIn a ∧
          ∀ j ∈ rem, j < terms.size
      refine regionLawful_bind (Mid := fun a _ => pair.1.cell ∈ a) ?_
        (fun _ => regionLawful_pure fun _ h => h)
      refine regionLawful_forIn_range [:terms.size] Inv
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, fun j hj => by
          change j ∈ List.range' 0 [:terms.size].size 1 at hj
          rw [List.mem_range'_1] at hj
          simpa [Std.Legacy.Range.size] using hj.2⟩)
        (fun i rest _ => ?_) (fun _ _ h => h.1)
      refine regionLawful_bind
        (regionLawful_weaken
          (regionLawful_constrainEqual pair.2[i]! terms[i]!.2 (P := fun a => Inv a (i :: rest) ⟨⟩))
          (fun a h => by
            have hi : i < terms.size := h.2.2.2.2 i List.mem_cons_self
            refine ⟨?_, ?_, h⟩
            · rw [getElem!_pos pair.2 i (by rw [h.2.2.1]; exact hi)]
              exact h.2.1 _ (Array.getElem_mem_toList _)
            · rw [getElem!_pos terms i hi]
              exact h.2.2.2.1 _ (Array.getElem_mem_toList hi))
          (fun _ _ h => h)) fun _ =>
        regionLawful_pure fun _ ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, h3, h4, fun j hj => h5 j (List.mem_cons_of_mem _ hj)⟩

private theorem buildLawful_blockFromBytes (bytes : Array WitnessCircuit.Cell) (hsz : bytes.size = 64) :
    BuildLawful (fun a => AllIn a bytes) (fun a words => AllIn a words ∧ words.size = 16)
      (blockFromBytes bytes) := by
  unfold blockFromBytes
  let Inv (a : List Cell) (rem : List Nat) (words : Array WitnessCircuit.Cell) : Prop :=
    AllIn a bytes ∧ AllIn a words ∧ words.size + rem.length = 16 ∧ ∀ w ∈ rem, w < 16
  refine buildLawful_bind (Mid := fun a words => Inv a [] words) ?_
    (fun words => buildLawful_pure fun _ ⟨_, hw, hs, _⟩ => ⟨hw, by simpa using hs⟩)
  refine buildLawful_forIn_range [:16] Inv
    (fun _ hb => ⟨hb, allIn_empty _, by simp [Std.Legacy.Range.size],
      fun w hw => by
        change w ∈ List.range' 0 [:16].size 1 at hw
        rw [List.mem_range'_1] at hw
        simpa [Std.Legacy.Range.size] using hw.2⟩)
    (fun word rest words => ?_)
    (fun _ _ h => h)
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_linearCombination _)
        (Frame := fun a => Inv a (word :: rest) words)
        (fun hsub ⟨hb, hw, hs, hbd⟩ => ⟨allIn_mono hsub hb, allIn_mono hsub hw, hs, hbd⟩))
      (fun _ h => ⟨h, fun t ht => by
        simp only [Array.toList_map, List.mem_map, Array.toList_range, List.mem_range] at ht
        rcases ht with ⟨i, hi, rfl⟩
        have hw16 : word < 16 := h.2.2.2 word List.mem_cons_self
        exact allIn_getElem! h.1 (by omega)⟩)
      (fun _ _ h => h))
    fun w => buildLawful_pure fun _ ⟨⟨hb, hw, hs, hbd⟩, hwc⟩ =>
      ⟨hb, allIn_push hw hwc,
        by simp only [Array.size_push, List.length_cons] at hs ⊢; omega,
        fun u hu => hbd u (List.mem_cons_of_mem _ hu)⟩

private theorem buildLawful_prepare (name : String) (selector : Nat) (widths : Array Nat)
    (summands : Array WitnessCircuit.Cell) :
    BuildLawful (fun a => AllIn a summands) (fun a w => WordIn widths.size a w)
      (prepare name selector widths summands) := by
  unfold prepare
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant 0) (Frame := fun a => AllIn a summands) allIn_mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun zero =>
    buildLawful_region name (regionLawful_prepareRegion selector widths summands zero) wordIn_mono

private theorem buildLawful_prepareMessage (summands : Array WitnessCircuit.Cell) :
    BuildLawful (fun a => AllIn a summands) (fun a w => WordIn 8 a w)
      (prepareMessage summands) := by
  unfold prepareMessage
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant 0) (Frame := fun a => AllIn a summands) allIn_mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun zero =>
    buildLawful_region "prepare message word" (regionLawful_prepareMessageRegion summands zero) wordIn_mono

private theorem buildLawful_sigma {n : Nat} (name : String) (selector : Nat) (word : Word)
    (targets : Vector (Nat × Nat) n) (recipe : Witness.Recipe n) :
    BuildLawful (fun a => WordIn n a word) (fun a c => c.cell ∈ a)
      (sigma name selector word targets recipe) := by
  unfold sigma
  refine buildLawful_region name ?_ (fun hsub h => hsub _ h)
  refine regionLawful_bind (regionLawful_enable selector 1) fun _ => ?_
  refine regionLawful_bind (Mid := fun a _ => WordIn n a word) ?_ fun _ => ?_
  · refine regionLawful_forIn_range [:n] (fun a rem _ => WordIn n a word ∧ ∀ i ∈ rem, i < n)
      (fun _ hw => ⟨hw, fun i hi => by
        change i ∈ List.range' 0 [:n].size 1 at hi
        rw [List.mem_range'_1] at hi
        simpa [Std.Legacy.Range.size] using hi.2⟩)
      (fun i rest _ => ?_)
      (fun _ _ h => h.1)
    refine regionLawful_bind
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_scopy word.limbs[i]! _ _)
          (Frame := fun a => WordIn n a word ∧ ∀ j ∈ i :: rest, j < n)
          (fun hsub ⟨hw, hbd⟩ => ⟨wordIn_mono hsub hw, hbd⟩))
        (fun _ ⟨hw, hbd⟩ => ⟨⟨hw, hbd⟩,
          allIn_getElem! hw.2.1 (Nat.lt_of_lt_of_le (hbd i List.mem_cons_self) hw.2.2)⟩)
        (fun _ _ h => h.1))
      fun _ => regionLawful_pure fun _ ⟨hw, hbd⟩ =>
        ⟨hw, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  · exact regionLawful_weaken (regionLawful_spread111110 false 0 _)
      (fun _ hw => u64Supported_weighted recipe fun i => by
        simpa using u64Supported_readNat (allIn_getElem! hw.2.1 (Nat.lt_of_lt_of_le i.isLt hw.2.2)))
      (fun _ _ h => h)

private theorem buildLawful_majority (a b c : WitnessCircuit.Cell) :
    BuildLawful (fun x => a.cell ∈ x ∧ b.cell ∈ x ∧ c.cell ∈ x) (fun x res => res.cell ∈ x)
      (majority a b c) := by
  unfold majority
  refine buildLawful_region "Maj(A, B, C)" ?_ (fun hsub h => hsub _ h)
  let Q (x : List Cell) : Prop := a.cell ∈ x ∧ b.cell ∈ x ∧ c.cell ∈ x
  have hQmono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q x → Q y :=
    fun hsub ⟨ha, hb, hc⟩ => ⟨hsub _ ha, hsub _ hb, hsub _ hc⟩
  refine regionLawful_bind (regionLawful_enable 5 1) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy a 5 0) hQmono)
    (fun _ h => ⟨h, h.1⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy b 6 0) hQmono)
    (fun _ h => ⟨h, h.2.1⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy c 5 1) hQmono)
    (fun _ h => ⟨h, h.2.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  exact regionLawful_weaken (regionLawful_spread111110 true 0 _)
    (fun _ ⟨ha, hb, hc⟩ => u64Supported_add (u64Supported_add (u64Supported_readNat ha) (u64Supported_readNat hb))
      (u64Supported_readNat hc))
    (fun _ _ h => h)

private theorem buildLawful_choice (e f g : WitnessCircuit.Cell) :
    BuildLawful (fun x => e.cell ∈ x ∧ f.cell ∈ x ∧ g.cell ∈ x) (fun x res => res.cell ∈ x)
      (choice e f g) := by
  unfold choice
  let Q0 (x : List Cell) : Prop := e.cell ∈ x ∧ f.cell ∈ x ∧ g.cell ∈ x
  have hQ0mono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q0 x → Q0 y :=
    fun hsub ⟨he, hf, hg⟩ => ⟨hsub _ he, hsub _ hf, hsub _ hg⟩
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant 0x5555555555555555) hQ0mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun mask => ?_
  refine buildLawful_region "Ch(E, F, G)" ?_ (fun hsub h => hsub _ h)
  let Q (x : List Cell) : Prop := Q0 x ∧ mask.cell ∈ x
  have hQmono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q x → Q y :=
    fun hsub ⟨hq0, hm⟩ => ⟨hQ0mono hsub hq0, hsub _ hm⟩
  refine regionLawful_bind (regionLawful_enable 6 1) fun _ => ?_
  refine regionLawful_bind (regionLawful_enable 6 4) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy e 5 0) hQmono)
    (fun _ h => ⟨h, h.1.1⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy e 4 4) hQmono)
    (fun _ h => ⟨h, h.1.1⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy f 6 0) hQmono)
    (fun _ h => ⟨h, h.1.2.1⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy g 6 3) hQmono)
    (fun _ h => ⟨h, h.1.2.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_sa 5 3 _) hQmono)
    (fun _ h => ⟨h, u64Supported_negateSpread (u64Supported_readNat h.1.1)⟩)
    (fun _ _ h => h)) fun ne => ?_
  let Q1 (x : List Cell) : Prop := Q x ∧ ne.cell ∈ x
  have hQ1mono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q1 x → Q1 y :=
    fun hsub ⟨hq, hne⟩ => ⟨hQmono hsub hq, hsub _ hne⟩
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy ne 5 4) hQ1mono)
    (fun _ h => ⟨h, h.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy mask 6 4) hQ1mono)
    (fun _ h => ⟨h, h.1.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_spread111110 true 0 _) hQ1mono)
    (fun _ h => ⟨h, u64Supported_add (u64Supported_readNat h.1.1.1) (u64Supported_readNat h.1.1.2.1)⟩)
    (fun _ _ h => h)) fun ef => ?_
  let Q2 (x : List Cell) : Prop := Q1 x ∧ ef.cell ∈ x
  have hQ2mono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q2 x → Q2 y :=
    fun hsub ⟨hq1, hef⟩ => ⟨hQ1mono hsub hq1, hsub _ hef⟩
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy ef 4 1) hQ2mono)
    (fun _ h => ⟨h, h.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_spread111110 true 3 _) hQ2mono)
    (fun _ h => ⟨h, u64Supported_add (u64Supported_readNat h.1.2) (u64Supported_readNat h.1.1.1.2.2)⟩)
    (fun _ _ h => h)) fun neg => ?_
  let Q3 (x : List Cell) : Prop := Q2 x ∧ neg.cell ∈ x
  have hQ3mono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q3 x → Q3 y :=
    fun hsub ⟨hq2, hneg⟩ => ⟨hQ2mono hsub hq2, hsub _ hneg⟩
  refine regionLawful_bind (regionLawful_weaken (regionLawful_frame (regionLawful_scopy neg 5 1) hQ3mono)
    (fun _ h => ⟨h, h.2⟩) (fun _ _ h => h.1)) fun _ => ?_
  exact regionLawful_weaken (regionLawful_sa 6 1 _)
    (fun _ h => u64Supported_add (u64Supported_readNat h.1.2) (u64Supported_readNat h.2))
    (fun _ _ h => h)

private theorem buildLawful_messageSchedule (block : Array WitnessCircuit.Cell) (hsz : block.size = 16) :
    BuildLawful (fun a => AllIn a block) (fun a words => AllIn a words ∧ words.size = 64)
      (messageSchedule block) := by
  unfold messageSchedule
  let Inv1 (a : List Cell) (rem : List Nat) (words : Array Word) : Prop :=
    AllIn a block ∧ (∀ w ∈ words.toList, WordIn 8 a w) ∧
    words.size + rem.length = 16 ∧ ∀ i ∈ rem, i < 16
  refine buildLawful_bind (Mid := fun a words16 => Inv1 a [] words16) ?_ fun words16 => ?_
  · refine buildLawful_forIn_range [:16] Inv1
      (fun _ hb => ⟨hb, fun _ h => by simp at h,
        by simp [Std.Legacy.Range.size],
        fun i hi => by
          change i ∈ List.range' 0 [:16].size 1 at hi
          rw [List.mem_range'_1] at hi
          simpa [Std.Legacy.Range.size] using hi.2⟩)
      (fun i rest words => ?_)
      (fun _ _ h => h)
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_frame (buildLawful_prepareMessage #[block[i]!])
          (Frame := fun a => Inv1 a (i :: rest) words)
          (fun hsub ⟨hb, hw, hs, hbd⟩ =>
            ⟨allIn_mono hsub hb, fun w h => wordIn_mono hsub (hw w h), hs, hbd⟩))
        (fun _ h => ⟨h, fun c hc => by
          simp only [List.mem_singleton] at hc
          rw [hc]
          exact allIn_getElem! h.1 (by have := h.2.2.2 i List.mem_cons_self; omega)⟩)
        (fun _ _ h => h))
      fun w => buildLawful_pure fun _ ⟨⟨hb, hw, hs, hbd⟩, hwc⟩ =>
        ⟨hb, fun x hx => by
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          exact hx.elim (hw x) (fun h => h ▸ hwc),
          by simp only [Array.size_push, List.length_cons] at hs ⊢; omega,
          fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  · let Inv2 (a : List Cell) (rem : List Nat) (words : Array Word) : Prop :=
      (∀ w ∈ words.toList, WordIn 8 a w) ∧
      16 ≤ words.size ∧ words.size ≤ 64 ∧ rem = List.range' words.size (64 - words.size)
    refine buildLawful_bind (Mid := fun a words => Inv2 a [] words) ?_
      (fun words => buildLawful_pure fun _ ⟨hw, _, h64, hrem⟩ => by
        have hsz64 : words.size = 64 := by
          by_contra hne
          have hpos : 64 - words.size = (63 - words.size) + 1 := by omega
          rw [hpos, List.range'_succ] at hrem
          cases hrem
        refine ⟨?_, by simpa [Array.size_map] using hsz64⟩
        intro c hc
        simp only [Array.toList_map, List.mem_map] at hc
        rcases hc with ⟨w, hwmem, rfl⟩
        exact (hw w hwmem).1.1)
    refine buildLawful_forIn_range [16:64] Inv2
      (fun _ ⟨_, hw, hsz16, _⟩ => by
        have h16 : words16.size = 16 := by simpa using hsz16
        exact ⟨hw, by omega, by omega, by simp [h16, Std.Legacy.Range.size]⟩)
      (fun i rest words => ?_)
      (fun _ _ h => h)
    have hcons : ∀ {a}, Inv2 a (i :: rest) words →
        i = words.size ∧ 16 ≤ words.size ∧ words.size < 64 ∧
        rest = List.range' (words.size + 1) (64 - (words.size + 1)) := by
      intro a ⟨_, h16, h64, hrem⟩
      have hlt : words.size < 64 := by
        by_contra hge
        have h0 : 64 - words.size = 0 := by omega
        rw [h0] at hrem
        cases hrem
      have hsub : 64 - words.size = (64 - (words.size + 1)) + 1 := by omega
      rw [hsub, List.range'_succ] at hrem
      injection hrem with hi hrest
      exact ⟨hi, h16, hlt, hrest⟩
    have hInv2Mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Inv2 a (i :: rest) words → Inv2 b (i :: rest) words :=
      fun hsub ⟨hw, h16, h64, hrem⟩ =>
        ⟨fun w h => wordIn_mono hsub (hw w h), h16, h64, hrem⟩
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_frame (buildLawful_sigma "σ₀(W)" 9 words[i - 15]! _ _) hInv2Mono)
        (fun _ h => ⟨h, by
          have ⟨hi, h16, hlt, _⟩ := hcons h
          rw [getElem!_pos words (i - 15) (by omega)]
          exact h.1 _ (Array.getElem_mem_toList (by omega))⟩)
        (fun _ _ h => h)) fun s0 => ?_
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_frame (buildLawful_sigma "σ₁(W)" 10 words[i - 2]! _ _)
          (Frame := fun a => Inv2 a (i :: rest) words ∧ s0.cell ∈ a)
          (fun hsub ⟨hi2, hs0⟩ => ⟨hInv2Mono hsub hi2, hsub _ hs0⟩))
        (fun _ ⟨h, hs0⟩ => ⟨⟨h, hs0⟩, by
          have ⟨hi, h16, hlt, _⟩ := hcons h
          rw [getElem!_pos words (i - 2) (by omega)]
          exact h.1 _ (Array.getElem_mem_toList (by omega))⟩)
        (fun _ _ h => h)) fun s1 => ?_
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_frame (buildLawful_prepareMessage #[words[i - 16]!.combined.plain, words[i - 7]!.combined.plain, s0, s1])
          (Frame := fun a => (Inv2 a (i :: rest) words ∧ s0.cell ∈ a) ∧ s1.cell ∈ a)
          (fun hsub ⟨⟨hi2, hs0⟩, hs1⟩ => ⟨⟨hInv2Mono hsub hi2, hsub _ hs0⟩, hsub _ hs1⟩))
        (fun _ ⟨⟨h, hs0⟩, hs1⟩ => ⟨⟨⟨h, hs0⟩, hs1⟩, by
          have ⟨hi, h16, hlt, _⟩ := hcons h
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl
          · rw [getElem!_pos words (i - 16) (by omega)]
            exact (h.1 _ (Array.getElem_mem_toList (by omega))).1.1
          · rw [getElem!_pos words (i - 7) (by omega)]
            exact (h.1 _ (Array.getElem_mem_toList (by omega))).1.1
          · exact hs0
          · exact hs1⟩)
        (fun _ _ h => h)) fun w =>
      buildLawful_pure fun _ ⟨⟨⟨h, _⟩, _⟩, hwc⟩ => by
        have ⟨hi, h16, hlt, hrest⟩ := hcons h
        refine ⟨fun x hx => ?_, by simp; omega, by simp; omega, by simpa using hrest⟩
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (h.1 x) (fun heq => heq ▸ hwc)

private theorem buildLawful_compressionRound (state : Compression) (k : Nat) (w : WitnessCircuit.Cell) :
    BuildLawful (fun a => CompressionIn a state ∧ w.cell ∈ a)
      (fun a next => CompressionIn a next)
      (compressionRound state k w) := by
  unfold compressionRound bigSigma0 bigSigma1 WitnessCircuit.prepareA WitnessCircuit.prepareE
  let Q (a : List Cell) : Prop := CompressionIn a state ∧ w.cell ∈ a
  have hQmono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q a → Q b :=
    fun hsub ⟨hs, hw⟩ => ⟨compressionIn_mono hsub hs, hsub _ hw⟩
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant k) hQmono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun kcell => ?_
  let Q1 (a : List Cell) : Prop := Q a ∧ kcell.cell ∈ a
  have hQ1mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q1 a → Q1 b :=
    fun hsub ⟨hq, hk⟩ => ⟨hQmono hsub hq, hsub _ hk⟩
  refine buildLawful_bind (buildLawful_weaken (buildLawful_frame (buildLawful_sigma "Σ₀(A)" 7 state.a _ _) hQ1mono)
    (fun _ h => ⟨h, h.1.1.1⟩) (fun _ _ h => h)) fun s0 => ?_
  let Q2 (a : List Cell) : Prop := Q1 a ∧ s0.cell ∈ a
  have hQ2mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q2 a → Q2 b :=
    fun hsub ⟨hq1, hs0⟩ => ⟨hQ1mono hsub hq1, hsub _ hs0⟩
  refine buildLawful_bind (buildLawful_weaken
    (buildLawful_frame (buildLawful_majority state.a.combined.spread state.b.spread state.c.spread) hQ2mono)
    (fun _ h => ⟨h, h.1.1.1.1.1.2, h.1.1.1.2.1.2, h.1.1.1.2.2.1.2⟩)
    (fun _ _ h => h)) fun maj => ?_
  let Q3 (a : List Cell) : Prop := Q2 a ∧ maj.cell ∈ a
  have hQ3mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q3 a → Q3 b :=
    fun hsub ⟨hq2, hm⟩ => ⟨hQ2mono hsub hq2, hsub _ hm⟩
  refine buildLawful_bind (buildLawful_weaken (buildLawful_frame (buildLawful_sigma "Σ₁(E)" 8 state.e _ _) hQ3mono)
    (fun _ h => ⟨h, h.1.1.1.1.2.2.2.2.1⟩) (fun _ _ h => h)) fun s1 => ?_
  let Q4 (a : List Cell) : Prop := Q3 a ∧ s1.cell ∈ a
  have hQ4mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q4 a → Q4 b :=
    fun hsub ⟨hq3, hs1⟩ => ⟨hQ3mono hsub hq3, hsub _ hs1⟩
  refine buildLawful_bind (buildLawful_weaken
    (buildLawful_frame (buildLawful_choice state.e.combined.spread state.f.spread state.g.spread) hQ4mono)
    (fun _ h => ⟨h, h.1.1.1.1.1.2.2.2.2.1.1.2, h.1.1.1.1.1.2.2.2.2.2.1.2,
      h.1.1.1.1.1.2.2.2.2.2.2.1.2⟩)
    (fun _ _ h => h)) fun ch => ?_
  let Q5 (a : List Cell) : Prop := Q4 a ∧ ch.cell ∈ a
  have hQ5mono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q5 a → Q5 b :=
    fun hsub ⟨hq4, hch⟩ => ⟨hQ4mono hsub hq4, hsub _ hch⟩
  refine buildLawful_bind (buildLawful_weaken
    (buildLawful_frame (buildLawful_prepare "decompose A in 10-9-11-2" 12 #[10, 9, 11, 2, 0]
      #[state.h, s1, ch, kcell, w, s0, maj]) hQ5mono)
    (fun _ ⟨⟨⟨⟨⟨⟨hs, hw⟩, hk⟩, hs0⟩, hmaj⟩, hs1⟩, hch⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨hs, hw⟩, hk⟩, hs0⟩, hmaj⟩, hs1⟩, hch⟩, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs.2.2.2.2.2.2.2
        · exact hs1
        · exact hch
        · exact hk
        · exact hw
        · exact hs0
        · exact hmaj⟩)
    (fun _ _ h => h)) fun a => ?_
  let Q6 (a' : List Cell) : Prop := Q5 a' ∧ WordIn 5 a' a
  have hQ6mono : ∀ {x y}, (∀ z ∈ x, z ∈ y) → Q6 x → Q6 y :=
    fun hsub ⟨hq5, ha⟩ => ⟨hQ5mono hsub hq5, wordIn_mono hsub ha⟩
  refine buildLawful_bind (buildLawful_weaken
    (buildLawful_frame (buildLawful_prepare "decompose E in 7-12-2-5-6" 13 #[7, 12, 2, 5, 6]
      #[state.d, state.h, s1, ch, kcell, w]) hQ6mono)
    (fun _ ⟨⟨⟨⟨⟨⟨⟨hs, hw⟩, hk⟩, hs0⟩, hmaj⟩, hs1⟩, hch⟩, ha⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨⟨hs, hw⟩, hk⟩, hs0⟩, hmaj⟩, hs1⟩, hch⟩, ha⟩, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs.2.2.2.1
        · exact hs.2.2.2.2.2.2.2
        · exact hs1
        · exact hch
        · exact hk
        · exact hw⟩)
    (fun _ _ h => h)) fun e =>
    buildLawful_pure fun _ ⟨⟨⟨⟨⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ha⟩, he⟩ =>
      ⟨⟨ha.1, ha.2.1, Nat.le_trans (by decide) ha.2.2⟩,
        hs.1.1, hs.2.1, hs.2.2.1.1, he, hs.2.2.2.2.1.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1.1⟩

private theorem buildLawful_addStates (initial final : Compression) :
    BuildLawful (fun a => CompressionIn a initial ∧ CompressionIn a final)
      (fun a digest => AllIn a digest)
      (addStates initial final) := by
  unfold addStates WitnessCircuit.prepareA WitnessCircuit.prepareE
  have hplain : ∀ {a} {s : Compression}, CompressionIn a s → AllIn a (plainState s) := by
    intro a s hs c hc
    simp only [plainState, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs.1.1.1
    · exact hs.2.1.1
    · exact hs.2.2.1.1
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2.1.1.1
    · exact hs.2.2.2.2.2.1.1
    · exact hs.2.2.2.2.2.2.1.1
    · exact hs.2.2.2.2.2.2.2
  let Inv (a : List Cell) (rem : List Nat) (res : Array WitnessCircuit.Cell) : Prop :=
    AllIn a (plainState initial) ∧ AllIn a (plainState final) ∧ AllIn a res ∧ ∀ i ∈ rem, i < 8
  refine buildLawful_bind (Mid := fun a res => Inv a [] res) ?_
    (fun res => buildLawful_pure fun _ ⟨_, _, hres, _⟩ => hres)
  refine buildLawful_forIn_range [:8] Inv
    (fun _ ⟨hi, hf⟩ => ⟨hplain hi, hplain hf, allIn_empty _, fun i hi => by
      change i ∈ List.range' 0 [:8].size 1 at hi
      rw [List.mem_range'_1] at hi
      simpa [Std.Legacy.Range.size] using hi.2⟩)
    (fun i rest res => ?_)
    (fun _ _ h => h)
  have hInvMono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Inv a (i :: rest) res → Inv b (i :: rest) res :=
    fun hsub ⟨h1, h2, h3, hbd⟩ => ⟨allIn_mono hsub h1, allIn_mono hsub h2, allIn_mono hsub h3, hbd⟩
  have hpair : ∀ {a}, Inv a (i :: rest) res →
      AllIn a #[(plainState initial)[i]!, (plainState final)[i]!] := by
    intro a ⟨h1, h2, _, hbd⟩ c hc
    have hi : i < 8 := hbd i List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact allIn_getElem! h1 (by simpa [plainState] using hi)
    · exact allIn_getElem! h2 (by simpa [plainState] using hi)
  split
  · refine buildLawful_bind
      (buildLawful_weaken (buildLawful_frame (buildLawful_prepare _ _ _ _) hInvMono)
        (fun _ h => ⟨h, hpair h⟩) (fun _ _ h => h)) fun w =>
      buildLawful_pure fun _ ⟨⟨h1, h2, h3, hbd⟩, hw⟩ =>
        ⟨h1, h2, allIn_push h3 hw.1.1, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  · refine buildLawful_bind
      (buildLawful_weaken (buildLawful_frame (buildLawful_prepare _ _ _ _) hInvMono)
        (fun _ h => ⟨h, hpair h⟩) (fun _ _ h => h)) fun w =>
      buildLawful_pure fun _ ⟨⟨h1, h2, h3, hbd⟩, hw⟩ =>
        ⟨h1, h2, allIn_push h3 hw.1.1, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩

private theorem buildLawful_wordToBytes (word : WitnessCircuit.Cell) :
    BuildLawful (fun a => word.cell ∈ a) (fun a out => AllIn a out) (wordToBytes word) := by
  unfold wordToBytes
  refine buildLawful_bind
    (buildLawful_region "decompose core"
      (regionLawful_weaken
        (regionLawful_frame (regionLawful_wordToBytesRegion word) (Frame := fun a => word.cell ∈ a)
          (fun hsub h => hsub _ h))
        (fun _ h => And.intro h h) (fun _ _ h => h))
      (fun hsub h => And.intro (hsub _ h.1) (And.intro (hsub _ h.2.1) (allIn_mono hsub h.2.2))))
      fun pair => ?_
  refine buildLawful_bind
    (buildLawful_region "copy" (regionLawful_constrainEqual word pair.1 (P := fun a => AllIn a pair.2))
      (fun hsub h => allIn_mono hsub h)) fun _ =>
    buildLawful_pure fun _ hall c hc => by
      simp only [Array.toList_reverse, List.mem_reverse] at hc
      exact hall c hc

private theorem buildLawful_dep {α : Type} {P : Prop} {Pre : List Cell → Prop}
    {Post : List Cell → α → Prop} {m : Build α} (h : P → BuildLawful Pre Post m) :
    BuildLawful (fun a => Pre a ∧ P) Post m :=
  fun cache self a hc ⟨hpre, hp⟩ => h hp cache self a hc hpre

private theorem expose_readsAssigned (outputs : Array WitnessCircuit.Cell) (self : RegionIndex)
    (available : List Cell) (hout : AllIn available outputs) :
    ((Semantics.Preimage.expose outputs).operations self).AssignedFrom RegionOperation.Consumes self available := by
  rw [Semantics.Preimage.expose_operations]
  suffices ∀ (xs : List Nat), (∀ i ∈ xs, i < outputs.size) →
      Operations.AssignedFrom RegionOperation.Consumes self available
        (xs.map fun i => Operation.constrainInstance outputs[i]!.cell ⟨1⟩ i) from
    this (List.range outputs.size) (fun _ h => List.mem_range.mp h)
  intro xs hxs
  induction xs with
  | nil => exact .nil self available
  | cons i rest ih =>
    simp only [List.map_cons, Operations.assignedFrom_constrainInstance_iff]
    exact ⟨allIn_getElem! hout (hxs i List.mem_cons_self),
      ih fun j hj => hxs j (List.mem_cons_of_mem _ hj)⟩

private theorem tables_readsAssigned (self : RegionIndex) (available : List Cell) :
    (Semantics.Preimage.tables.operations self).AssignedFrom RegionOperation.Consumes self available := by
  simp only [Semantics.Preimage.tables, shaTables, circuit_norm,
    Operations.assignedFrom_loadTable_iff, Operations.assignedFrom_nil_iff]


/-! ## The body at any length -/

private theorem buildLawful_assignBytes_mb (n : Nat) :
    BuildLawful (fun _ => True) (fun a bytes => AllIn a bytes ∧ bytes.size = n)
      (MultiBlock.WitnessCircuit.assignBytes (MultiBlock.Preimage.privatePrograms n)) := by
  unfold MultiBlock.WitnessCircuit.assignBytes
  let Inv (a : List Cell) (rem : List (WitgenIR F 1)) (bytes : Array WitnessCircuit.Cell) : Prop :=
    AllIn a bytes ∧ bytes.size + rem.length = n ∧
    ∀ prog ∈ rem, ∃ e : FExpr F, prog = .ofFExpr e ∧ FExprSupported a e
  refine buildLawful_bind (Mid := fun a bytes => Inv a [] bytes) ?_
    (fun bytes => buildLawful_pure fun _ ⟨hall, hsz, _⟩ => ⟨hall, by simpa using hsz⟩)
  refine buildLawful_forIn_array (MultiBlock.Preimage.privatePrograms n).toArray Inv
    (fun _ _ => by
      refine ⟨allIn_empty _, by simp, ?_⟩
      intro prog hprog
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hprog
      have hi24 : i < n := by simpa using hi
      have hget : (MultiBlock.Preimage.privatePrograms n).toArray.toList[i] =
          Witgen.WitgenIROver.ofFExpr (.hintGet Semantics.Preimage.hintKey n (.const 0) ⟨i, hi24⟩) := by
        change (MultiBlock.Preimage.privatePrograms n)[i] = _
        simp [MultiBlock.Preimage.privatePrograms]
      exact ⟨.hintGet Semantics.Preimage.hintKey n (.const 0) ⟨i, hi24⟩, hget, fun _ hc => nomatch hc⟩)
    (fun program rest bytes => ?_)
    (fun _ _ h => h)
  have hInvMono : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Inv a (program :: rest) bytes →
      Inv b (program :: rest) bytes :=
    fun hsub ⟨hall, hsz, hrem⟩ =>
      ⟨allIn_mono hsub hall, hsz, fun p hp =>
        let ⟨e', hp', he'⟩ := hrem p hp
        ⟨e', hp', fExprSupported_mono hsub he'⟩⟩
  refine buildLawful_bind
    (buildLawful_region "assign_many_small"
      (Pre := fun a => Inv a (program :: rest) bytes)
      (Post := fun a c => Inv a (program :: rest) bytes ∧ c.cell ∈ a)
      (by
        intro self a hinv
        obtain ⟨e, heq, _⟩ := hinv.2.2 program List.mem_cons_self
        have hbody : RegionLawful (fun a => Inv a (.ofFExpr e :: rest) bytes)
            (fun a c => Inv a (.ofFExpr e :: rest) bytes ∧ c.cell ∈ a)
            (do enable 3 0; let _ ← assignFixed ⟨10⟩ 0 8; assignAdvice ⟨1⟩ 0 (.ofFExpr e)) := by
          have hInvMono' : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Inv a (.ofFExpr e :: rest) bytes →
              Inv b (.ofFExpr e :: rest) bytes := by
            rw [← heq]; exact hInvMono
          exact regionLawful_bind (regionLawful_enable 3 0) fun _ =>
            regionLawful_bind
              (regionLawful_weaken (regionLawful_frame (regionLawful_assignFixed ⟨10⟩ 0 8) hInvMono')
                (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)) fun _ =>
            regionLawful_weaken
              (regionLawful_frame (regionLawful_assignAdvice ⟨1⟩ 0 e) hInvMono')
              (fun _ h => ⟨h,
                let ⟨e', hp', he'⟩ := h.2.2 (.ofFExpr e) List.mem_cons_self
                by cases hp'; exact he'⟩)
              (fun _ _ h => h)
        subst heq
        exact hbody self a hinv)
      (fun hsub ⟨hinv, hc⟩ => ⟨hInvMono hsub hinv, hsub _ hc⟩))
    fun c => buildLawful_pure fun _ ⟨⟨hall, hsz, hrem⟩, hc⟩ =>
      ⟨allIn_push hall hc,
        by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega,
        fun p hp => hrem p (List.mem_cons_of_mem _ hp)⟩

private theorem buildLawful_pad_mb (n : Nat) (bytes : Array WitnessCircuit.Cell) (hsz : bytes.size = n) :
    BuildLawful (fun a => AllIn a bytes) (fun a out => AllIn a out ∧ out.size = 64 * MultiBlock.Spec.blockCount n)
      (MultiBlock.WitnessCircuit.pad bytes) := by
  unfold MultiBlock.WitnessCircuit.pad
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_frame (buildLawful_constant 128) (Frame := fun a => AllIn a bytes) allIn_mono)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun one => ?_
  refine buildLawful_bind
    (buildLawful_weaken (buildLawful_constant 0 |> fun h => buildLawful_frame h
      (Frame := fun a => AllIn a bytes ∧ one.cell ∈ a)
      (fun hsub ⟨hb, h1⟩ => ⟨allIn_mono hsub hb, hsub _ h1⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun zero => ?_
  let Inv (a : List Cell) (rem : List Nat) (out : Array WitnessCircuit.Cell) : Prop :=
    AllIn a out ∧ out.size + rem.length = 64 * MultiBlock.Spec.blockCount n
  refine buildLawful_bind (Mid := fun a out => Inv a [] out) ?_
    (fun out => buildLawful_pure fun _ ⟨hall, hs⟩ => ⟨hall, by simpa using hs⟩)
  refine buildLawful_forIn_array (MultiBlock.WitnessCircuit.lengthBytes (8 * bytes.size)) Inv
    (fun _ ⟨⟨hb, h1⟩, h0⟩ =>
      ⟨allIn_append (allIn_push hb h1) (allIn_replicate _ h0), by
        simp only [Array.size_append, Array.size_push, Array.size_replicate, hsz,
          MultiBlock.WitnessCircuit.lengthBytes, MultiBlock.WitnessCircuit.zeroCount, MultiBlock.Spec.blockCount,
          MultiBlock.Spec.zeroCount, List.length_cons, List.length_nil, Array.toList_map,
          List.length_map]
        omega⟩)
    (fun b rest out => ?_)
    (fun _ _ h => h)
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_constant b)
        (Frame := fun a => Inv a (b :: rest) out)
        (fun hsub ⟨hall, hs⟩ => ⟨allIn_mono hsub hall, hs⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h))
    fun c => buildLawful_pure fun _ ⟨⟨hall, hs⟩, hc⟩ =>
      ⟨allIn_push hall hc, by simp only [Array.size_push, List.length_cons] at hs ⊢; omega⟩

private theorem plainIn {a : List Cell} {s : Compression} (hs : CompressionIn a s) :
    AllIn a (plainState s) := by
  intro c hc
  simp only [plainState, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.1.1.1
  · exact hs.2.1.1
  · exact hs.2.2.1.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2.1.1.1
  · exact hs.2.2.2.2.2.1.1
  · exact hs.2.2.2.2.2.2.1.1
  · exact hs.2.2.2.2.2.2.2

/-- One `CompressionState::add` preparation, keeping the words prepared so far. -/
private theorem addStep {β : Type} (Q : List Cell → Prop)
    (hQ : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q a → Q b) (ws : List Word)
    (name : String) (selector : Nat) (widths : Array Nat) (hw : widths.size = 5)
    (summands : Array WitnessCircuit.Cell) (hsum : ∀ {a}, Q a → AllIn a summands)
    {Post : List Cell → β → Prop} {k : Word → Build β}
    (hk : ∀ w, BuildLawful (fun a => Q a ∧ ∀ v ∈ w :: ws, WordIn 5 a v) Post (k w)) :
    BuildLawful (fun a => Q a ∧ ∀ v ∈ ws, WordIn 5 a v) Post
      (WitnessCircuit.prepare name selector widths summands >>= k) := by
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_prepare name selector widths summands)
        (Frame := fun a => Q a ∧ ∀ v ∈ ws, WordIn 5 a v)
        (fun hsub ⟨hq, hv⟩ => ⟨hQ hsub hq, fun v hm => wordIn_mono hsub (hv v hm)⟩))
      (fun _ h => ⟨h, hsum h.1⟩) (fun _ _ h => h)) fun w => ?_
  refine buildLawful_weaken (hk w) (fun _ ⟨⟨hq, hv⟩, hw'⟩ => ⟨hq, ?_⟩) (fun _ _ h => h)
  intro v hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [← hw]; exact hw'
  · exact hv v hm

private theorem buildLawful_addStatesFull (initial final : Compression) :
    BuildLawful (fun a => CompressionIn a initial ∧ CompressionIn a final)
      (fun a out => CompressionIn a out) (MultiBlock.WitnessCircuit.addStatesFull initial final) := by
  unfold MultiBlock.WitnessCircuit.addStatesFull WitnessCircuit.prepareA WitnessCircuit.prepareE
  let Q (a : List Cell) : Prop := AllIn a (plainState initial) ∧ AllIn a (plainState final)
  have hQ : ∀ {a b}, (∀ c ∈ a, c ∈ b) → Q a → Q b :=
    fun hsub ⟨h1, h2⟩ => ⟨allIn_mono hsub h1, allIn_mono hsub h2⟩
  have pair : ∀ (i : Nat), i < 8 → ∀ {a}, Q a →
      AllIn a #[(plainState initial)[i]!, (plainState final)[i]!] := by
    intro i hi a ⟨h1, h2⟩ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact allIn_getElem! h1 (by simpa [plainState] using hi)
    · exact allIn_getElem! h2 (by simpa [plainState] using hi)
  refine buildLawful_weaken (Pre := fun a => Q a ∧ ∀ v ∈ ([] : List Word), WordIn 5 a v) ?_
    (fun _ ⟨hi, hf⟩ => ⟨⟨plainIn hi, plainIn hf⟩, fun _ h => nomatch h⟩) (fun _ _ h => h)
  refine addStep Q hQ [] _ _ _ rfl _ (pair 0 (by decide)) fun wa => ?_
  refine addStep Q hQ [wa] _ _ _ rfl _ (pair 1 (by decide)) fun wb => ?_
  refine addStep Q hQ [wb, wa] _ _ _ rfl _ (pair 2 (by decide)) fun wc => ?_
  refine addStep Q hQ [wc, wb, wa] _ _ _ rfl _ (pair 3 (by decide)) fun wd => ?_
  refine addStep Q hQ [wd, wc, wb, wa] _ _ _ rfl _ (pair 4 (by decide)) fun we => ?_
  refine addStep Q hQ [we, wd, wc, wb, wa] _ _ _ rfl _ (pair 5 (by decide)) fun wf => ?_
  refine addStep Q hQ [wf, we, wd, wc, wb, wa] _ _ _ rfl _ (pair 6 (by decide)) fun wg => ?_
  refine addStep Q hQ [wg, wf, we, wd, wc, wb, wa] _ _ _ rfl _ (pair 7 (by decide)) fun wh => ?_
  refine buildLawful_pure fun _ ⟨_, hv⟩ => ?_
  have get : ∀ v, v ∈ [wh, wg, wf, we, wd, wc, wb, wa] → WordIn 5 _ v := hv
  have ha := get wa (by simp)
  have hb := get wb (by simp)
  have hc := get wc (by simp)
  have hd := get wd (by simp)
  have he := get we (by simp)
  have hf := get wf (by simp)
  have hg := get wg (by simp)
  have hh := get wh (by simp)
  exact ⟨⟨ha.1, ha.2.1, by show 4 ≤ wa.limbs.size; have := ha.2.2; omega⟩, hb.1, hc.1, hd.1.1, he,
    hf.1, hg.1, hh.1.1⟩

private theorem buildLawful_compress (state : Compression) (block : Array WitnessCircuit.Cell)
    (hsz : block.size = 16) :
    BuildLawful (fun a => CompressionIn a state ∧ AllIn a block) (fun a next => CompressionIn a next)
      (MultiBlock.WitnessCircuit.compress state block) := by
  unfold MultiBlock.WitnessCircuit.compress
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_messageSchedule block hsz)
        (Frame := fun x => CompressionIn x state) compressionIn_mono)
      (fun _ h => h) (fun _ _ h => h)) fun words => ?_
  let RoundInv (a : List Cell) (rem : List Nat) (current : Compression) : Prop :=
    CompressionIn a state ∧ AllIn a words ∧ words.size = 64 ∧ CompressionIn a current ∧
    ∀ i ∈ rem, i < 64
  refine buildLawful_bind (Mid := fun a current => CompressionIn a state ∧ CompressionIn a current)
    ?_ fun current => buildLawful_addStatesFull state current
  refine buildLawful_forIn_range [:64] RoundInv
    (fun _ ⟨hs, hw, hsz⟩ => ⟨hs, hw, hsz, hs, fun i hi => by
      change i ∈ List.range' 0 [:64].size 1 at hi
      rw [List.mem_range'_1] at hi
      simpa [Std.Legacy.Range.size] using hi.2⟩)
    (fun i rest current => ?_)
    (fun _ _ ⟨hs, _, _, hc, _⟩ => ⟨hs, hc⟩)
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame (buildLawful_compressionRound current Synthesis.roundConstants[i]! words[i]!)
        (Frame := fun a => CompressionIn a state ∧ AllIn a words ∧ words.size = 64 ∧
          ∀ j ∈ i :: rest, j < 64)
        (fun hsub ⟨hs, hw, hsz, hbd⟩ => ⟨compressionIn_mono hsub hs, allIn_mono hsub hw, hsz, hbd⟩))
      (fun _ ⟨hs, hw, hsz, hc, hbd⟩ =>
        ⟨⟨hs, hw, hsz, hbd⟩, hc, allIn_getElem! hw (by have := hbd i List.mem_cons_self; omega)⟩)
      (fun _ _ h => h))
    fun next => buildLawful_pure fun _ ⟨⟨hs, hw, hsz, hbd⟩, hnext⟩ =>
      ⟨hs, hw, hsz, hnext, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩

private theorem allIn_extract {a : List Cell} {cells : Array WitnessCircuit.Cell} (h : AllIn a cells)
    (start stop : Nat) : AllIn a (cells.extract start stop) := by
  intro c hc
  simp only [Array.toList_extract, List.extract_eq_drop_take] at hc
  exact h c (List.mem_of_mem_drop (List.mem_of_mem_take hc))

private theorem buildLawful_body_mb (n : Nat) :
    BuildLawful (fun _ => True) (fun a out => AllIn a out)
      (MultiBlock.WitnessCircuit.body (MultiBlock.Preimage.privatePrograms n)) := by
  unfold MultiBlock.WitnessCircuit.body
  refine buildLawful_bind (buildLawful_assignBytes_mb n) fun bytes => ?_
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_frame buildLawful_initialState
        (Frame := fun a => AllIn a bytes ∧ bytes.size = n)
        (fun hsub ⟨hb, hs⟩ => ⟨allIn_mono hsub hb, hs⟩))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h)) fun initial => ?_
  refine buildLawful_bind
    (buildLawful_weaken
      (buildLawful_dep (P := bytes.size = n) fun hsz =>
        buildLawful_frame (buildLawful_pad_mb n bytes hsz)
          (Frame := fun x => CompressionIn x initial) compressionIn_mono)
      (fun _ ⟨⟨hb, hsz⟩, hinit⟩ => ⟨⟨hinit, hb⟩, hsz⟩)
      (fun _ _ h => h)) fun padded => ?_
  let BlockInv (a : List Cell) (rem : List Nat) (state : Compression) : Prop :=
    AllIn a padded ∧ padded.size = 64 * MultiBlock.Spec.blockCount n ∧ CompressionIn a state ∧
      ∀ b ∈ rem, b < MultiBlock.Spec.blockCount n
  refine buildLawful_bind (Mid := fun a state => CompressionIn a state) ?_ fun state => ?_
  · refine buildLawful_forIn_range [:padded.size / 64] BlockInv
      (fun _ ⟨hinit, hp, hsz⟩ => ⟨hp, hsz, hinit, fun b hb => by
        change b ∈ List.range' 0 [:padded.size / 64].size 1 at hb
        rw [List.mem_range'_1] at hb
        have : b < padded.size / 64 := by simpa [Std.Legacy.Range.size] using hb.2
        rw [hsz] at this
        omega⟩)
      (fun b rest state => ?_)
      (fun _ _ ⟨_, _, hs, _⟩ => hs)
    have slice : ∀ {a}, BlockInv a (b :: rest) state →
        AllIn a (padded.extract (64 * b) (64 * b + 64)) ∧
          (padded.extract (64 * b) (64 * b + 64)).size = 64 := by
      intro a ⟨hp, hsz, _, hbd⟩
      have hb := hbd b List.mem_cons_self
      exact ⟨allIn_extract hp _ _, by simp [hsz]; omega⟩
    have hInvMono : ∀ {a a'}, (∀ c ∈ a, c ∈ a') → BlockInv a (b :: rest) state →
        BlockInv a' (b :: rest) state :=
      fun hsub ⟨hp, hsz, hs, hbd⟩ => ⟨allIn_mono hsub hp, hsz, compressionIn_mono hsub hs, hbd⟩
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_dep (P := (padded.extract (64 * b) (64 * b + 64)).size = 64) fun hsz =>
          buildLawful_frame (buildLawful_blockFromBytes _ hsz)
            (Frame := fun a => BlockInv a (b :: rest) state) hInvMono)
        (fun _ h => ⟨⟨h, (slice h).1⟩, (slice h).2⟩) (fun _ _ h => h)) fun block => ?_
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_dep (P := block.size = 16) fun hsz =>
          buildLawful_frame (buildLawful_compress state block hsz)
            (Frame := fun a => BlockInv a (b :: rest) state) hInvMono)
        (fun _ ⟨h, hblock, hsz⟩ => ⟨⟨h, h.2.2.1, hblock⟩, hsz⟩) (fun _ _ h => h)) fun next => ?_
    exact buildLawful_pure fun _ ⟨⟨hp, hsz, _, hbd⟩, hnext⟩ =>
      ⟨hp, hsz, hnext, fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  · let OutInv (a : List Cell) (rem : List WitnessCircuit.Cell) (outputs : Array WitnessCircuit.Cell) :
        Prop := (∀ w ∈ rem, w.cell ∈ a) ∧ AllIn a outputs
    refine buildLawful_bind (Mid := fun a outputs => AllIn a outputs) ?_
      (fun outputs => buildLawful_pure fun _ h => h)
    refine buildLawful_forIn_array (plainState state) OutInv
      (fun _ hs => ⟨plainIn hs, allIn_empty _⟩)
      (fun word rest outputs => ?_)
      (fun _ _ h => h.2)
    refine buildLawful_bind
      (buildLawful_weaken
        (buildLawful_frame (buildLawful_wordToBytes word)
          (Frame := fun a => (∀ w ∈ rest, w.cell ∈ a) ∧ AllIn a outputs)
          (fun hsub ⟨hrem, hout⟩ => ⟨fun w hw => hsub _ (hrem w hw), allIn_mono hsub hout⟩))
        (fun _ ⟨hrem, hout⟩ =>
          ⟨⟨fun w hw => hrem w (List.mem_cons_of_mem _ hw), hout⟩, hrem word List.mem_cons_self⟩)
        (fun _ _ h => h))
      fun bs => buildLawful_pure fun _ ⟨⟨hrem, hout⟩, hbs⟩ =>
        ⟨hrem, allIn_append hout hbs⟩

/-- Every cell the data path and its tables copy or read is assigned earlier in
execution order, at any starting region. -/
theorem consumed (n : Nat) (self : RegionIndex) :
    ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).operations self ++
      Semantics.Preimage.tables.operations
        (self + ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).operations
          self).regionCount)).ConsumedCellsAssigned self [] := by
  have hbody := buildLawful_body_mb n [] self [] (fun _ h => nomatch h) trivial
  obtain ⟨hr, _, _, _⟩ := hbody
  rw [MultiBlock.Preimage.synthesize_operations]
  exact Operations.AssignedFrom.append hr (tables_readsAssigned _ _)

/-- With the digest published from cells of the synthesis's output, before the tables. -/
theorem consumed_published (n : Nat) (self m : RegionIndex) (cells : Array WitnessCircuit.Cell)
    (hcells : ∀ c ∈ cells.toList,
      c ∈ ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).output self).toList) :
    ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).operations self ++
      ((Semantics.Preimage.expose cells).operations m ++
        Semantics.Preimage.tables.operations
          (self + ((MultiBlock.WitnessCircuit.synthesize (MultiBlock.Preimage.privatePrograms n)).operations
            self).regionCount))).ConsumedCellsAssigned self [] := by
  have hbody := buildLawful_body_mb n [] self [] (fun _ h => nomatch h) trivial
  obtain ⟨hr, _, _, hout⟩ := hbody
  rw [MultiBlock.Preimage.synthesize_operations]
  refine Operations.AssignedFrom.append hr ?_
  have hexpose : ∀ k, (Semantics.Preimage.expose cells).operations m =
      (Semantics.Preimage.expose cells).operations k := by
    intro k; rw [Semantics.Preimage.expose_operations, Semantics.Preimage.expose_operations]
  rw [hexpose (self + ((MultiBlock.WitnessCircuit.body (MultiBlock.Preimage.privatePrograms n) [] ).operations
    self).regionCount)]
  refine Operations.AssignedFrom.append ?_ ?_
  · refine expose_readsAssigned _ _ _ fun c hc => ?_
    have := hcells c hc
    rw [MultiBlock.Preimage.synthesize_output] at this
    exact hout c this
  · rw [Semantics.Preimage.expose_operations]
    have zero : ∀ (xs : List Nat), Operations.regionCount
        (xs.map fun i => Operation.constrainInstance cells[i]!.cell ⟨1⟩ i : Operations F) = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [zero, Nat.add_zero]
    exact tables_readsAssigned _ _

end Midnight.SHA256.Semantics.Consumption
