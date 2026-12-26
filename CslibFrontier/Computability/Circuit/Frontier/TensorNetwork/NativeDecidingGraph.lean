/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCursorForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDemand

/-!
# Deciding a shrinking level from the incoming graph

One program for each degree exponent `j` and output degree `out` handles a level of a
shrinking block. It scans the incoming graph and the guessed payload words, and returns whether
the words decode to a child. On acceptance it also writes the child's slot records and returns
the child's layout. Its initial registers depend only on the public dimensions and the cursor.
A rejected payload needs no child witness, even when the family of children is empty.

## Main definitions

* `initial` places the public register arguments of the scan, admission and slot banks.
* `time` is the step budget on both verdicts.
* `Inputs` collects the facts about the incoming graph, widths, guesses and grid shapes.
* `Arithmetic` collects the word-size bounds for the admission and layout arithmetic.
* `Pass` is the contract of a deciding program.

## Main results

* `exists_builder`: a family of programs satisfies `Pass`. On acceptance the memory holds the
  rows of the decoded child, and the layout register holds the child's layout.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-- The graph-scan, admission and slot banks. -/
abbrev Registers (k : ℕ) := NativeOrdered.Registers k + 23 + 53 + NativeDecidingSlots.bankSize

/-- The register holding the admission verdict. -/
abbrev result (k : ℕ) : Fin (Registers k) :=
  Fin.castAdd _ (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result)

/-- The register holding the selected layout. -/
abbrev layout (k : ℕ) : Fin (Registers k) :=
  Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeDecidingSlots.layoutReg

/-- The initial registers hold only public addresses and dimensions. The memory is the
incoming memory. -/
@[expose] def initial {K : Type} (k : ℕ) (S : ShrinkGrid K) (c : Cursor) (n j r out shapes : ℕ)
    (mem : ℕ → ℕ) : Data (Registers k) :=
  let a := arena n j r out c.base
  let L : NativePayloadLevel.Tables := ⟨a.desc, c.guesses, shapes, a.desc + a.motifs * 4⟩
  ((NativePieceTable.initial k c.graph n j r c.base c.widths mem).banks
      (NativeGraphAdmission.regs S a.motifs L)).banks
    (NativeDecidingSlots.start n j r out L.widths (L.widths + a.motifs * 8) a.slots)

/-- The step budget of a whole deciding pass. It adds the slot pass on an accepted payload. -/
@[expose] def time (C n j r out : ℕ) (accepted : Bool) : ℕ :=
  NativeGraphAdmission.time C n j r + if accepted then
    51 * (bundleCount n j r * (3 * quarter (2 ^ j))) +
      106 * (n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r) + 66 else 2

/-- Facts about the incoming graph, widths, guesses and grid shapes. They do not depend on
the decoder's verdict. -/
structure Inputs {K : Type} (S : ShrinkGrid K) (c : Cursor) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (shapes : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The graph arrays lie below the base. -/
  allocated : c.graph.Allocated n (2 ^ j) c.base
  /-- The graph arrays hold the numbered graph of the step. -/
  holds : c.graph.Holds step mem
  /-- The width tape ends below the base. -/
  widthEnd : c.widths + arcCount n j r ≤ c.base
  /-- The width tape lists the incoming widths by arc number. -/
  widthAt : ∀ e, mem (c.widths + (arcNumber n _ _ e).val) = N.width e
  /-- The cursor bounds every incoming width. -/
  bounded : ∀ e, N.width e ≤ c.widthBound
  /-- The eight guess words of each motif end below the base. -/
  guessesEnd : c.guesses + bundleCount n j r * (3 * quarter (2 ^ j)) * 8 ≤ c.base
  /-- The grid shape table ends below the base. -/
  shapesEnd : shapes + (S.resolution + 1) * (S.resolution + 1) ≤ c.base
  /-- The grid shape table holds the shape bounds. -/
  shapesAt : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem

/-- Word-size bounds for the admission and layout arithmetic of one level whose incoming
widths are at most `R`. -/
structure Arithmetic {K : Type} (S : ShrinkGrid K) (w n j r R : ℕ) : Prop where
  /-- Bound on the side of the admission comparison with the negative rate numerator. -/
  lower : Fits w (31 * S.rate.den * (82 * ((R + 1) * S.fieldFactor) ^ 2) +
    80 * (-S.rate.num).toNat * (4 * R ^ 2))
  /-- Bound on the side of the admission comparison with the positive rate numerator. -/
  upper : Fits w (80 * S.rate.num.toNat * (4 * R ^ 2) + 80 * S.rate.den * S.allowance)
  /-- Bound on the layout scores. -/
  scores : Fits w (bundleCount n j r * (3 * quarter (2 ^ j)) *
    (41 * ((R + 1) * S.fieldFactor) ^ 2))

/-- The contract of a deciding program at every public dimension. It returns the decoder's
verdict on the guessed words. On acceptance it also writes the rows of the decoded child and
returns that child's layout. It never changes memory below the base. -/
@[expose] def Pass (k C : ℕ) (p : ℕ → ℕ → Code .exact (Registers k)) : Prop :=
  ∀ {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (c : Cursor) {n j r out out₀ shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ r}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (place : (i : I) → ShrinkVertexStep A (B i))
    (idx : S.GuessIndex (bundleCount n j r * (3 * quarter (2 ^ j))) I) (mem : ℕ → ℕ),
    let decoded := (PayloadCodec.ofIndex idx).read
      fun t col => mem (c.guesses + t.val * 8 + col.val)
    ∀ children : ∀ i, decoded = some i → NativeDecidingSlots.Child N place idx i,
    (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) →
    Inputs S c source N shapes mem → 0 < S.power → Arithmetic S w n j r c.widthBound →
    Fits w (arena n j r out c.base).rankBase → Fits w out → Fits w (2 ^ shrinkBits j r) →
    (∀ b, Fits w (mem b)) →
    ∃ z, ExecWithin w (p j out) (initial k S c n j r out shapes mem) z
        (time C n j r out decoded.isSome) ∧
      z.regs (result k) = decoded.isSome.toNat ∧
      (∀ i (hi : decoded = some i),
        Rows (place i) (arena n j r out c.base) (children i hi).term.width N z.mem ∧
          z.regs (layout k) = (place i).layout.toNat) ∧
      ∀ b < c.base, z.mem b = mem b

/-- The slot records of an accepted child, together with the descriptors and widths from the
graph scan, form the child's rows. -/
private theorem accepted_rows {K I : Type} [CommSemiring K] {S : ShrinkGrid K}
    {n j r out out₀ base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ r} {source : ShrinkVertexStep A B₀}
    {N : A.Network K} {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {place : (i : I) → ShrinkVertexStep A (B i)}
    {idx : S.GuessIndex (bundleCount n j r * (3 * quarter (2 ^ j))) I}
    {words : PayloadTape (bundleCount n j r * (3 * quarter (2 ^ j)))} {i : I}
    (hit : (PayloadCodec.ofIndex idx).read words = some i)
    (child : NativeDecidingSlots.Child N place idx i)
    (demands : ∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) {mem : ℕ → ℕ}
    (records : NativeDecidingSlots.records N place child (arena n j r out base).slots mem)
    (tape : ∀ (t : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) (col : Fin 8),
      let a := arena n j r out base
      let u := gridCopies (idx.demand t) S.resolution S.power
      mem (a.desc + a.motifs * 4 + t.val * 8 + col.val) = u * S.power +
        if words t col ≤ u * (S.shape (idx.direction t)).bound then words t col else 0)
    (ids : ∀ t : Fin (bundleCount n j r * (3 * quarter (2 ^ j))),
      mem ((arena n j r out base).desc + t.val * 4 + 2) =
        (arcNumber n _ _ (source.motifArc (source.motifAt t))).val)
    (demand : NativeGraphAdmission.DemandImage idx.demand (arena n j r out base).desc mem)
    (pieces : NativePieceTable.PieceImage source N (arena n j r out base).desc mem) :
    Rows (place i) (arena n j r out base) child.term.width N mem := by
  have matchRows := (PayloadCodec.ofIndex_read_eq_some idx words i).mp hit
  refine ⟨records, fun t => ?_, fun t col => ?_, ?_, pieces.of_step (place i)⟩
  · exact (ids t).trans (congrArg (fun e => (arcNumber n _ _ e).val)
      (source.motifArc_at_eq (place i) t))
  · obtain ⟨demandAt, payload⟩ := child.physical t
    exact (tape t col).trans (NativeGraphAdmission.accepted_width (place i) N child.term
      child.grid idx i t _ col _ (matchRows t) demandAt payload)
  · have agree : idx.demand = fun t => (relativeBundleOrder (place i).geometry).demandAt
        ((place i).inputNetwork N).width ((place i).motifAt t) :=
      funext fun t => (demands t).trans (demandAt_motifAt_congr source (place i) N t).symm
    exact agree ▸ demand

/-- The piece-mass bound of the graph scan, for a width bound that may be lowered to zero on an
empty graph. On a nonempty graph it follows from the score bound. -/
private theorem mass_bound {K : Type} {S : ShrinkGrid K} {w n j r R : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {N : A.Network K} (bounded : ∀ e, N.width e ≤ R)
    (power : 0 < S.power) (arithmetic : Arithmetic S w n j r R) :
    ∃ R', (∀ e, N.width e ≤ R') ∧ Fits w (quarter (2 ^ j) * R') ∧ Arithmetic S w n j r R' := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨0, fun e => by simpa using (arcNumber 0 _ _ e).isLt, arithmetic.scores.of_le (by simp),
      arithmetic.lower.of_le (by gcongr <;> exact Nat.zero_le _),
      arithmetic.upper.of_le (by gcongr; exact Nat.zero_le _),
      arithmetic.scores.of_le (by gcongr; exact Nat.zero_le _)⟩
  refine ⟨R, bounded, arithmetic.scores.of_le ?_, arithmetic⟩
  have count : 0 < bundleCount n j r :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
      (Nat.two_pow_pos _)
  have field : (R + 1) ≤ (R + 1) * S.fieldFactor :=
    Nat.le_mul_of_pos_right _ (power.trans_le (Nat.le_add_right _ _))
  have width : R ≤ 41 * ((R + 1) * S.fieldFactor) ^ 2 := by nlinarith
  calc quarter (2 ^ j) * R ≤ bundleCount n j r * (3 * quarter (2 ^ j)) * R :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans
          (Nat.le_mul_of_pos_left _ count))
    _ ≤ _ := Nat.mul_le_mul_left _ width

/-- A family of programs, one for each degree exponent `j` and output degree `out`, satisfies
`Pass`. On rejection the budget exceeds the graph scan's budget by two instructions. -/
theorem exists_builder : ∃ (k C : ℕ) (p : ℕ → ℕ → Code .exact (Registers k)), Pass k C p := by
  obtain ⟨k, C, program, scan⟩ := NativeGraphAdmission.exists_deciding_builder
  refine ⟨k, C, fun j out => CheckedChoice.writer program
    (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result)
    (NativeDecidingSlots.install j out) 0, ?_⟩
  intro K I _ S c n j r out out₀ shapes w A B₀ source N B place idx mem decoded children demands
    input power arithmetic rankRoom degree lanes bounded
  let a := arena n j r out c.base
  let table := a.desc + a.motifs * 4 + a.motifs * 8
  obtain ⟨R, capped, mass, arithmetic⟩ := mass_bound input.bounded power arithmetic
  obtain ⟨y, scanRun, bit, widths, ids, demandImage, pieceImage, old⟩ :=
    scan S c.graph source N mem idx demands bounded input.allocated input.holds input.widthEnd
      (fun e => by simpa only [Equiv.apply_symm_apply] using
        input.widthAt ((arcNumber n _ _).symm e))
      capped mass lanes input.guessesEnd input.shapesEnd input.shapesAt power
      (rankRoom.of_le (by dsimp only [a, arena]; omega)) ⟨arithmetic.lower, arithmetic.upper⟩
  obtain ⟨z, run, answer, -, ready, keep⟩ := NativeDecidingSlots.after_admission N place _ idx _
    children scanRun bit widths capped (le_refl table)
    (by dsimp only [table, a, arena]; omega) rankRoom degree arithmetic.scores
  have below (b : ℕ) (lt : b < table) : z.mem b = y.mem b :=
    keep b (.inl lt) (.inl (by dsimp only [table, a, arena] at lt ⊢; omega))
  refine ⟨z, run, answer, fun i hit => ?_, fun b hb => (below _ (by
    dsimp only [table, a, arena]; omega)).trans (old b hb)⟩
  obtain ⟨records, picked⟩ := ready i hit
  have frame (b : ℕ) (lt : b < a.desc + a.motifs * 4) : z.mem b = y.mem b :=
    below b (lt.trans_le (Nat.le_add_right ..))
  refine ⟨accepted_rows hit (children i hit) demands records (fun t col => ?_)
    (fun t => (frame _ (by have := t.isLt; dsimp only [a, arena] at this ⊢; omega)).trans (ids t))
    (demandImage.congr_prefix frame) (pieceImage.congr_prefix frame), picked⟩
  have := t.isLt
  have := col.isLt
  exact (below _ (by dsimp only [table, a, arena] at this ⊢; omega)).trans (widths t col)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph
