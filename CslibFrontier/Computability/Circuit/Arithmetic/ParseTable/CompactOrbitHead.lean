/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactDepartureWidths
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactIterationLeaf
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactTreeCompile
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBitAffine
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftLaneOrders
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedScalarBank
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyBlockIteration
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactIterationLeafSound
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockBundles
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDecision
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrbitOwners
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedScalarCoverage

/-!
# The compact local head of a summand at the base of a lane orbit

Let `paths` be the placement histories of the summands of an iteration decision, selected on the
fixed grid (`fixed`). The compact local head of a summand `j` at a base `b` is compiled at the
terminal position `(b, 0)`: the register program of the halo quantities of that position
(`BlockTables.VertexIteration.compileQuantities`), then the leaves of the local data of `j` there
(`NativeOwnerSchedule.SelectedBlocks.compileLeafAt`, threaded by `Recipe.LocalData.compileWith`),
then the departure widths of the position as the last registers
(`BlockTables.VertexIteration.appendDepartureWidths`).

The head reads every width and word from the guess bits at the position, so it serves every
position of the lane orbit of `b` and every summand with the layout bits of `j`. On the guess
bits of a decoded summand `j'` with these layout bits at a terminal position `x` with base `x.1`,
moved to the base by the lane `x.2` (`BlockTables.orbitEmbedding`), the head decodes to the
recipe of `j'` at `x`, and its last registers hold the departure widths of `j'` at `x`. The proof
moves `x` to the base: the translated bits decode to a summand with the same layout bits and the
same local data at the base (`BlockTables.exists_shift_summand`), with a bank at the base
(`NativeOwnerSchedule.SelectedBlocks.scalar_mem_range_of_shiftAgree`), and with translated
departure widths (`NativeOwnerSchedule.SelectedBlocks.shiftAgree_of_tapeShift`). At the base,
the head compiled from `j` is sound for that summand by
`NativeOwnerSchedule.SelectedBlocks.compileLeafAt_sound`, since two selections of one iteration
have bundles of the same shape (`NativeOwnerSchedule.SelectedBlocks.bundle_match`).

## Main definitions

* `BlockTables.summandCompactHead`: the compact local head of a summand at the base of a lane
  orbit.

## Main results

* `BlockTables.decodeCompactRecipe_summandCompactHead`: the head of a summand with the layout bits
  of a decoded summand decodes, on its guess bits at a terminal position, to its recipe there.
* `BlockTables.runCompactRegs_summandCompactHead_departure`: the last registers of the head hold
  the departure widths of the decoded summand at the terminal position.
* `BlockTables.summandCompactHead_eq_of_width_eq`: the head reads the input network only through
  its widths, when both selections of the summand have a scalar bank at the base or neither does.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Recipe PreparedContraction NativeOwnerSchedule PlacementTable.NativeBlock RotationMap Geometry
  SixPartyLayout

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} (e : D ≃ Fin (Fintype.card D)) (orders : StageOrders) {m : ℕ}
  (scalar : Fin m → K) {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {N : L.Network K} {I : Type} {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration B r t L (F i)}
  {dec : SelectionDecoder (B.IterationTape r t n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords B valid N (M i) (dec.write i))

local notation "sel " i:max => SelectedBlocks.ofMatchesGridWords (fixed i)

/-- **The compact local head of the summand `j` at the base `b`** of a lane orbit, at public
widths from `Wd`, compiled at the terminal position `(b, 0)`: the program of the halo quantities,
extended by the registers of the leaves of the local data of `j` at `(b, 0)` in a bank into
`scalar`, and then by the departure widths; the operations are those of the leaves. Without a
bank, the head has no operations and its program skips the leaves. -/
@[expose] noncomputable def summandCompactHead (Wd : ℕ) (j : I) (b : Fin (B.outputBases t n)) :
    CompactHead :=
  let x : NumberedPosition (B.outputBases t n) r := (b, 0)
  let qty := (paths j).compileQuantities e N Wd x
  let leaves := ScalarBank.withBank
    (fun bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank x scalar =>
      ((sel j).extract orders x bank).compileWith
        ((sel j).compileLeafAt e orders scalar (RecordFamily.original _) (AddrOrder.original _) x
          qty.2) qty.1)
    ([], qty.1)
  ((paths j).appendDepartureWidths e N x qty.2 leaves.2, leaves.1)

/-- A list extended by the second component of every branch of `ScalarBank.withBank` is extended
by its second component. -/
private theorem prefix_withBank {α β : Type} {j : I} {b : Fin (B.outputBases t n)} {p : List β}
    (f : ((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar → α × List β)
    (fallback : α × List β) (hf : ∀ bank, p <+: (f bank).2) (hfallback : p <+: fallback.2) :
    p <+: (ScalarBank.withBank f fallback).2 := by
  unfold ScalarBank.withBank
  split
  exacts [hf _, hfallback]

/-- Two selections of one iteration without blocks on one input network have outputs of the same
total width at every terminal position. -/
private theorem sum_levelRecWidth_eq_of_nil {N : L.Network K}
    {F₀ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {h : VertexIteration B r t L F₀} {M₀ M₁ : F₀.Network K} {tape₀ tape₁ : B.IterationTape r t n}
    (sel₀ : SelectedBlocks valid r h N M₀ tape₀) (sel₁ : SelectedBlocks valid r h N M₁ tape₁)
    (x : NumberedPosition (B.outputBases t n) r) (ht : t = 0) :
    ∑ i, levelRecWidth F₀ x M₀.width i = ∑ i, levelRecWidth F₀ x M₁.width i := by
  subst ht
  rw [show M₀.width = M₁.width from funext fun a => by
    rw [← widthNum_arcNumber M₀, ← widthNum_arcNumber M₁, ← sel₀.widthAt_terminal,
      ← sel₁.widthAt_terminal, sel₀.widthAt_zero_zero, sel₁.widthAt_zero_zero]]

/-- At the base, on the guess bits `c` of a selection `sel₁` of an iteration with the layout bits
of `j₀`, the head of `j₀` decodes to the recipe of `sel₁`. -/
private theorem decodeCompactRecipe_core (label : K → ℕ)
    (hinc : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {C : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A C) v p i,
      (((orders.shrink step v).inc p).symm i).val = Finite.equivFin (Incident p) i)
    (hrefresh : ∀ {n r : ℕ} (u : Fin (n * 2 ^ B.port) × BitString r),
      orders.refresh B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) u =
        ⟨_, (orders.refresh B.graph _ u).order, _, (Finite.equivFin _).symm, _,
          (Finite.equivFin _).symm, _, Finite.equivFin D⟩)
    (hlabel : ∀ i, label (scalar i) = i.val) {W Wd root : ℕ} (hW : ∀ a, N.width a ≤ W)
    (hqty : qtyCeiling B t W Wd ≤ root ^ 10)
    (hout : ∀ i ∈ (B.degrees ++ [B.port]).tail, (2 ^ i + 2 ^ i) *
      ((B.fieldGrowth ^ t * (W + 1) + 1) * B.grid.power +
        2 ^ (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))) ≤ root ^ 10)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * (B.fieldGrowth ^ t * (W + 1)))
        ((B.fieldGrowth ^ t * (W + 1) + 1) * B.power +
          2 ^ (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))) ≤ root ^ 10)
    (j₀ : I) (b : Fin (B.outputBases t n)) (c : BitString (guessBitCharge B B.fieldGrowth r t n Wd))
    {F₁ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {h₁ : VertexIteration B r t L F₁} {M₁ : F₁.Network K} {tape₁ : B.IterationTape r t n}
    (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁) (hlay : (paths j₀).layouts = h₁.layouts)
    (hg₁ : sel₁.AllFollowGrid)
    (ht₁ : tape₁ = ((iterationBits B e B.fieldGrowth r t n Wd).symm c).val)
    (hM : ∀ a, M₁.width a ≤ B.fieldGrowth ^ t * (W + 1))
    (bank₀ : ((sel j₀).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)
    (bank₁ : (sel₁.prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar) :
    decodeCompactRecipe (numberedCatalog label B) root
        (summandCompactHead e orders scalar fixed Wd j₀ b)
        (List.ofFn (c ∘ unionEmbedding e B.fieldGrowth L Wd (b, 0))) =
      (sel₁.extract orders (b, 0) bank₁).recipe := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts (paths j₀) h₁ hlay
  have hinj : Function.Injective scalar := fun i i' h =>
    Fin.ext ((hlabel i).symm.trans ((congrArg label h).trans (hlabel i')))
  have hfits := ht₁ ▸ ((iterationBits B e B.fieldGrowth r t n Wd).symm c).property
  have hQ := (paths j₀).runCompactRegs_compileQuantities e sel₁ hW c ht₁ (b, 0) hqty
  have hinsum (_ : t = 0) : ∑ i, levelRecWidth (F j₀) (b, 0) M₁.width i ≤ root ^ 10 := calc
    _ ≤ ∑ _i : Fin (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port),
        B.fieldGrowth ^ t * (W + 1) := Finset.sum_le_sum fun i _ => hM _
    _ = (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
        (B.fieldGrowth ^ t * (W + 1)) := by simp
    _ ≤ root ^ 10 := le_trans (Nat.mul_le_mul_left _
        (le_max_of_le_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))) hrecv
  dsimp only [summandCompactHead]
  rw [ScalarBank.withBank_eq hinj bank₀]
  exact LocalData.decodeCompactRecipe_of_compileWith _ root _ _
    (SelectedBlocks.compileLeafAt_prefix e orders scalar _ _ _ _ _)
    (SelectedBlocks.bundle_match orders (sel j₀) sel₁ _ _ (b, 0) bank₀ bank₁).skel
    ((paths j₀).appendDepartureWidths_prefix e N (b, 0) _ _)
    fun p ℓ q hleaf hq hpref => SelectedBlocks.compileLeafAt_sound e orders label hinc hrefresh
      hlabel (sel j₀) sel₁ hg₁ _ _ (b, 0) bank₀ bank₁ _ p hleaf hpref
      (sum_levelRecWidth_eq_of_nil (sel j₀) sel₁ (b, 0)) hinsum
      (fun q' h => (hQ q' h).mono hq) (fun b s a _ => sel₁.widthAt_le hW b s a)
      (fun w _ => (tapeWord_lt_of_tapeFits hfits w).le) hout hrecv

/-- Selections of iterations with the same layout bits on translated tapes, following the fixed
grid, when their input widths agree under translation: their output widths agree under
translation, and the first has a bank into `scalar` at a terminal position when the second has one
at its translate. -/
private theorem shift_of_layouts (s : BitString r)
    {F₁ F₂ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {h₁ : VertexIteration B r t L F₁} {h₂ : VertexIteration B r t L F₂} {M₁ : F₁.Network K}
    {M₂ : F₂.Network K} {tape₁ tape₂ : B.IterationTape r t n}
    (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks valid r h₂ N M₂ tape₂)
    (hl : h₁.layouts = h₂.layouts) (htape : tape₂ = B.tapeShift s t n tape₁)
    (hg₁ : sel₁.AllFollowGrid) (hg₂ : sel₂.AllFollowGrid)
    (hN : ∀ a, N.width (shiftNum (B.iterationLaneEmbed r t s) a) = N.width a) :
    (∀ a, M₂.width (shiftNum s a) = M₁.width a) ∧
      ∀ v, Nonempty ((sel₂.prepared (RecordFamily.original _)).ScalarBank (shiftNum s v) scalar) →
        Nonempty ((sel₁.prepared (RecordFamily.original _)).ScalarBank v scalar) := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  have h := sel₁.shiftAgree_of_tapeShift s sel₂ htape hg₁ hg₂ hN
  exact ⟨h.2, fun v hv => ScalarBank.nonempty_iff.mpr
    (SelectedBlocks.scalar_mem_range_of_shiftAgree s sel₁ sel₂ _ h.1 v
      (ScalarBank.nonempty_iff.mp hv))⟩

/-- **The head of a summand decodes to the recipe of every decoded summand with its layout bits.**
Let `hd` be the decision tree of an iteration whose summands `paths` follow the fixed grid
(`fixed`), with input widths at most `W` and invariant under translation by the input lane of a
terminal position `x` (`hN`), whose guess tapes fit the public widths from `Wd` (`fits`). Let the
guess bits `c` decode to the summand `j`, and let `j₀` be a summand with the layout bits of `j`.
Suppose that the stage orders `orders` are lane-invariant (`hinv`), that their shrinking incident
orders and their refresh incident, tie and direction orders are those the catalog lists (`hinc`,
`hrefresh`), that `label` numbers the scalar list (`hlabel`), that `j₀` has a bank `bank₀` into
`scalar` at the base `(x.1, 0)`, and that `root ^ 10` is at least `qtyCeiling B t W Wd` (`hqty`)
and the caps of the shrinking steps (`hout`) and of the refresh leaves (`hrecv`) at the width
bound `B.fieldGrowth ^ t * (W + 1)` and the word bound
`2 ^ (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))`. Then the head of `j₀` at
the base `x.1`, materialized from `numberedCatalog label B` on the guess bits of `c` at `x`, decodes
to the recipe of the local data of `j` at `x` in any bank `bank`. -/
theorem decodeCompactRecipe_summandCompactHead (hinv : orders.LaneInvariant) (label : K → ℕ)
    (hinc : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {C : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A C) v p i,
      (((orders.shrink step v).inc p).symm i).val = Finite.equivFin (Incident p) i)
    (hrefresh : ∀ {n r : ℕ} (u : Fin (n * 2 ^ B.port) × BitString r),
      orders.refresh B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) u =
        ⟨_, (orders.refresh B.graph _ u).order, _, (Finite.equivFin _).symm, _,
          (Finite.equivFin _).symm, _, Finite.equivFin D⟩)
    (hlabel : ∀ i, label (scalar i) = i.val) {W Wd root : ℕ}
    (fits : ∀ i, TapeFits B e B.fieldGrowth r t n Wd (dec.write i))
    (hd : B.IterationDecision valid r t L N I F M paths dec)
    (x : NumberedPosition (B.outputBases t n) r)
    (hN : ∀ a, N.width (shiftNum (B.iterationLaneEmbed r t x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (hqty : qtyCeiling B t W Wd ≤ root ^ 10)
    (hout : ∀ i ∈ (B.degrees ++ [B.port]).tail, (2 ^ i + 2 ^ i) *
      ((B.fieldGrowth ^ t * (W + 1) + 1) * B.grid.power +
        2 ^ (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))) ≤ root ^ 10)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * (B.fieldGrowth ^ t * (W + 1)))
        ((B.fieldGrowth ^ t * (W + 1) + 1) * B.power +
          2 ^ (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))) ≤ root ^ 10)
    {c : BitString (guessBitCharge B B.fieldGrowth r t n Wd)} {j : I}
    (hj : (chargedDecoder B e B.fieldGrowth dec fits).read c = some j) {j₀ : I}
    (hj₀ : (paths j₀).layouts = (paths j).layouts)
    (bank₀ : ((sel j₀).prepared (RecordFamily.original _)).ScalarBank (x.1, 0) scalar)
    (bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank x scalar) :
    decodeCompactRecipe (numberedCatalog label B) root
        (summandCompactHead e orders scalar fixed Wd j₀ x.1)
        (List.ofFn (c ∘ orbitEmbedding e B.fieldGrowth L Wd x)) =
      ((sel j).extract orders x bank).recipe := by
  obtain ⟨j₁, hj₁, hlay₁, hrec₁⟩ :=
    exists_shift_summand orders scalar fixed hinv label hlabel e fits x.2 hd hN hj
  have htape : dec.write j = B.tapeShift x.2 t n (dec.write j₁) := by
    rw [(dec.correct _ _).mp hj₁, iterationBits_symm_bitShift B (wordShift B) B.fieldGrowth e
      (visitOrder_selectionShift B e), tapeShift_involutive]
    exact (dec.correct _ _).mp hj
  have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
  obtain ⟨bank₁⟩ := (shift_of_layouts scalar x.2 (sel j₁) (sel j) hlay₁ htape
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid _)
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid _) hN).2 (x.1, 0) (by rw [hx]; exact ⟨bank⟩)
  have hrec (y) (hy : shiftNum x.2 (x.1, 0) = y)
      (bk : ((sel j).prepared (RecordFamily.original _)).ScalarBank y scalar) :
      ((sel j).extract orders y bk).recipe = ((sel j₁).extract orders (x.1, 0) bank₁).recipe := by
    subst hy
    exact congrArg LocalData.recipe (hrec₁ (x.1, 0) bank₁ bk)
  rw [hrec x hx bank]
  exact decodeCompactRecipe_core e orders scalar fixed label hinc hrefresh hlabel hW hqty hout hrecv
    j₀ x.1 _ (sel j₁) (hj₀.trans hlay₁.symm) (SelectedBlocks.ofMatchesGridWords_allFollowGrid _)
    ((dec.correct _ _).mp hj₁) (fun a => Nat.le_of_succ_le (hd.width_le W hW j₁ a)) bank₀ bank₁

/-- At the base, on the guess bits `c` of a selection `sel₁` of an iteration with the layout bits
of `j₀`, the last registers of the head of `j₀` hold the departure widths of `sel₁`. -/
private theorem departure_core {W Wd bound : ℕ} (hW : ∀ a, N.width a ≤ W)
    (hqty : qtyCeiling B t W Wd ≤ bound) (j₀ : I) (b : Fin (B.outputBases t n))
    (c : BitString (guessBitCharge B B.fieldGrowth r t n Wd))
    {F₁ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {h₁ : VertexIteration B r t L F₁} {M₁ : F₁.Network K} {tape₁ : B.IterationTape r t n}
    (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁) (hlay : (paths j₀).layouts = h₁.layouts)
    (ht₁ : tape₁ = ((iterationBits B e B.fieldGrowth r t n Wd).symm c).val)
    (hM : ∀ a, M₁.width a ≤ B.fieldGrowth ^ t * (W + 1)) :
    let prog := (summandCompactHead e orders scalar fixed Wd j₀ b).1
    2 ^ B.degrees.headD B.port ≤ prog.length ∧
    ∀ d : Fin (2 ^ B.degrees.headD B.port),
      (runCompactRegs bound (List.ofFn (c ∘ unionEmbedding e B.fieldGrowth L Wd (b, 0))) prog).getD
          (prog.length - 2 ^ B.degrees.headD B.port + d.val) 0 = M₁.width ((b, d), 0) := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts (paths j₀) h₁ hlay
  have hQ := (paths j₀).runCompactRegs_compileQuantities e sel₁ hW c ht₁ (b, 0) hqty
  exact (paths j₀).runCompactRegs_appendDepartureWidths e sel₁ (b, 0)
    (fun d => (hM _).trans
      ((le_max_left ..).trans ((max_le_qtyCeiling B t W Wd).trans hqty)))
    fun q hq => (hQ q hq).mono (prefix_withBank scalar fixed _ _
      (fun _ => LocalData.compileWith_prefix _
        (SelectedBlocks.compileLeafAt_prefix e orders scalar _ _ _ _ _) _ _) (List.prefix_refl _))

/-- **The last registers of the head of a summand hold the departure widths of every decoded
summand with its layout bits.** Let `hd` be the decision tree of an iteration whose summands
`paths` follow the fixed grid (`fixed`), with input widths at most `W` and invariant under
translation by the input lane of a terminal position `x` (`hN`), whose guess tapes fit the public
widths from `Wd` (`fits`). Let the guess bits `c` decode to the summand `j`, and let `j₀` be a
summand with the layout bits of `j`. Then the program of the head of `j₀` at the base `x.1` has at
least `2 ^ B.degrees.headD B.port` registers, and in its run on the guess bits of `c` at `x`,
capped at any `bound` of at least `qtyCeiling B t W Wd`, its last registers hold the widths of the
departure arcs `((x.1, d), x.2)` of `j`, in the order of the ports `d`. -/
theorem runCompactRegs_summandCompactHead_departure {W Wd bound : ℕ}
    (fits : ∀ i, TapeFits B e B.fieldGrowth r t n Wd (dec.write i))
    (hd : B.IterationDecision valid r t L N I F M paths dec)
    (x : NumberedPosition (B.outputBases t n) r)
    (hN : ∀ a, N.width (shiftNum (B.iterationLaneEmbed r t x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (hqty : qtyCeiling B t W Wd ≤ bound)
    {c : BitString (guessBitCharge B B.fieldGrowth r t n Wd)} {j : I}
    (hj : (chargedDecoder B e B.fieldGrowth dec fits).read c = some j) {j₀ : I}
    (hj₀ : (paths j₀).layouts = (paths j).layouts) :
    let prog := (summandCompactHead e orders scalar fixed Wd j₀ x.1).1
    2 ^ B.degrees.headD B.port ≤ prog.length ∧
    ∀ d : Fin (2 ^ B.degrees.headD B.port),
      (runCompactRegs bound (List.ofFn (c ∘ orbitEmbedding e B.fieldGrowth L Wd x)) prog).getD
          (prog.length - 2 ^ B.degrees.headD B.port + d.val) 0 = (M j).width ((x.1, d), x.2) := by
  obtain ⟨j₁, hj₁, hlay₁⟩ := IterationDecision.read_tapeShift x.2 hd hN hj
  have hτ₁ : dec.write j₁ =
      B.tapeShift x.2 t n ((iterationBits B e B.fieldGrowth r t n Wd).symm c).val :=
    (dec.correct _ _).mp hj₁
  have htape : dec.write j = B.tapeShift x.2 t n (dec.write j₁) := by
    rw [hτ₁, tapeShift_involutive]
    exact (dec.correct _ _).mp hj
  have hshift (d : Fin (2 ^ B.degrees.headD B.port)) :
      (M j).width ((x.1, d), x.2) = (M j₁).width ((x.1, d), 0) := by
    simpa [shiftNum] using (shift_of_layouts scalar x.2 (sel j₁) (sel j) hlay₁ htape
      (SelectedBlocks.ofMatchesGridWords_allFollowGrid _)
      (SelectedBlocks.ofMatchesGridWords_allFollowGrid _) hN).1 ((x.1, d), 0)
  obtain ⟨hlen, hdep⟩ := departure_core e orders scalar fixed hW hqty j₀ x.1
    (c ∘ bitShift B (wordShift B) B.fieldGrowth x.2 t n Wd) (sel j₁) (hj₀.trans hlay₁.symm)
    (by
      rw [iterationBits_symm_bitShift B (wordShift B) B.fieldGrowth e
        (visitOrder_selectionShift B e)]
      exact hτ₁) fun a => Nat.le_of_succ_le (hd.width_le W hW j₁ a)
  exact ⟨hlen, fun d => (hdep d).trans (hshift d).symm⟩

/-! ### Width invariance -/

omit [CommSemiring K] [DecidableEq D] in
/-- The halo program of a terminal position reads the input network only through its widths. -/
private theorem compileQuantities_eq_of_width_eq
    {F₀ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (h : VertexIteration B r t L F₀) {N' : L.Network K} (hw : ∀ a, N.width a = N'.width a)
    (Wd : ℕ) (x : NumberedPosition (B.outputBases t n) r) :
    h.compileQuantities e N Wd x = h.compileQuantities e N' Wd x := by
  suffices ∀ qs prog qMap, h.compileQuantityList e N Wd x qs prog qMap =
      h.compileQuantityList e N' Wd x qs prog qMap from this _ _ _
  intro qs
  induction qs with
  | nil => exact fun _ _ => rfl
  | cons q qs ih =>
    intro prog qMap
    simp only [VertexIteration.compileQuantityList, VertexIteration.emitQuantity, widthNum,
      funext hw]
    exact ih _ _

omit [CommSemiring K] [DecidableEq D] in
/-- The departure widths of a terminal position read the input network only through its widths. -/
private theorem appendDepartureWidths_eq_of_width_eq
    {F₀ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (h : VertexIteration B r t L F₀) {N' : L.Network K} (hw : ∀ a, N.width a = N'.width a)
    (x : NumberedPosition (B.outputBases t n) r) (qMap : B.HaloQuantity r t n → ℕ)
    (prog : List CompactReg) :
    h.appendDepartureWidths e N x qMap prog = h.appendDepartureWidths e N' x qMap prog := by
  cases h with
  | nil =>
    simp only [VertexIteration.appendDepartureWidths, VertexIteration.emitDepartureArcs,
      VertexIteration.emitDepartureArc, hw]
  | cons => rfl

/-- **The head of a summand reads the input network only through its widths.** Let `fixed'` select
the summands `paths` on the fixed grid from an input network `N'` with the widths of `N`, with any
output networks and guess tapes. If the selection of a summand `j` by `fixed` has a scalar bank at
`(b, 0)` exactly when its selection by `fixed'` has one, then the head of `j` at the base `b`, at
public widths from `Wd`, is the same for `fixed` and `fixed'`. -/
theorem summandCompactHead_eq_of_width_eq {N' : L.Network K} {M' : (i : I) → (F i).Network K}
    {dec' : SelectionDecoder (B.IterationTape r t n) I}
    (fixed' : ∀ i, (paths i).MatchesGridWords B valid N' (M' i) (dec'.write i))
    (hw : ∀ a, N.width a = N'.width a) (Wd : ℕ) (j : I) (b : Fin (B.outputBases t n))
    (hb : Nonempty (((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar) ↔
      Nonempty (((SelectedBlocks.ofMatchesGridWords (fixed' j)).prepared
        (RecordFamily.original _)).ScalarBank (b, 0) scalar)) :
    summandCompactHead e orders scalar fixed Wd j b =
      summandCompactHead e orders scalar fixed' Wd j b := by
  let sel' := SelectedBlocks.ofMatchesGridWords (fixed' j)
  dsimp only [summandCompactHead]
  rw [compileQuantities_eq_of_width_eq e (paths j) hw]
  set qty := (paths j).compileQuantities e N' Wd (b, 0)
  unfold ScalarBank.withBank
  by_cases h : Nonempty (((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)
  · have hleaf : (sel j).compileLeafAt e orders scalar (RecordFamily.original _)
        (AddrOrder.original _) (b, 0) qty.2 = sel'.compileLeafAt e orders scalar
          (RecordFamily.original _) (AddrOrder.original _) (b, 0) qty.2 :=
      funext₂ fun p prog => SelectedBlocks.compileLeafAt_congr e orders scalar (sel j) sel'
        (fun _ => hw) _ _ _ (Classical.choice h) (Classical.choice (hb.mp h)) _ p prog
    rw [dite_eq_left h, dite_eq_left (hb.mp h), hleaf]
    dsimp only [SelectedBlocks.extract]
    rw [LocalData.compileWith_congr_skel _ _ _ _
        (SelectedBlocks.bundle_match orders (sel j) sel' _ _ (b, 0) _ _).skel,
      appendDepartureWidths_eq_of_width_eq e (paths j) hw]
  · rw [dite_eq_right h, dite_eq_right (mt hb.mpr h),
      appendDepartureWidths_eq_of_width_eq e (paths j) hw]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
