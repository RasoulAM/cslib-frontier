/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactOrbitHeadBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobProcessor
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJobLane
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLengths

/-!
# The local jobs of a lane orbit

Let `paths` be the placement histories of the summands of an iteration decision, selected on the
fixed grid (`fixed`). The local job of the verifier at a terminal position `x = (b, s)` consists of
a base `NativeLocalJob.LocalJobBase`, shared by the whole lane orbit of `b` and by every summand
with the same layout bits `lam`, the lane data `NativeLocalJob.orbitLocalJobLane` of `x`, the
guessed claims, the halo bits of `x` and the received directory bits. This file assembles these
jobs and bounds the encoding of their base.

The compact head of the base is the head `BlockTables.summandCompactHead` of one representative
summand `rep lam` (`BlockTables.orbitCompactHead`). Its soundness for every decoded summand with
the layout bits `lam` needs `root ^ 10` to dominate the halo-quantity ceiling
`BinaryLane.qtyCeiling` and the two caps of the output and received half-wires.
`BinaryLane.compileCeiling` is the maximum of the three, so one premise
`compileCeiling ≤ root ^ 10` gives all of them (`BlockTables.decodeCompactRecipe_orbitCompactHead`).
`NativeLocalJob.widthRep` picks one representative per realized layout of the plan
`BlockTables.widthIteration`.

The encoded base has length at most `NativeLocalJob.diagonalBaseLength`, uniformly over the
layout bits and the base (`NativeLocalJob.diagonal_base_bounds`).

## Main definitions

* `BinaryLane.compileCeiling`: one register ceiling for the halo quantities and the two
  half-wire caps of a compact head.
* `BlockTables.orbitCompactHead`: the compact head of the representative summand of a layout.
* `NativeLocalJob.widthRep`: a summand of the plan with each realized layout.
* `NativeLocalJob.orbitHaloWords`, `NativeLocalJob.orbitLocalJobBase`,
  `NativeLocalJob.orbitLocalJob`: the halo words, the base and the job at a terminal position.
* `NativeLocalJob.diagonalBaseLength`: the bound on the encoded base.

## Main results

* `BlockTables.decodeCompactRecipe_orbitCompactHead`: under `compileCeiling ≤ root ^ 10`, the head
  of the representative decodes to the recipe of every decoded summand with its layout bits.
* `NativeLocalJob.diagonal_base_bounds`: the encoded base has length at most
  `diagonalBaseLength`.
-/
public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open NativeOwnerSchedule PlacementTable.NativeBlock BlockTables

/-! ### The compile ceiling -/

/-- **One register ceiling for a compact head** at depth `k`, input widths at most `W` and public
widths from `Wd`: the maximum of the halo-quantity ceiling `qtyCeiling T k W Wd` and of the two
caps that `BlockTables.decodeCompactRecipe_summandCompactHead` asks for, the cap of the received
half-wires and the largest cap of the output half-wires of the stages, at the width bound
`Wmax = T.fieldGrowth ^ k * (W + 1)` and the word bound
`WordMax = 2 ^ (stageBits T.fieldGrowth Wd + k * ⌈log₂ (T.fieldGrowth + 1)⌉)`. -/
@[expose] def compileCeiling {K D : Type} [Fintype D] (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  let Wmax := T.fieldGrowth ^ k * (W + 1)
  let WordMax := 2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1))
  max (qtyCeiling T k W Wd)
    (max ((2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) *
        max (2 ^ T.port * Wmax) ((Wmax + 1) * T.power + WordMax))
      (Turing.MultiTapeTM.listMax
        (fun i => (2 ^ i + 2 ^ i) * ((Wmax + 1) * T.grid.power + WordMax))
        (T.degrees ++ [T.port]).tail))

namespace BlockTables

/-! ### The compact head of a layout -/

section OrbitCompact

open Recipe PreparedContraction RotationMap

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {m : ℕ} (scalar : Fin m → K)
  {r k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} {N : L.Network K}
  {I : Type} {F : I → Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The compact head of the layout bits `lam` at the base `b`**: the head `summandCompactHead`
of the representative summand `rep lam`, in the stage orders `laneOrders canonicalOrders`, at
public widths from `Wd`. -/
@[expose] noncomputable def orbitCompactHead (rep : List (List Bool) → I) (Wd : ℕ)
    (lam : List (List Bool)) (b : Fin (T.outputBases k n)) : CompactHead :=
  summandCompactHead e (laneOrders canonicalOrders) scalar fixed Wd (rep lam) b

/-- **The head of the representative decodes to the recipe of every decoded summand with its
layout bits.** Let `hd` be the decision tree of an iteration whose summands `paths` follow the
fixed grid (`fixed`), with input widths at most `W` and invariant under translation by the input
lane of a terminal position `x` (`hN`), whose guess tapes fit the public widths from `Wd`
(`fits`). Let the guess bits `c` decode to the summand `j`, let the representative
`rep (paths j).layouts` have the layout bits of `j` (`hrep`) and a scalar bank `bank₀` into
`scalar` at the base `(x.1, 0)`, let `label` number the scalar list (`hlabel`), and let
`compileCeiling T k W Wd ≤ root ^ 10`. Then the head `orbitCompactHead` of the layout bits of `j`
at `x.1`, materialized from `numberedCatalog label T` on the guess bits of `c` at `x`, decodes to
the recipe of the local data of `j` at `x` in any bank `bank`. -/
theorem decodeCompactRecipe_orbitCompactHead (label : K → ℕ)
    (hlabel : ∀ i, label (scalar i) = i.val) {W Wd root : ℕ}
    (fits : ∀ i, TapeFits T e T.fieldGrowth r k n Wd (dec.write i))
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (x : NumberedPosition (T.outputBases k n) r)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (hroot : compileCeiling T k W Wd ≤ root ^ 10)
    {c : BitString (guessBitCharge T T.fieldGrowth r k n Wd)} {j : I}
    (hj : (chargedDecoder T e T.fieldGrowth dec fits).read c = some j)
    {rep : List (List Bool) → I}
    (hrep : (paths (rep (paths j).layouts)).layouts = (paths j).layouts)
    (bank₀ : ((SelectedBlocks.ofMatchesGridWords (fixed (rep (paths j).layouts))).prepared
      (RecordFamily.original _)).ScalarBank (x.1, 0) scalar)
    (bank : ((SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank x scalar) :
    decodeCompactRecipe (numberedCatalog label T) root
        (orbitCompactHead e scalar fixed rep Wd (paths j).layouts x.1)
        (List.ofFn (c ∘ orbitEmbedding e T.fieldGrowth L Wd x)) =
      ((SelectedBlocks.ofMatchesGridWords (fixed j)).extract (laneOrders canonicalOrders) x
        bank).recipe :=
  decodeCompactRecipe_summandCompactHead e _ scalar fixed (laneOrders_laneInvariant _) label
    (fun _ _ _ _ => rfl) (fun _ => rfl) hlabel fits hd x hN hW ((le_max_left ..).trans hroot)
    (fun _ hi => (Turing.MultiTapeTM.le_listMax hi).trans
      ((le_max_right ..).trans ((le_max_right ..).trans hroot)))
    ((le_max_left ..).trans ((le_max_right ..).trans hroot)) hj hrep bank₀ bank

end OrbitCompact

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

/-! ### The representative of a layout -/

/-- **A representative summand of each layout** of the plan `widthIteration` of the level `L` and
the widths `w`: a summand with the layout bits `lam` whenever one exists. -/
noncomputable def widthRep {K D : Type} [CommSemiring K] [Nontrivial K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) (v : T.Valid) {r depth n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth))
    (w : BinaryLane.Arc n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth) → ℕ) :
    List (List Bool) → (T.widthIteration v r depth L w).Index :=
  haveI := (T.widthIteration_selects v r depth L w).nonempty
  Function.invFun fun j => ((T.widthIteration v r depth L w).paths j).layouts

/-- The representative `widthRep` of the layout bits of a summand has these layout bits. -/
theorem layouts_widthRep {K D : Type} [CommSemiring K] [Nontrivial K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) (v : T.Valid) {r depth n : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth))
    (w : BinaryLane.Arc n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth) → ℕ)
    (j : (T.widthIteration v r depth L w).Index) :
    let plan := T.widthIteration v r depth L w
    (plan.paths (widthRep T v L w (plan.paths j).layouts)).layouts = (plan.paths j).layouts :=
  haveI := (T.widthIteration_selects v r depth L w).nonempty
  Function.invFun_eq (f := fun j => ((T.widthIteration v r depth L w).paths j).layouts) ⟨j, rfl⟩

/-! ### The jobs of an orbit -/

/-- **The halo words of the terminal position `x`**: the guess bits of `c` at `x`, moved to the
base by the lane of `x` (`orbitEmbedding`), as the words `0` and `1`. -/
@[expose] noncomputable def orbitHaloWords {K D : Type} [Fintype D] {T : BlockTables K D}
    (e : D ≃ Fin (Fintype.card D)) {r depth n Wd : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth))
    (c : BitString (guessBitCharge T T.fieldGrowth r depth n Wd))
    (x : NumberedPosition (T.outputBases depth n) r) : List ℕ :=
  (List.ofFn (c ∘ orbitEmbedding e T.fieldGrowth L Wd x)).map Bool.toNat

section OrbitLocalJobs

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The base of the local jobs of the layout bits `lam` at the base `b`**, shared by the lane
orbit of `b`: the root `root`, the clock `m` and the witness cap `padded` in binary, the header
width `qDir`, the compact head `orbitCompactHead` of the representative `rep lam`, the bucket
constants, the two description headers, and the row of the seed table of `b` at the value of
`lam`. -/
@[expose] noncomputable def orbitLocalJobBase (rep : List (List Bool) → I)
    (checker innerProcessor : Desc) (Wd root m padded qDir low clock kBus wc adviceLen : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (lam : List (List Bool))
    (b : Fin (T.outputBases depth k)) : LocalJobBase where
  root := root
  clockBin := m
  capBin := padded
  qDir := qDir
  head := orbitCompactHead e scalar fixed rep Wd lam b
  consts := bucketConsts (T.inputLanes r depth) low clock kBus wc adviceLen startRow
  checkerHdr := Cslib.Encoding.delimit (eDesc checker)
  procHdr := Cslib.Encoding.delimit (eDesc innerProcessor)
  seeds := (orbitSeedTable (laneOrders canonicalOrders) scalar fixed b).getD
    (BitString.lsbValue lam.flatten) []

/-- **The local job at the terminal position `x`** for the layout bits `lam`, the guess bits `c`,
the received bits `recv` and the claim `claim`: the base `orbitLocalJobBase` of `x.1`, the lane
data `orbitLocalJobLane` of `x`, the words of the claim, the halo words `orbitHaloWords` of `x`
and `recv`. -/
@[expose] noncomputable def orbitLocalJob (rep : List (List Bool) → I)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool)) (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (x : NumberedPosition (T.outputBases depth k) r) (recv : List Bool) {digits : ℕ}
    (claim : Claim card digits) : LocalJob where
  static :=
    ⟨orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m padded qDir low clock
      kBus wc mLit startRow lam x.1,
    orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
      dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit ν lam x⟩
  claims := CompressorClaimRow.words claim
  haloWords := orbitHaloWords e L c x
  recv := recv

end OrbitLocalJobs

/-! ### Length bounds -/

/-- **The bound on the encoded base of a local job**, at depth `depth`, public widths from `Wd`,
input widths of at most `wb` bits, root `root`, clock `m`, witness cap `padded`, header width
`qDir`, words of `wc + 1` bits and description headers of at most `hdrBound` bits. -/
@[expose] def diagonalBaseLength {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth Wd wb root m padded qDir wc hdrBound : ℕ) : ℕ :=
  2 * root + 2 * m.size + 2 * padded.size + 2 * qDir +
    2 * (compactHeadSizeBound T depth Wd * (wb + 1)) +
    2 * (130 * (wc + 1) + 480) + 4 * hdrBound +
    BinaryLane.divisor T.degrees ^ depth * (2 * (2 * (wc + 1) + 1 + (wc + 1)) + 1) + 8

section Jobs

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The encoded base is uniformly bounded.** If every input width has at most `wb` bits,
the input level has at most `2 ^ (wc + 1)` positions, the lane bases have at most `wc + 1` bits,
`low ≤ wc + 1`, `kBus ≤ wc + 5`, the clock `clock` and the advice length `mLit` have at most
`wc + 1` bits, and both description headers have at most `hdrBound` bits, then the base
`orbitLocalJobBase` of every layout `lam` at every base `b` encodes in at most
`diagonalBaseLength T depth Wd wb root m padded qDir wc hdrBound` bits. -/
theorem diagonal_base_bounds (rep : List (List Bool) → I)
    (checker innerProcessor : Desc) (Wd wb root m padded qDir low clock kBus wc mLit hdrBound : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (hW : ∀ a, (N.width a).size ≤ wb)
    (hcur : k ≤ 2 ^ (wc + 1)) (hh : T.inputLanes r depth ≤ wc + 1) (hlow : low ≤ wc + 1)
    (hk : kBus ≤ wc + 5) (hclk : clock.size ≤ wc + 1) (hadv : mLit.size ≤ wc + 1)
    (hc : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hp : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    (lam : List (List Bool)) (b : Fin (T.outputBases depth k)) :
    (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m padded
      qDir low clock kBus wc mLit startRow lam b)).length ≤
      diagonalBaseLength T depth Wd wb root m padded qDir wc hdrBound := by
  let base := orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m padded qDir
    low clock kBus wc mLit startRow lam b
  have hs := length_getD_orbitSeedTable_le (laneOrders canonicalOrders) scalar fixed b
    (BitString.lsbValue lam.flatten)
  refine (length_eLocalJobBase_le base (B_cur := wc + 1) (B_lane := wc + 1)
    (fun _ h => Nat.size_le.mpr ((cursor_lt_of_mem_getD_orbitSeedTable _ _ fixed h).trans_le hcur))
    (fun _ h => (length_laneBase_of_mem_getD_orbitSeedTable _ _ fixed h).trans_le hh)).trans ?_
  have hHead := length_eCompactHead_summandCompactHead_le e (laneOrders canonicalOrders) scalar
    fixed hW Wd (rep lam) b
  have hConsts := length_eBucketConsts
    (bucketConsts (T.inputLanes r depth) low clock kBus wc mLit startRow)
  conv_rhs at hConsts => simp only [bucketConsts, List.length_ofFn]
  have hSeeds := Nat.mul_le_mul_right (2 * (2 * (wc + 1) + 1 + (wc + 1)) + 1) hs
  dsimp only [diagonalBaseLength, base, orbitLocalJobBase, orbitCompactHead]
  omega

end Jobs

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
