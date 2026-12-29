/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJob
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLengths

/-!
# Sizes of the local jobs of a lane orbit

The diagonal verifier issues one local job `NativeLocalJob.orbitLocalJob` per terminal position
and charges the private processor for its recipe and its encoding. This file bounds both.

The recipe of a summand at a terminal position is the decoded recipe of the compact head of its
layout (`BlockTables.decodeCompactRecipe_orbitCompactHead`), read at the base through a translated
summand, which has a bank there (`BlockTables.exists_shift_summand`,
`BlockTables.shift_of_layouts`). A decoded leaf has hidden width at
most `root ^ 10`, and the head has at most `iterOpsCountBound T.degrees k` operations, so the
recipe has hidden width at most `iterOpsCountBound T.degrees k * root ^ 10` once
`compileCeiling T k W Wd ≤ root ^ 10` (`BlockTables.hidden_extract_le`).

An issued job is its base, its lane data, the words of its claim, its halo words and its received
bits. Its lane data have one shift bit per input lane and at most `divisor T.degrees ^ depth`
window records, its claim has `card` words of at most `digits` bits, and its halo has at most
`unionLengthBound T T.fieldGrowth depth Wd` words of one bit. For any base and lane data, a job
with such a claim and halo has at most four times the bits of its encoded base, plus twice the bits
of its encoded lane data, terms for the claim and the halo, two bits per received bit and `9` more
(`NativeLocalJob.length_eLocalJob_orbit_le`). So the encoded job is bounded by its encoded base, a
bound on the window records and the number of received bits, uniformly in the terminal position,
the layout bits, the guess bits and the claim (`NativeLocalJob.length_eLocalJob_orbitLocalJob_le`).
The bound is the function `NativeLocalJob.orbitJobLength` of these quantities.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.orbitJobLength`: the bound on the length of
  an encoded issued job.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.hidden_extract_le`: the hidden
  width of the recipe of a summand at a terminal position.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJob_orbit_le`: the length of
  an encoded job with the claim and halo of an orbit and any base and lane data.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJob_orbitLocalJob_le`: the
  length of an encoded issued job.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open NativeOwnerSchedule PlacementTable.NativeBlock Recipe

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {m : ℕ} (scalar : Fin m → K)
  {r k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} {N : L.Network K}
  {I : Type} {F : I → Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The hidden width of the recipe of a summand.** Let `hd` be the decision tree of an iteration
whose summands `paths` follow the fixed grid (`fixed`), with input widths at most `W` and invariant
under translation by the input lane of a terminal position `x` (`hN`), whose guess tapes fit the
public widths from `Wd` (`fits`), and let `scalar` be injective. If
`compileCeiling T k W Wd ≤ root ^ 10`, then the recipe of the local data of a summand `j` at `x`, in
any bank `bank`, has hidden width at most `iterOpsCountBound T.degrees k * root ^ 10`. -/
theorem hidden_extract_le (hinj : Function.Injective scalar) {W Wd root : ℕ}
    (fits : ∀ i, TapeFits T e T.fieldGrowth r k n Wd (dec.write i))
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (x : NumberedPosition (T.outputBases k n) r)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (hroot : compileCeiling T k W Wd ≤ root ^ 10) (j : I)
    (bank : ((SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank x scalar) :
    ((SelectedBlocks.ofMatchesGridWords (fixed j)).extract (laneOrders canonicalOrders) x
      bank).recipe.hidden ≤ iterOpsCountBound T.degrees k * root ^ 10 := by
  have hlabel := hinj.extend_apply (fun i => i.val) fun _ => 0
  have hj := ((chargedDecoder T e T.fieldGrowth dec fits).correct j _).mpr rfl
  obtain ⟨j₁, hj₁, hlay, -⟩ := exists_shift_summand (laneOrders canonicalOrders) scalar fixed
    (laneOrders_laneInvariant _) _ hlabel e fits x.2 hd hN hj
  have htape : dec.write j = T.tapeShift x.2 k n (dec.write j₁) := by
    rw [(dec.correct _ _).mp hj₁, iterationBits_symm_bitShift T (wordShift T) T.fieldGrowth e
      (visitOrder_selectionShift T e), tapeShift_involutive]
    exact (dec.correct _ _).mp hj
  obtain ⟨bank₀⟩ := (shift_of_layouts scalar x.2 _ _ hlay htape
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid _)
    (SelectedBlocks.ofMatchesGridWords_allFollowGrid _) hN).2 (x.1, 0)
    (by
      rw [show shiftNum x.2 (x.1, 0) = x from Prod.ext rfl (zero_add x.2)]
      exact ⟨bank⟩)
  rw [← decodeCompactRecipe_orbitCompactHead e scalar fixed _ hlabel fits hd x hN hW hroot hj
    (rep := fun _ => j₁) hlay bank₀ bank]
  exact (hidden_decodeCompactRecipe_le ..).trans
    (Nat.mul_le_mul_right _ (ops_length_summandCompactHead_le e _ scalar fixed Wd j₁ x.1))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

/-- **The bound on an issued job**, at depth `depth` and public widths from `Wd`, for an encoded
base of at most `baseMax` bits, `h` input lanes, window records of at most `Bwin` bits, a claim of
`card` words of `digits` bits and `recvLen` received bits: four times `baseMax`, plus
`2 * (2 * h + 1 + divisor T.degrees ^ depth * (2 * Bwin + 3))` bits for the lane data,
`4 * (card * (2 * digits + 1))` for the claim, `4 * (unionLengthBound T T.fieldGrowth depth Wd * 3)`
for the halo, two bits per received bit and `9` more. -/
@[expose] def orbitJobLength {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth Wd baseMax h Bwin card digits recvLen : ℕ) : ℕ :=
  4 * baseMax + 2 * (2 * h + 1 + BinaryLane.divisor T.degrees ^ depth * (2 * Bwin + 3)) +
    4 * (card * (2 * digits + 1)) + 4 * (unionLengthBound T T.fieldGrowth depth Wd * 3) +
    2 * recvLen + 9

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

omit [CommSemiring K] [DecidableEq D] in
/-- **A job with the claim and halo of an orbit.** The local job with any static part `st`, the
words of a claim `claim` of `cc` words of `digits` bits, the halo words `orbitHaloWords` of the
guess bits `c` at a terminal position `x` and the received bits `recv` encodes in at most four
times its encoded base, plus twice its encoded lane data, `4 * (cc * (2 * digits + 1))` bits for
the claim, `4 * (unionLengthBound T T.fieldGrowth depth Wd * 3)` for the halo, two bits per
received bit and `9` more. -/
theorem length_eLocalJob_orbit_le (st : LocalJobStatic) {Wd : ℕ}
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (x : NumberedPosition (T.outputBases depth k) r) (recv : List Bool) {cc digits : ℕ}
    (claim : Claim cc digits) :
    (eLocalJob ⟨st, CompressorClaimRow.words claim, orbitHaloWords e L c x, recv⟩).length ≤
      4 * (eLocalJobBase st.base).length + 2 * (eLocalJobLane st.lane).length +
        4 * (cc * (2 * digits + 1)) + 4 * (unionLengthBound T T.fieldGrowth depth Wd * 3) +
        2 * recv.length + 9 := by
  have hJob := length_eLocalJob_le ⟨st, CompressorClaimRow.words claim, orbitHaloWords e L c x,
    recv⟩ (B_claim := digits) (B_halo := 1)
    (fun _ (hz : _ ∈ CompressorClaimRow.words claim) => by
      obtain ⟨_, _, rfl⟩ := List.getElem_of_mem hz
      rw [CompressorClaimRow.words_get]
      exact Nat.size_le.mpr (Fin.isLt _))
    (fun _ hz => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
      cases b <;> decide)
  have hHalo := unionLength_le e (growth := T.fieldGrowth) (Wd := Wd) L (x.1, 0)
  simp only [orbitHaloWords, List.length_ofFn, List.length_map,
    CompressorClaimRow.words_length] at hJob ⊢
  omega

/-- **The length of an issued job.** If the window record of every lane `ℓ < 2 ^ h`, for
`h = T.inputLanes r depth` input lanes, encodes in at most `Bwin` bits, then the job
`orbitLocalJob` at every terminal position `x`, for every layout `lam`, guess bits `c`, received
bits `recv` and claim `claim` of `card` words of `digits` bits, encodes in at most
`orbitJobLength` of its encoded base length, `h`, `Bwin`, `card`, `digits` and `recv.length`. -/
theorem length_eLocalJob_orbitLocalJob_le (rep : List (List Bool) → I)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ) {Bwin : ℕ}
    (hwin : ∀ ℓ < 2 ^ T.inputLanes r depth, (eFreeWindowParamsBin
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
        (Cslib.Encoding.delimit (eDesc checker)).length R wc sz (T.inputLanes r depth) low clock
        mLit ν ℓ)).length ≤ Bwin)
    (lam : List (List Bool)) (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (x : NumberedPosition (T.outputBases depth k) r) (recv : List Bool) {digits : ℕ}
    (claim : Claim card digits) :
    let job := orbitLocalJob e scalar fixed rep emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus
      mLit startRow ν lam c x recv claim
    (eLocalJob job).length ≤ orbitJobLength T depth Wd (eLocalJobBase job.static.base).length
      (T.inputLanes r depth) Bwin card digits recv.length := by
  intro job
  have hJob := length_eLocalJob_orbit_le e (L := L) job.static c x recv claim
  have hLane := length_eLocalJobLane_le job.static.lane (W := Bwin) fun y hy => by
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hy
    split_ifs at hs
    cases hs
    refine hwin _ ((BitString.lsbValue_lt _).trans_le (Nat.pow_le_pow_right two_pos ?_))
    simpa only [List.length_zipWith, List.length_ofFn] using min_le_right _ _
  have hSeeds := length_getD_orbitSeedTable_le (laneOrders canonicalOrders) scalar fixed x.1
    (BitString.lsbValue lam.flatten)
  simp only [job, orbitLocalJob, orbitLocalJobLane, orbitJobLength, List.length_ofFn,
    List.length_map] at hJob hLane ⊢
  have := Nat.mul_le_mul_right (2 * Bwin + 3) hSeeds
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
