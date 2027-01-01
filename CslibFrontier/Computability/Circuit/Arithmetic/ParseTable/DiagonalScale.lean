/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedGraphReservation
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScaleMargins
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWorkClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.Fits

/-!
# The scales of one diagonal verifier run

The diagonal verifier of Section 19 of [OpenAI2026HamiltonianPermanent] runs at an input length
`n` with `R = 2 ^ ⌈n ^ ρ⌉₊` active words, the word width `wc = ⌈20 * logb 2 (n * R)⌉₊`, the
auxiliary size `M = ⌊2 ^ n ^ σ⌋₊ + n + wc`, the short clock `⌊R * n ^ (1 - b)⌋₊` and the large
clock `U = ⌈R * n ^ (1 + b)⌉₊`. Its local jobs run at the local clock `m = ⌊n ^ ε⌋₊` with a depth
`k + 1` and a suffix `r`. `DiagonalScale` records every bound between these scales that the
verifier's run, its queries and its literal tape use, and `exists_diagonalScale` chooses the
exponents and a padding polynomial so that, eventually in `n`, some `m`, `r` and `k` satisfy all
of them.

The exponents are chosen in order. The schedule of the local jobs
(`exists_localRoom_work_schedule`) fixes `b`; the parser (`exists_diagonal_parser_capacity`),
the schedule and the graph reservation (`exists_augmented_reservation_below`) each give a
threshold for `ρ`; and `σ = ρ / 2`. Every remaining bound is a polynomial in `M` below `R`
(`eventually_border_resource_le`), a multiple of `R` below the short clock, or a word of at most
`2048 * (n * R) ^ 2`, which fits `wc` (`NativeVerifier.border_word_estimates`).

`DiagonalScale.diagonalLiterals` reads off from `DiagonalScale` the bounds on the public literals
of the run, the scalars that the verifier writes into its words.
`DiagonalScale.index_lt_two_pow` puts the exponent and index bounds of the Cartier entry below
the word, from the parser's share of the large clock.

## Main definitions

* `DiagonalLayoutFits`: the layout tables, the static store and the verifier's time fit their
  reservations.
* `diagonalPortWidth`: the input width of a port of the private bucket.
* `DiagonalScale`: all bounds between the scales of one run.
* `DiagonalLiterals`: the bounds on the public literals of one run.

## Main results

* `exists_diagonalScale`: eventually some local clock, suffix and depth satisfy `DiagonalScale`.
* `DiagonalScale.diagonalLiterals`: the diagonal scales bound the public literals of the run.
* `DiagonalScale.index_lt_two_pow`: with `S ≤ clock`, the exponent bound and twice the index bound
  of the entry are below `2 ^ wc`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §19, proof of Theorem 12.2 (pp. 75–76)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly (capacity_laneBits)
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket (inputPortSize)
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open NativeBoundary RecordWords RecordWords.NativeLinked

/-- The layout tables fit their room, a quarter of the static store `pad` holds `quarter` words
and the rest holds the header, and running the verifier uses at most a quarter of the clock. -/
structure DiagonalLayoutFits (tableWords room quarter headerWords ticks pad clock : ℕ) : Prop where
  /-- The base records and halos fit the room. -/
  tables : tableWords ≤ room
  /-- The quarter store holds the decoded tables. -/
  quarter : quarter ≤ pad / 4
  /-- The header fits beside the quarter store. -/
  header : headerWords + pad / 4 ≤ pad
  /-- The verifier's ticks fit a quarter of the clock. -/
  time : ticks ≤ clock / 4

/-- The input width of a port of the private bucket at suffix `r`, depth `k + 1`, local clock `m`,
word width `wc` and large clock `clockC`. -/
abbrev diagonalPortWidth {K D : Type} [Fintype D] (T : BlockTables K D) (r k m wc clockC : ℕ) :
    ℕ :=
  inputPortSize (T.inputLanes r (k + 1)) (m.log2 / 20) 115 (RowAdjacency.busWidth 115 wc 0 clockC)
    wc

/-- The bounds between the scales of one diagonal verifier run: input length `n`, `R` active
words, the border size `sz`, word width `wc`, short clock `clock`, large clock `clockC`, local
clock `m`, suffix `r`, depth `k + 1`, the record charge `Rc`, the static store `pad` and the
header budget `budget`. They involve only the public dimensions, before the graph advice is
chosen. -/
structure DiagonalScale {K D : Type} [Fintype D]
    (T : BlockTables K D) (card : ℕ) (i t : Params)
    (per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ) : Prop where
  /-- The input length is large. -/
  large : 4096 ≤ n
  /-- The register count is at most the word width. -/
  registers : rV ≤ wc
  /-- The clock covers the input. -/
  inputTime : n ≤ clock
  /-- The clock is at most the reservation volume. -/
  clockMax : clock ≤ n * R
  /-- Every operand of the linked program fits. -/
  operand : Fits wc (maxOperand (NativeLinked.program.map RegisterTrace.Jobs.Instruction.native))
  /-- The verifier's space and its stacks fit. -/
  space : Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
    6 * ((2 * n - 1) + 1) + sz + 2 * n + 2)
  /-- The local clock is not tiny. -/
  ambient : 256 ≤ m
  /-- The local clock is at most the input length. -/
  size : m ≤ n
  /-- The physical bucket bounds. -/
  profile : BorderBucketBounds m (T.inputLanes r (k + 1)) (m.log2 / 20)
    (RowAdjacency.busWidth 115 wc 0 clockC) wc
  /-- The large clock pays for the parser. -/
  parser : R * n * (84 * wc + 418) + 14 * columnParameterBudget (sz + n + wc) + 21 ≤ clockC
  /-- The parser's literal tape fits the lane capacity. -/
  tape : R * (2 * n - 1) * 6 + R * n + columnParameterBudget (sz + n + wc) + clockC ≤
    2 ^ (T.inputLanes r (k + 1) + m.log2 / 20)
  /-- The lane base fits the word. -/
  base : Fits wc (2 ^ T.inputLanes r (k + 1) * 2 ^ (m.log2 / 20) + 2 ^ (m.log2 / 20))
  /-- Local compilation and the signed processor share a root and a padding bound. -/
  jobs : DiagonalJobRoom T card (k + 1) (diagonalPortWidth T r k m wc clockC) rV wc m hdrBound
    c_loc d_loc n
  /-- Every claim coordinate is below `2 ^ m.log2`. -/
  copies : T.localCopyBound (k + 1) (diagonalPortWidth T r k m wc clockC) < 2 ^ m.log2
  /-- The layout tables, fixed headers and execution fit their reservations. -/
  layout :
    let depth := k + 1
    let h := T.inputLanes r depth
    let W := diagonalPortWidth T r k m wc clockC
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let baseB := diagonalBaseLength T depth W W.size (clockRoot m)
        m (localPadded T depth W) q wc hdrBound
    let haloB := unionLengthBound T T.fieldGrowth depth W
    let outB := T.outputBases depth h
    let stages := depth * T.degrees.length
    let deg := 2 ^ T.degrees.headD T.port
    let tables := 2 ^ stages * outB * (baseB + haloB)
    let header := 95 + rV + 2 * stages + card + (2 * card * card + card) + 4 * (wc + 1) +
      diagonalPrefixBudget rV wc + 6 * budget
    DiagonalLayoutFits tables ((sz + n + wc + 1) ^ 2)
      (4 * ((deg + 20) * (sz + n + wc + 1) ^ 2)) header
      (2 * budget + 1000 * (wc + 1) ^ 4 * diagonalScheduleWork T i t (T.degrees.map (2 ^ ·)).sum
        per deg C card hdrBound r depth h W Rc wc m) pad clock
  /-- The decision tree's arithmetic and the public directory fit one word. -/
  directory : DiagonalDirectoryFits T C e n R wc m (k + 1) (T.inputLanes r (k + 1))
    (diagonalPortWidth T r k m wc clockC) r (2 ^ T.degrees.headD T.port)

section Steps

variable {K D : Type} [Fintype D] {T : BlockTables K D}

/-- The lane base at the large clock `U = ⌈R * n ^ (1 + b)⌉₊` fits the word: the lane capacity
gives `2 ^ laneBits (2 * U) low * 2 ^ low ≤ 4 * U` once `2 ^ low ≤ n`, and `U ≤ (n * R) ^ 2`. -/
private theorem fits_laneBits_base {n R wc low : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlow : 2 ^ low ≤ n) (hR1 : 1 ≤ R) (hfit : Fits wc (2048 * (n * R) ^ 2)) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    Fits wc (2 ^ Butterfly.laneBits (2 * U) low * 2 ^ low + 2 ^ low) := by
  intro U
  have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hlow
  have hnU : n ≤ U := le_large_clock hR1 hb0
  have hc := (capacity_laneBits (2 * U) low).2
  rw [max_eq_left (by omega : 2 ^ low ≤ 2 * U), pow_add, ← Nat.mul_assoc] at hc
  have hU := large_clock_le_sq (R := R) hn1 hb1
  have hnR := Nat.le_mul_of_pos_right n hR1
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  fits

/-- The bounds of the diagonal scales that do not involve the tables: for `0 ≤ b < 1` and
`0 < σ < ρ ≤ 1`, eventually `4096 ≤ n`, `4 * (desc M + clock)` for the verifier's budget
`desc M`, the operands, the space and `2048 * (n * R) ^ 2` fit the word, the advice fits the short
clock, `c ≤ wc`, a polynomial `f` of `M` stays below `R`, and the short clock lies between `n` and
`n * R`. -/
private theorem eventually_diagonal_words {b ρ σ : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hσ0 : 0 < σ)
    (hσρ : σ < ρ) (hρ1 : ρ ≤ 1) {f desc : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hdesc : PolynomiallyBounded desc) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
      let sz := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
      let M := sz + n + wc
      let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      Fits wc (4 * (desc M + clock)) ∧
        (∀ len ≤ desc M, 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16) ∧
        4096 ≤ n ∧ f M ≤ R ∧ c ≤ wc ∧ n ≤ clock ∧ clock ≤ n * R ∧ Fits wc (2048 * (n * R) ^ 2) ∧
        Fits wc (maxOperand (NativeLinked.program.map RegisterTrace.Jobs.Instruction.native)) ∧
        Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
          6 * ((2 * n - 1) + 1) + sz + 2 * n + 2) := by
  have hw := polynomiallyBounded_border_wordWidth hρ1
  -- `2 ^ c ≤ R < 2 ^ wc` gives `c ≤ wc`.
  have hpoly : PolynomiallyBounded fun M => f M + desc M + columnParameterBudget M + M + 2 ^ c := by
    fun_prop
  filter_upwards [eventually_window_advice_le b hσ0 hσρ hw hdesc 100000,
    eventually_border_resource_le hσ0 hσρ hw hpoly 1, eventually_copy_le_short_clock hb1 1000,
    eventually_ge_atTop 4096, eventually_ge_atTop
      (maxOperand (NativeLinked.program.map RegisterTrace.Jobs.Instruction.native))]
    with n hadv hpay hcopy hn hop
  intro R wc sz M clock
  replace hpay : f M + desc M + columnParameterBudget M + M + 2 ^ c ≤ R := by
    rw [one_mul] at hpay
    unfold M wc R
    push_cast
    exact hpay
  have hc : 2 ^ c ≤ R := (Nat.le_add_left ..).trans hpay
  generalize 2 ^ c = P at hpay
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  obtain ⟨-, -, h4pow, hFit⟩ := NativeVerifier.border_word_estimates (n := n) (R := R)
    ((by decide : 4 ≤ 4096).trans (hn.trans (Nat.le_mul_of_pos_right n hR1)))
  have hclk : clock ≤ n * R := short_clock_le (le_trans (by decide) hn) hb0
  have h1000 : 1000 * R ≤ clock := hcopy R
  have hnR := Nat.le_mul_of_pos_right n hR1
  have hRnR := Nat.le_mul_of_pos_left R (le_trans (by decide) hn)
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  have hRn := Nat.mul_comm R n
  have hcol : counterSpan (n * 2) sz n ≤ columnParameterBudget M := counterSpan_eq_card .. ▸
    card_signedColumnParam_le (by omega) (by omega)
  have hR2n : R * (2 * n - 1) ≤ 2 * (n * R) :=
    (Nat.mul_le_mul_left R (Nat.sub_le _ _)).trans_eq (by ring)
  have hspace : NativeVerifier.space sz n (2 * n - 1) R ≤
      100 * (n * R) + 10 * columnParameterBudget M + 100 := by
    dsimp only [NativeVerifier.space, NativeVerifier.stackBase, NativeVerifier.packedLayout]
    omega
  refine ⟨by fits, ?_, hn, by omega, (hFit.lt_of_pow_le (hc.trans (by omega))).le,
    by omega, hclk, hFit, by fits, by fits⟩
  unfold M wc R clock
  push_cast
  exact hadv

end Steps

/-- **The diagonal scales.** For block tables `T`, the constants of the verifier and a polynomially
bounded header budget `budget`, there are exponents `0 < σ < ρ < b < 1` and a polynomially bounded
static store `pad`, with the graph reservation at `b` and `ρ`, such that eventually in `n` the
verifier's budget `lim` and its advice fit the word and the short clock, and some local clock
`m ≥ threshold`, large clock `clockC`, suffix `r` and depth `k + 1` satisfy `DiagonalScale`,
with the record charge of the schedule. The scales are chosen before the graph advice, so the same
constants cover the template and every actual query. -/
theorem exists_diagonalScale {K D : Type} [Fintype D] (T : BlockTables K D) (card : ℕ)
    (i t : Params) (per C e rV progLen hdrBound threshold c_loc d_loc : ℕ) (C_en : ℝ)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {budget : ℕ → ℕ} (hb : PolynomiallyBounded budget) :
    ∃ (b ρ σ : ℝ) (pad : ℕ → ℕ), b < 1 ∧ ρ < b ∧ 0 < σ ∧ σ < ρ ∧
      PolynomiallyBounded pad ∧ AugmentedGraphReservation b ρ emit addr sel cmp family alu ∧
      ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let sz := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
        let M := sz + n + wc
        let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
        let lim := diagonalVerifierBudget progLen pad M
        Fits wc (4 * (lim + clock)) ∧
        (∀ len ≤ lim, 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16) ∧
        ∃ m clockC r k, threshold ≤ m ∧
          DiagonalScale T card i t per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k
            (diagonalRecordCharge (T.inputLanes r (k + 1)) (diagonalPortWidth T r k m wc clockC)
              (2 ^ T.degrees.headD T.port) (k + 1) C_en)
            (pad M) (budget M) := by
  -- `omega` cannot see that a power is positive, so name the degree.
  obtain ⟨deg, hdeg⟩ : ∃ deg, 2 ^ T.degrees.headD T.port = deg := ⟨_, rfl⟩
  -- Fix the schedule and its work polynomial before choosing `ρ`.
  obtain ⟨_, divSched, b, hb0, hb1, η_room, hη_room, hRoomSched⟩ :=
    exists_localRoom_work_schedule T card (max threshold 256) c_loc d_loc rV hdrBound i t
      (T.degrees.map (2 ^ ·)).sum per deg C C_en
  obtain ⟨η_par, hη_par, hParser⟩ := exists_diagonal_parser_capacity hb0
  obtain ⟨ρ, hρ0, hρ_lt, hAugRes⟩ := exists_augmented_reservation_below hb0 hb1
    (lt_min hη_room hη_par) emit addr sel cmp family alu
  obtain ⟨hρb, hρ_room, hρ_par⟩ := by simpa only [lt_min_iff] using hρ_lt
  obtain ⟨pad, hpad, hreserve⟩ := exists_diagonal_padding rV card deg T.degrees.length hb
  refine ⟨b, ρ, ρ / 2, pad, hb1, hρb, half_pos hρ0, half_lt_self hρ0, hpad, hAugRes, ?_⟩
  -- One polynomial of the auxiliary size `M` collects everything that `R` pays for.
  have hpoly : PolynomiallyBounded fun M =>
      4 * (2 * (M + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) + deg +
        C * (5 * M) ^ e * ((M + 1) ^ 2 + 1) + budget M := by
    fun_prop
  filter_upwards [eventually_diagonal_words hb0.le hb1 (half_pos hρ0) (half_lt_self hρ0)
      (hρb.trans hb1).le hpoly (polynomiallyBounded_diagonalVerifierBudget progLen hpad) rV,
    hRoomSched ρ hρ0 hρ_room 8, hParser ρ hρ0 hρ_par _ (half_pos hρ0) (half_lt_self hρ0)]
    with n ⟨hf, hadv, hn4096, hpay, hrV, hin, hclk, hFit, hop, hsp⟩ hRoom ⟨hParser, hTape⟩
  intro R wc s M clock lim
  -- Restate the facts that `omega` reads in terms of the scales.
  replace hpay : 4 * (2 * (M + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) + deg +
      C * (5 * M) ^ e * ((M + 1) ^ 2 + 1) + budget M ≤ R := hpay
  let m := ⌊(n : ℝ) ^ (1 / ((d_loc + 1 : ℕ) : ℝ))⌋₊
  let depth := ⌈logb 2 (m : ℝ) / (divSched : ℝ)⌉₊
  let h := Butterfly.laneBits (2 * ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊) (m.log2 / 20)
  obtain ⟨hmTh, hDepthPos, hProf, jobs, records, r, hr, hwork⟩ := hRoom
  change T.inputLanes r depth = h at hr
  have hm := (floor_rpow_localClock (ε := 1 / ((d_loc + 1 : ℕ) : ℝ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d_loc) (by positivity)) n).2
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  obtain ⟨hW4, hpref⟩ := hreserve M
  have hclock := (fun X hX => by omega :
      ∀ X, 8 * (R + X) ≤ clock → 2 * budget M + X ≤ clock / 4) _ hwork
  have hjobs : T.outputBases depth h * 2 ^ r ≤ clock := by
    have := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1000 * (wc + 1) ^ 4)).trans
      ((Nat.le_add_left ..).trans hclock)
    simp +zetaDelta only [diagonalScheduleWork, diagonalWork, Nat.mul_add_one] at this ⊢
    exact (Nat.le_trans (by omega) this).trans (Nat.div_le_self _ 4)
  have hmM : m ≤ M := hm.trans (by omega)
  have hdir := records.diagonalDirectoryFits (adm := C) (e := e) (R := R) (deg := deg)
    (by linarith [hProf.wordWidth]) hm
    (le_trans (by gcongr <;> omega) ((Nat.le_add_right _ _).trans hpay)) (hjobs.trans hclk)
    (hFit.of_le (Nat.mul_le_mul_right _ (by norm_num)))
  -- Replace the positive depth by a successor and use the same suffix for every query.
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hDepthPos)
  change depth = k + 1 at hk
  subst hdeg
  refine ⟨hf, hadv, _, _, r, k, (le_max_left ..).trans hmTh, hn4096, hrV, hin, hclk, hop, hsp,
    (le_max_right ..).trans hmTh, hm, ?_, hParser, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [diagonalPortWidth, ← hk, hr]
  · exact hProf
  · exact hTape _
  · exact fits_laneBits_base hb0.le hb1.le ((Nat.pow_le_pow_right (by decide)
      (Nat.div_le_self _ 20)).trans ((Nat.log2_self_le (by omega : m ≠ 0)).trans hm)) hR1 hFit
  · exact jobs
  · exact records.copies
  · exact ⟨records.tables.trans ((Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_add_left ..))
      (by omega)).trans_eq (sq _).symm), hW4, hpref _ wc (Nat.le_succ_of_le
      (records.depth_le.trans ((Nat.log2_le_self _).trans hmM))) (Nat.le_add_left ..),
      hclock⟩
  · exact hdir

/-- The public literals of one diagonal verifier run fit the word width `wc`: the leaves of the
literal tape with seven words to spare, the large clock `clockC`, the input length `n`, the `R`
active words and the border size `sz`. The lane count `h` is below `wc`, and `2 ^ low` is below
the short clock `clock`. -/
structure DiagonalLiterals (n R sz wc clock clockC low h : ℕ) : Prop where
  /-- The leaves of the literal tape, with seven words to spare, fit the word (the form in which
  `diagonal_job_column` takes them). -/
  leaves : Fits wc ((NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves + 7)
  /-- The large clock fits the word. -/
  largeClock : Fits wc clockC
  /-- The lane count is below the word width. -/
  lanes : h < wc
  /-- `2 ^ low` is below the short clock. -/
  time : 2 ^ low < clock
  /-- The input length fits the word. -/
  input : Fits wc n
  /-- The number of active words fits the word. -/
  processors : Fits wc R
  /-- The border size fits the word. -/
  size : Fits wc sz

/-- **The public literals at the diagonal scales.** The diagonal scales of a run give its public
literals at `low = m.log2 / 20` and `h = T.inputLanes r (k + 1)` lanes: the verifier's space
bounds the literal tape, the input length, the active words and the border size; the literal
tape and the lane base bound the large clock, and the lane base bounds the lane count; and
`2 ^ low < m ≤ n ≤ clock`. -/
theorem DiagonalScale.diagonalLiterals {K D : Type} [Fintype D] {T : BlockTables K D} {card : ℕ}
    {i t : Params}
    {per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ}
    (s : DiagonalScale T card i t per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc
      pad budget) :
    DiagonalLiterals n R sz wc clock clockC (m.log2 / 20) (T.inputLanes r (k + 1)) := by
  have hm := s.ambient
  have hspace := s.space
  have hleaves := (adviceLength_bounds wc sz n (2 * n - 1) R 0).1
  have hbase := s.base
  have htape := s.tape
  rw [pow_add] at htape
  have hlog : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact
    { leaves := by fits
      largeClock := by fits
      lanes := (Nat.pow_lt_pow_iff_right (by decide)).mp
        (show Fits wc (2 ^ T.inputLanes r (k + 1)) by fits)
      time := (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le
        ((Nat.log2_self_le (by omega)).trans (s.size.trans s.inputTime))
      input := by fits
      processors := by fits
      size := by fits }

/-- **The entry's index and exponents fit the word at the diagonal scales.** When `S ≤ clock`,
the exponent bound `R * (2 * n - 1)` and twice the index bound `4 * (R * (2 * n - 1) + S + 2)` are
below `2 ^ wc`: `clock ≤ n * R` (`clockMax`), the parser's share of the large clock `clockC`
covers both, and `clockC` fits the word. -/
theorem DiagonalScale.index_lt_two_pow {K D : Type} [Fintype D] {T : BlockTables K D}
    {card : ℕ} {i t : Params}
    {per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ}
    (hscale : DiagonalScale T card i t per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r
      k Rc pad budget) {S : ℕ} (hS : S ≤ clock) :
    R * (2 * n - 1) < 2 ^ wc ∧ 2 * (4 * (R * (2 * n - 1) + S + 2)) < 2 ^ wc := by
  have := hscale.clockMax
  have := Nat.mul_le_mul_left R (Nat.sub_le (2 * n) 1)
  have : R * (2 * n) = 2 * (R * n) := by ring
  have := Nat.mul_le_mul_left (R * n) (Nat.le_add_left 418 (84 * wc))
  have := Nat.mul_comm n R
  have := hscale.parser
  have := fits_iff.mp hscale.diagonalLiterals.largeClock
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
