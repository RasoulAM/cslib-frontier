/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.OfWordRAM.Layout
public import CslibFrontier.DataStructure.Dictionary.CellProbe.OuterGame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Amortized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Dictionary with `1800028 R + 135 w` Additive Redundancy (Section 5 Large-`R` Regime)

End-to-end flat Word-RAM (`Basis.exact` and `Basis.standard`) theorems and
`Randomized.ObliviousSequenceImpl` certificates for the **Section 5 large-redundancy,
expected-amortized regime** of Theorem 1.1 of [LiLiangYuZhou2024] (`arXiv:2310.20536v1`, Section 1,
Theorem 1.1 and footnote 2, printed p. 1 / PDF p. 2; Section 5, printed pp. 24–35 / PDF pp. 25–36;
Section 5.6, printed pp. 34–35 / PDF pp. 35–36). Lemma 5.3's `O((N + M) log* N)` expected rehashing
bound (Section 5.5, stated on printed p. 33 / PDF p. 34, proof on printed p. 34 / PDF p. 35) is
**not** stated as a standalone Word-RAM theorem here: `initTime_le`'s `O_{q_min, p_max}(n * log* n)`
initial build and sampling bound comes directly from `Init.exists_initTree_core` (not `RehashExec`),
while `TreeSchedule.expectedCost_runIdealTruncSteps_sqQueryCost_le` in `RehashExec` supplies the
post-initialization `O(M * log* n)` resampling bound (yielding `240 * M * Nat.logStar n`, scaled by
`cUpdReh * (maxLevelStepCost q_min p_max + 1)`), relaxed into `amortCharge`. This covers only the
Section 5 large-`R` regime (`#5349` remains open for a standalone Word-RAM Lemma 5.3,
Section 4's smaller-`R` construction, Theorem 1.2, dynamic resizing, and
universes outside `ValidRegime`). No matching lower-bound tightness theorem is stated here.

The dictionary samples all of its own hash seeds and leaf dynamic-matching scheme during
initialization on arbitrary dirty memory, stores up to `n` key-value pairs from `Fin U × [0, V)`
in `fullSpaceWords h w` contiguous `w`-bit words plus `1` persistent register (`Dispatch.baseReg`),
answers every `query` in deterministic `O_{q_min, p_max}(1)` worst-case steps, initializes in
`O_{q_min, p_max}(n * log* n)` expected steps, and executes every valid oblivious sequence of
`insert`, `delete`, and `query` operations in `O_{q_min, p_max}(log* n + log(n / R))` expected
amortized steps per update (plus `O(n)` initial potential).

## Main definitions

* `obliviousImpl`: `noncomputable` `Basis.exact` `Randomized.ObliviousSequenceImpl` certificate for
  `(Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)` with `space = fullSpaceWords`,
  `initPotential = cInitPot * n`, and `charge = amortCharge q_min p_max n R`.
* `obliviousImplStandard`: `noncomputable` `Basis.standard` `Randomized.ObliviousSequenceImpl`
  certificate with the same exposed `space`, `spanTime`, `setupTime`, `initPotential`, and `charge`.

## Main results

* `persCount_subroutineCode`: `subroutineCode h w` keeps exactly `1` persistent register (also
  applies to `(subroutineCode h w).toStandard`, whose `input` is definitionally equal).
* `space_bits_le`: `fullSpaceWords h w * w ≤ infoBits U V n + 1800028 * R + 134 * w` (for all `w`).
* `total_bits_le_benchmarkBits`: including the single persistent register,
  `(fullSpaceWords h w + persCount (subroutineCode h w).input) * w ≤`
  `benchmarkBits U V n + 1800028 * R + 135 * w` in `ℝ` (for all `w`).
* `initTime_le`: `(safeChargeImpl h hU hV hfit).initTime ≤`
  `cInit * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n`.
* `seq_expected_amortized`, `seq_expected_amortized_standard`: end-to-end oblivious Las Vegas
  expected amortized bounds on `Basis.exact` and `Basis.standard` from arbitrary dirty memory,
  quantifying `∃ ν₀` before `∀ ops`.
* `query_worstCase_standard`: deterministic `ExecBounded` `Basis.standard` query bound of
  `cQuery * (maxLevelStepCost q_min p_max + 1)` steps (for `Basis.exact`, use
  `Dispatch.query_worstCase_steps` directly).
* `not_readsWidth_subroutineCode_standard`: none of `initFresh`, `initClear`, or `code` of
  `(subroutineCode h w).toStandard` executes a width-reading ALU operation (`Op.ReadsWidth`; for
  `Basis.exact`, use `Dispatch.not_readsWidth_subroutineCode` directly).
* `obliviousImpl_hasStepsBy_bounded`, `obliviousImplStandard_hasStepsBy_bounded`:
  `ObliviousSequenceImpl.HasStepsBy` companions certifying every intermediate load and store during
  operations stays in `[0, base + fullSpaceWords h w)` via
  `ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))` (exact at `base = 0`).
* `initClearTime_le`: `(obliviousImpl h hU hV hfit).initClearTime ≤`
  `(cInit + 550) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n` (also applies to
  `obliviousImplStandard`, whose `initClearTime` is definitionally equal).

## Source correspondence and deviations (`arXiv:2310.20536v1`)

1. **Large-`R` regime only:** `ValidRegime` requires `1 ≤ R ≤ n` and `n ^ 10 ≤ R ^ 10 * Nat.log 2 n`
   (slightly stronger than `R ≥ n / (log₂ n) ^ 0.1` because of the floor in `Nat.log 2 n`).
   Section 5 states `N / log^{0.1} N ≤ R ≤ N / 2^{log* N}` (printed p. 25 / PDF p. 26); internally,
   `effRedundancy` clamps `R` to `max 1 ⌊n / max 256 (2 ^ Nat.logStar n)⌋` (so whenever
   `Nat.logStar n < 8`, e.g., `n = 2 ^ (2 ^ 300)` where `Nat.logStar n = 6`, it also clamps `R` in
   `(⌊n / 256⌋, n / 2 ^ Nat.logStar n]` down to `⌊n / 256⌋`). Section 4's `O(log log n)` small-`R`
   construction, Theorem 1.2 (strongly history-independent dictionary, printed p. 2 / PDF p. 3),
   high-probability bounds, and dynamic resizing (Section 1, footnote 2) are not covered.
2. **Redundancy constant, word rounding, and working-space containment:** `1800028 * R + 134 * w`
   bits (`+ 135 * w` with the persistent register) rather than `1 * R` in Theorem 1.1 (matching
   Section 5's `O(R)` when `w = O(R)`, implying `log₂ V = O(R)` under `Fits w V`; `w` is uncapped,
   so `o(1)` bits/key needs `R, w = o(n)`). Unformalized remark: recovering `1 * R` space
   requires integer-floor rescaling `R' = ⌊(R - 135 * w) / 1800028⌋` with `1 ≤ R' ≤ n` and
   `n ^ 10 ≤ R' ^ 10 * Nat.log 2 n`; preserving the `O(log* n + log(n / R))` update-time bound
   additionally requires `135 * w` bounded away from `R` (e.g., `135 * w ≤ R / 2`, so `R' = Ω(R)`).
   To fit `ExecStepsOfFn` and `ObliviousSequenceImpl`, `seq_expected_amortized`,
   `seq_expected_amortized_standard`, the bundled `setup_exec`/`steps_exec` fields and derived
   `initFresh_exec`/`initClear_exec` of `obliviousImpl`/`obliviousImplStandard` (since `span_exec`
   and `zeroFillCode_exec` use `ExecWithin`), and `Dispatch.initFresh_exec_coupled` are certified
   only with `ExecCodeDist` and record only post-state
   `Modifies (Block.mk base (fullSpaceWords h w)).footprint` (which alone does not exclude
   transient reads or write-and-restore scratch outside `[base, base + fullSpaceWords h w)`).
   Intermediate-access containment in `[0, base + fullSpaceWords h w)` (exact
   `[0, fullSpaceWords h w)` at `base = 0`; no `≥ base` lower bound when `base > 0`) is certified
   for operation sequences by `obliviousImpl_hasStepsBy_bounded` and
   `obliviousImplStandard_hasStepsBy_bounded` (via `ExecStepsBy` and `ExecCodeDistBounded`), per
   operation by `Dispatch.exec_op_coupled` (`ExecCodeDistBounded`), for queries by
   `query_worstCase_standard` and `Dispatch.query_worstCase_steps` (`ExecBounded`), and for
   `Basis.exact` `initSetup` by `Dispatch.setup_exec_coupled` (`ExecCodeDistBounded`; no standalone
   `Basis.standard` theorem is exported, though it lifts via
   `ExecCodeDistBounded.mapSimulates .exactStandard`).
3. **Key-value payloads:** `1 ≤ V < 2 ^ w` via spillover and the root value pool. This is stronger
   than Section 5's keys-only presentation and matches Theorem 1.1's key-value setting restricted
   to single-word `V < 2 ^ w` (not stronger than Theorem 1.1).
4. **Polynomial universe:** `1 ≤ p_min`, `1 ≤ q_min`, `1 ≤ q_max`, and
   `n ^ (1 + p_min / q_min) ≤ U ≤ n ^ (1 + p_max / q_max)` (matching Section 5's `U = N ^ (1 + α)`,
   which Theorem 1.1 omits), excluding both dense/near-linear `U < n ^ (1 + p_min / q_min)` and
   super-polynomial `U`. Both `thresholdN q_min p_max` and `maxLevelStepCost q_min p_max` depend on
   the raw integers `q_min` and `p_max`, not on the reduced fractions `p_min / q_min` and
   `p_max / q_max`.
5. **Large-`n` threshold:** `n ≥ thresholdN q_min p_max ≥ 2 ^ (2 ^ 300)`.
6. **Single-word bounds:** strict `Fits w U` and `Fits w V` (so `w > (1 / 2) * log₂ (U * V)`),
   excluding `U = 2 ^ w`, `V = 2 ^ w`, and multi-word keys or values; `Fits w (U + n)` is not
   required.
7. **Address-space fit:** `Fits w (base + fullSpaceWords h w)` (automatic at `base = 0` via
   `Layout.fits_fullSpaceWords`).
8. **Time model:** oblivious Las Vegas **expected amortized** update time
   `O_{q_min, p_max}(log* n + log(n / R))` with `cInitPot * n = O(n)` initial potential and
   `O_{q_min, p_max}(n * log* n)` expected initialization (rather than per-operation unamortized
   "expected time" in Theorem 1.1, with no standalone Lemma 5.3 theorem: `initTime_le` comes
   directly from `Init.exists_initTree_core`, while `RehashExec`'s post-initialization
   `O(M * log* n)` resampling bound is relaxed from `log* n` to `log* n + log(n / R)` per update in
   `amortCharge`). Queries are deterministic `O_{q_min, p_max}(1)` **worst-case** and execute zero
   `.rand` steps via `ExecBounded`, although `Dispatch.opCode` is not syntactically `IsRandFree`
   because its update arms resample seeds (`#20712`; Section 5.6); both `query_worstCase_standard`
   and `Dispatch.query_worstCase_steps` permit writes inside `[base, base + fullSpaceWords h w)`
   (not asserted read-only `z.mem = x.mem`), and `query_worstCase_standard` omits the
   `obsSW`-preservation conjunct retained by `Dispatch.query_worstCase_steps`.
9. **Code, charging, registers, and randomness:** `Dispatch.opCode` is parameter-free (hence of a
   single finite constant size, with no explicit numeric size bound) yet `noncomputable` (extracted
   via `Classical.choose`), linked to `(subroutineCode h w).code` by `Dispatch.subroutineCode_code`;
   `allocSpan` and `initSetup` (hence `subroutineCode`, with `k_init = 0` and
   `initParams := Fin.elim0`, so no runtime init-parameter registers) are `(h, w)`-indexed
   `noncomputable` programs with no code-size upper bound. Internal tag dispatch is charged inside
   `opCode`, while `prepare`, external `decode` (reading registers `3` and `4` on `query` while
   `output` is register `3`, treating any nonzero tag in register `3` as `some (some (regs 4))`,
   with no `NativeResultRecoding` certificate), and the trailing `+ 1` `halt` instruction are
   uncharged. `¬ReadsWidth` rules out width-reading ALU operations (`Op.ReadsWidth`), while
   `allocSpan` embeds `fullSpaceWords h w`, `initSetup` writes all `101` words of
   `initHeaderCfgWord h w`—the `6`-word `physPrefixLens h w` header and `95`-word
   `canonicalCfgWord h w` table (including `w` at slot `2` / `base + 8`, `streamBase` at slot `3`,
   `coreRadixBases h w` at slots `33`–`35`, `coreWords h w` at slot `36`, `scratchWords` at slot
   `37`, `barrettMuLo`/`barrettMuHi` at slots `53`–`54`, `clmulWords` at slot `77`, and
   `fullSpaceWords h w` at slot `94` / `base + 100`)—and `opCode` reads the stored `w` (`base + 8`)
   and `fullSpaceWords h w` (`base + 100`) from memory. `initSetup` then invokes the `h`-indexed,
   `w`-independent emitter chosen via `Classical.choose` from `Init.exists_initTree_core` (its proof
   witness embeds only the `depth + 1` canonical level-descriptor rows as `h`-indexed constants,
   though the existential statement enforces only `w`-independence, `¬ReadsWidth`, the
   postcondition, and the `O_{q_min, p_max}(n * log* n)` expected-time bound). The universal
   `noncomputable` `ℕ` constants `rSubconst`, `cQuery`, `cUpd`, `cInit`, and `cInitPot` have no
   explicit numeric upper bound; alongside the `1` persistent register `baseReg`, the
   `rSubconst - 1` transient caller-overwritable registers are marked `input` and excluded from
   `total_bits_le_benchmarkBits`. Both `Basis.exact` and `Basis.standard` include unit-cost `mul`,
   `div`, and `mod`, and native `Instr.rand dst src` draws an exact uniform value in
   `Fin (regs src + 1)` (`[0, regs src]`, including non-power-of-two bounds) in `1` step
   (repo-standard randomized Word-RAM).
10. **Concrete mechanisms:** `trinomialPolyHash` below `childRouterThreshold`, `effRedundancy`
    clamping, `O_{q_min, p_max}(n_ℓ ^ 2)` subtree and in-place `ℓ = 0` rehashing, root B-tree and
    SWAR storage, and always-full sentinel padding (`n` active keys quiescently, `n - 1` mid-swap,
    deleting before inserting).

## Implementation notes

* `Dispatch.safeChargeImpl` is retained (not superseded): `Randomized.StateTransitionImpl`'s
  unconditional `seedLaw` cannot hold the history-coupled resampling bound, so `safeChargeImpl`
  carries a coarse `O_{q_min, p_max}(n ^ 2)` update charge while supplying `ExecStepsOfFn`,
  `prepare`, `span_exec`, and `clear_nodup`. `obliviousImpl` and `obliviousImplStandard` are the
  certificates carrying `amortCharge`.
* `obliviousImplStandard` transports `obliviousImpl` to `(subroutineCode h w).toStandard` via
  `ObliviousSequenceImpl.toStandard` (using the exposed `ObliviousSequenceImpl.mapSimulates`
  in `CslibFrontier/DataStructure/WordRAM/Randomized/ObliviousSequence.lean`), keeping `space`,
  `spanTime`, `setupTime`, `charge`, `initPotential`, `initTime`, and `initClearTime`
  definitionally visible to callers. The
  bundled `setup_exec` and `initFresh_exec` of `obliviousImpl` and `obliviousImplStandard` inherit
  `ObliviousSequenceImpl`'s zeroed-footprint precondition (discarded in the proof), whereas
  `seq_expected_amortized`, `seq_expected_amortized_standard`, `Dispatch.initFresh_exec_coupled`,
  `Dispatch.setup_exec_coupled`, and `initClear_exec` accept arbitrary dirty memory.
* `space_bits_le` and `total_bits_le_benchmarkBits` hold trivially at `w = 0` (`0 ≤ RHS`). For
  `0 < w`, the `- 1` in `(B + w - 1) / w * w ≤ B + w - 1` cancels the `+ 1` from
  `infoBits U V n < benchmarkBits U V n + 1`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.Probability
open Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.WordRAM.Randomized (ObliviousSequenceImpl ExecStepsBy)
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open Cslib.CellProbe (persCount persRegs mem_persRegs)
open Cslib.DataStructure.Dictionary.CellProbe (benchmarkBits benchmarkBits_eq)
open Cslib.BitString (clog_two_lt_logb_add_one)
open Cslib.DataStructure.Dictionary.DynamicMatching (Scheme schemePMF)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
  (ValidRegime canonicalSchedule infoBits)
open Dispatch Layout SubtreeRehash

variable {U V n R p_min q_min p_max q_max : ℕ}

/-! ## Section 1: Persistent Registers and Space Bounds -/

/-- `subroutineCode h w` retains a single persistent register (`Dispatch.baseReg`); the remaining
`rSubconst - 1` registers are caller-overwritable inputs. Because
`(subroutineCode h w).toStandard.input` is definitionally equal to `(subroutineCode h w).input`,
this theorem applies unchanged on `Basis.standard`. -/
theorem persCount_subroutineCode (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    persCount (subroutineCode h w).input = 1 := by
  have heq : persRegs (subroutineCode h w).input = {baseReg} := by
    ext i
    rw [mem_persRegs, subroutineCode_input, Finset.mem_singleton]
    exact ⟨fun hi => Classical.byContradiction (decide_eq_false_iff_not.mp hi),
      fun hi => decide_eq_false (not_not.mpr hi)⟩
  rw [persCount, heq, Finset.card_singleton]

private theorem space_bits_add_one_le_of_pos
    (h : ValidRegime U V n R p_min q_min p_max q_max) {w : ℕ} (hw : 0 < w) :
    fullSpaceWords h w * w + 1 ≤ infoBits U V n + 1800028 * R + 134 * w := by
  have hle := Nat.mul_le_mul_right w (fullSpaceWords_le (w := w) h)
  rw [Nat.add_mul] at hle
  have hdiv := Nat.div_mul_le_self (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) w
  have hc : layoutSpaceConst + 28 = 1800028 := rfl
  rw [hc] at hle hdiv
  omega

/-- Total memory-footprint space in bits: `fullSpaceWords h w * w` is at most
`infoBits U V n + 1800028 * R + 134 * w` (adding `1` persistent register adds `w`, giving
`135 * w`). Holds trivially at the degenerate boundary `w = 0` (`0 ≤ RHS`). -/
theorem space_bits_le (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    fullSpaceWords h w * w ≤ infoBits U V n + 1800028 * R + 134 * w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [Nat.mul_zero]
    exact Nat.zero_le _
  · exact (Nat.le_succ _).trans (space_bits_add_one_le_of_pos h hw)

/-- Total memory plus persistent-register space in real bits against
`benchmarkBits U V n = log₂ C(U, n) + n * log₂ V`:
`(fullSpaceWords h w + persCount (subroutineCode h w).input) * w ≤`
`benchmarkBits U V n + 1800028 * R + 135 * w`. For `0 < w`, the ceiling slack
`infoBits U V n < benchmarkBits U V n + 1` cancels the `- 1` in word rounding; at `w = 0`, the
bound holds trivially (`0 ≤ RHS`). -/
theorem total_bits_le_benchmarkBits (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    (((fullSpaceWords h w + persCount (subroutineCode h w).input) * w : ℕ) : ℝ) ≤
      benchmarkBits U V n + 1800028 * (R : ℝ) + 135 * (w : ℝ) := by
  have hnU : n ≤ U := by
    have h2 := h.two_mul_n_le_univ
    omega
  have hch : 0 < U.choose n := Nat.choose_pos hnU
  have hV : 0 < V := h.val_pos
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hbm : 0 ≤ benchmarkBits U V n := by
      rw [benchmarkBits_eq]
      exact add_nonneg
        (Real.logb_nonneg one_lt_two ((Nat.cast_one (R := ℝ)).symm.trans_le (Nat.cast_le.mpr hch)))
        (mul_nonneg (Nat.cast_nonneg n)
          (Real.logb_nonneg one_lt_two
            ((Nat.cast_one (R := ℝ)).symm.trans_le (Nat.cast_le.mpr hV))))
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    rw [Nat.mul_zero, Nat.cast_zero, mul_zero, add_zero]
    linarith
  · have hinfo : (infoBits U V n : ℝ) < benchmarkBits U V n + 1 := by
      have hVp : 0 < V ^ n := Nat.pow_pos hV
      have hlt := clog_two_lt_logb_add_one (Nat.mul_pos hch hVp)
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.logb_mul (Nat.cast_ne_zero.mpr hch.ne')
          (pow_ne_zero n (Nat.cast_ne_zero.mpr hV.ne')),
        Real.logb_pow, ← benchmarkBits_eq] at hlt
      exact hlt
    have hnat : (fullSpaceWords h w + persCount (subroutineCode h w).input) * w + 1 ≤
        infoBits U V n + 1800028 * R + 135 * w := by
      rw [persCount_subroutineCode, Nat.add_mul, Nat.one_mul]
      have hs := space_bits_add_one_le_of_pos h hw
      omega
    have hreal : (((fullSpaceWords h w + persCount (subroutineCode h w).input) * w + 1 : ℕ) : ℝ) ≤
        ((infoBits U V n + 1800028 * R + 135 * w : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hreal ⊢
    linarith

/-! ## Section 2: Initialization, Expected Amortized Sequences, and `Basis.standard` Lifting -/

private theorem initPot_eq (m : ℕ) : 3 * potWeight * 10100 * m = cInitPot * m := by
  dsimp only [cInitPot]
  ring

private theorem initTime_nat_le (h : ValidRegime U V n R p_min q_min p_max q_max) :
    3 + setupTimeBound q_min p_max n ≤
      cInit * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n := by
  let Mq := maxLevelStepCost q_min p_max + 1
  have hpos : 0 < Mq * n * Nat.logStar n :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le Nat.zero_lt_two h.two_le_n))
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.three_le_logStar)
  have h436 : 436 ≤ 436 * (Mq * n * Nat.logStar n) := Nat.le_mul_of_pos_right 436 hpos
  dsimp only [setupTimeBound, cInit]
  calc
    3 + (433 + 3 * (cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n))
        = 436 + 3 * cInitTree * (Mq * n * Nat.logStar n) := by
          dsimp only [Mq]
          ring
    _ ≤ 436 * (Mq * n * Nat.logStar n) + 3 * cInitTree * (Mq * n * Nat.logStar n) :=
          Nat.add_le_add_right h436 _
    _ = (3 * cInitTree + 436) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n := by
          dsimp only [Mq]
          ring

/-- Expected initialization time of `initFresh` is `O_{q_min, p_max}(n * log* n)`:
`(safeChargeImpl h hU hV hfit).initTime ≤`
`cInit * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n` (also applies to
`(safeChargeImpl h hU hV hfit).toStandard`, `obliviousImpl`, and `obliviousImplStandard`, whose
`initTime` is definitionally equal). -/
theorem initTime_le {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    (safeChargeImpl h hU hV hfit).initTime ≤
      ((cInit * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞) := by
  change ((3 : ℕ) : ℝ≥0∞) + ((setupTimeBound q_min p_max n : ℕ) : ℝ≥0∞) ≤ _
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (initTime_nat_le h)

private theorem execStepsOfFn_mono {Seed : Type}
    {step₁ step₂ : Dictionary.State U → Dynamic.Op U → Data rSubconst →
      PMF (Data rSubconst) → ℝ≥0∞ → Prop}
    {post : (o : Dynamic.Op U) → Data rSubconst → Seed → Dictionary.State U →
      Data rSubconst → o.Result → Prop}
    {s : (Dynamic.spec U V n).State} {ops : List (Dynamic.spec U V n).Op}
    {ν ν_f : PMF (Seed × Data rSubconst)} {T : ℝ≥0∞}
    (hex : SeedCoupled.ExecStepsOfFn (D := Dynamic.spec U V n) step₁ post s ops ν ν_f T)
    (himp : ∀ {st o x μ t}, step₁ st o x μ t → step₂ st o x μ t) :
    SeedCoupled.ExecStepsOfFn (D := Dynamic.spec U V n) step₂ post s ops ν ν_f T := by
  induction hex with
  | nil st ν' => exact .nil st ν'
  | cons hstep _ ih => exact .cons (fun p hp => ⟨himp (hstep p hp).1, (hstep p hp).2⟩) ih

/-- **End-to-end `Basis.exact` expected amortized theorem** (Section 5 large-`R`,
expected-amortized regime of [LiLiangYuZhou2024, Theorem 1.1], using Lemma 5.3's rehashing bound
internally; see module docstring for scope and deviations).
From any word-bounded state `x` with `frontierReg = base` (no zero-initialized memory required),
`initFresh` produces a single initial distribution `ν₀` (quantified **before** `∀ ops`) such that
every valid oblivious history `ops` of `Dynamic.spec U V n` from `Dictionary.empty U` executes
with expected body time plus expected final potential at most
`cInitPot * n + (ops.map (amortCharge q_min p_max n R)).sum`. -/
theorem seq_expected_amortized {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {x : Data rSubconst} (hx : x.Bounded w)
    (hfr : x.regs (subroutineCode h w).frontierReg = base) :
    let C := safeChargeImpl h hU hV hfit
    ∃ ν₀ : PMF (C.Seed × Data rSubconst),
      ExecCodeDist w (subroutineCode h w).initFresh x (ν₀.map Prod.snd) C.initTime ∧
      (∀ p ∈ ν₀.support,
        p.2.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w ∧
        C.rep p.1 (Dictionary.empty U) p.2 ∧
        C.potential p.1 p.2 ≤ cInitPot * n ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem p.2.mem) ∧
      ∀ ops : List (Dynamic.Op U),
        (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) ops →
        ∃ (ν_f : PMF (C.Seed × Data rSubconst)) (T_ops : ℝ≥0∞),
          C.ExecStepsOfFn (Dictionary.empty U) ops ν₀ ν_f T_ops ∧
          ν_f.map Prod.fst =
            schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ∧
          (∀ p ∈ ν_f.support,
            C.rep p.1 ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1 p.2) ∧
          T_ops + ∑' q, ν_f q * (C.potential q.1 q.2 : ℝ≥0∞) ≤
            ((cInitPot * n : ℕ) : ℝ≥0∞) +
              ((ops.map (amortCharge q_min p_max n R)).sum : ℝ≥0∞) := by
  dsimp only
  obtain ⟨ν₀, hinit, hlaw, hsup⟩ := initFresh_exec_coupled h hU hV hfit hx hfr
  have hsup' : ∀ p ∈ ν₀.support,
      p.2.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w ∧
      Rep h w base p.1 (Dictionary.empty U) p.2 ∧
      potential h w base p.2 ≤ cInitPot * n ∧
      Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem p.2.mem := by
    intro p hp
    obtain ⟨hfr', hr, hpot, hmod⟩ := hsup p hp
    exact ⟨hfr', hr, hpot.trans_eq (initPot_eq n), hmod⟩
  have hinv : InitDistInv h w base ν₀ :=
    ⟨hlaw, fun p hp => by
      obtain ⟨-, hr, hpot, -⟩ := hsup' p hp
      exact ⟨hr, hpot⟩⟩
  refine ⟨ν₀, hinit, hsup', fun ops hvh => ?_⟩
  obtain ⟨ν_f, T_ops, hex, hfst, hrep, hcost⟩ :=
    steps_expected_amortized_of_init h hU hV hfit hinv ops hvh
  exact ⟨ν_f, T_ops, execStepsOfFn_mono hex (fun hm => ExecCodeDistBounded.toExecCodeDist hm),
    hfst, hrep, hcost⟩

/-- **End-to-end `Basis.standard` expected amortized theorem**, lifting `seq_expected_amortized`
along `Basis.Simulates.exactStandard` to `(subroutineCode h w).toStandard` and
`(safeChargeImpl h hU hV hfit).toStandard` with identical constants, space, and `∃ ν₀` before
`∀ ops` (no zero-initialized memory required). -/
theorem seq_expected_amortized_standard {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {x : Data rSubconst} (hx : x.Bounded w)
    (hfr : x.regs (subroutineCode h w).toStandard.frontierReg = base) :
    let C := (safeChargeImpl h hU hV hfit).toStandard
    ∃ ν₀ : PMF (C.Seed × Data rSubconst),
      ExecCodeDist w (subroutineCode h w).toStandard.initFresh x (ν₀.map Prod.snd) C.initTime ∧
      (∀ p ∈ ν₀.support,
        p.2.regs (subroutineCode h w).toStandard.frontierReg = base + fullSpaceWords h w ∧
        C.rep p.1 (Dictionary.empty U) p.2 ∧
        C.potential p.1 p.2 ≤ cInitPot * n ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem p.2.mem) ∧
      ∀ ops : List (Dynamic.Op U),
        (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) ops →
        ∃ (ν_f : PMF (C.Seed × Data rSubconst)) (T_ops : ℝ≥0∞),
          C.ExecStepsOfFn (Dictionary.empty U) ops ν₀ ν_f T_ops ∧
          ν_f.map Prod.fst =
            schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ∧
          (∀ p ∈ ν_f.support,
            C.rep p.1 ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1 p.2) ∧
          T_ops + ∑' q, ν_f q * (C.potential q.1 q.2 : ℝ≥0∞) ≤
            ((cInitPot * n : ℕ) : ℝ≥0∞) +
              ((ops.map (amortCharge q_min p_max n R)).sum : ℝ≥0∞) := by
  dsimp only
  obtain ⟨ν₀, hinit, hsup₀, hseq⟩ := seq_expected_amortized h hU hV hfit hx hfr
  refine ⟨ν₀, hinit.mapSimulates .exactStandard, hsup₀, fun ops hvh => ?_⟩
  obtain ⟨ν_f, T_ops, hex, hfst, hrep, hcost⟩ := hseq ops hvh
  exact ⟨ν_f, T_ops,
    execStepsOfFn_mono hex (fun hm => ExecCodeDist.mapSimulates .exactStandard hm),
    hfst, hrep, hcost⟩

/-- Deterministic worst-case `Basis.standard` query execution of `(subroutineCode h w).toStandard`
inside `[0, base + fullSpaceWords h w)` in at most `cQuery * (maxLevelStepCost q_min p_max + 1)`
steps (zero `.rand` steps executed, zero initial-potential overhead), preserving `Rep` and
`potential` and modifying only `(Block.mk base (fullSpaceWords h w)).footprint`. -/
theorem query_worstCase_standard {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {scheme : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {u : Fin U} {x : Data rSubconst}
    (hrep : Rep h w base scheme s x) (harg : argMatch (.query u) x.regs) :
    ∃ z : Data rSubconst,
      ExecBounded w (base + fullSpaceWords h w) (subroutineCode h w).toStandard.code x z
        (cQuery * (maxLevelStepCost q_min p_max + 1)) ∧
      decode (.query u) z.regs = some (s u) ∧
      Rep h w base scheme s z ∧
      potential h w base z = potential h w base x ∧
      Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem z.mem := by
  obtain ⟨z, hex, hdec, hrep', hpot, -, hmod⟩ :=
    query_worstCase_steps h hU hV hfit hrep harg
  rw [← subroutineCode_code h w] at hex
  exact ⟨z, hex.mapSimulates .exactStandard, hdec, hrep', hpot, hmod⟩

/-- None of `initFresh`, `initClear`, or `code` of `(subroutineCode h w).toStandard` executes a
word-width-reading ALU instruction (`Op.ReadsWidth`). Note that `allocSpan` still embeds
`fullSpaceWords h w`, `initSetup` writes the `101` `(h, w)`-dependent header/configuration words
and calls the `h`-indexed `Classical.choose`-selected emitter from `Init.exists_initTree_core`, and
`opCode` loads stored `w` and `fullSpaceWords h w` from memory (see module docstring item 9). -/
theorem not_readsWidth_subroutineCode_standard
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    ¬(subroutineCode h w).toStandard.initFresh.ReadsWidth ∧
    ¬(subroutineCode h w).toStandard.initClear.ReadsWidth ∧
    ¬(subroutineCode h w).toStandard.code.ReadsWidth := by
  obtain ⟨hfr, hcl, hcd⟩ := not_readsWidth_subroutineCode h w
  exact ⟨mt (Code.readsWidth_of_mapSimulates .exactStandard
      (c := (subroutineCode h w).initFresh)) hfr,
    mt (Code.readsWidth_of_mapSimulates .exactStandard
      (c := (subroutineCode h w).initClear)) hcl,
    mt (Code.readsWidth_of_mapSimulates .exactStandard
      (c := (subroutineCode h w).code)) hcd⟩

/-! ## Section 3: Flat `ObliviousSequenceImpl` Certificates -/

private theorem obliviousImpl_bounded {w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {ν : PMF (LatentState (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
      (Data rSubconst))}
    (hinv : InitDistInv h w base (ν.map fun t => (t.latent, t.data))) :
    ∀ t ∈ ν.support, t.data.Bounded w := fun t ht =>
  (hinv.support (t.latent, t.data)
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)).1.bounded

private theorem obliviousImpl_setup_exec {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) {x₁ : Data rSubconst}
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (subroutineCode h w).baseReg = base)
    (hfr : x₁.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w) :
    let Seed := Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
    ∃ ν₀ : PMF (LatentState Seed (Data rSubconst)),
      ExecCodeDist w (subroutineCode h w).initSetup x₁ (ν₀.map LatentState.data)
        (setupTimeBound q_min p_max n : ℝ≥0∞) ∧
      InitDistInv h w base (ν₀.map fun t => (t.latent, t.data)) ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧
        t.data.regs (subroutineCode h w).frontierReg = base + fullSpaceWords h w ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x₁.mem t.data.mem := by
  intro Seed
  obtain ⟨ν₀, hex, hlaw, hsup⟩ := setup_exec_coupled h hU hV hx₁ hb hfr
  let νL : PMF (LatentState Seed (Data rSubconst)) := ν₀.map fun p => ⟨p.1, p.2⟩
  have hdata : ν₀.map Prod.snd = νL.map LatentState.data := by
    dsimp only [νL]
    rw [PMF.map_comp]
    rfl
  have hback : νL.map (fun t => (t.latent, t.data)) = ν₀ := by
    dsimp only [νL]
    rw [PMF.map_comp]
    exact PMF.map_id ν₀
  refine ⟨νL, hex.toExecCodeDist.congr_dist hdata le_rfl, ?_, fun t ht => ?_⟩
  · rw [hback]
    refine ⟨hlaw, fun p hp => ?_⟩
    obtain ⟨-, hr, hpot, -⟩ := hsup p hp
    exact ⟨hr, hpot.trans_eq (initPot_eq n)⟩
  · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨hfr', hr, -, hmod⟩ := hsup p hp
    exact ⟨hr.bounded, hfr', hmod⟩

private theorem execStepsOfFn_toOblivious {w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hU : Fits w U} {hV : Fits w V} {hfit : Fits w (base + fullSpaceWords h w)}
    {s : (Dynamic.spec U V n).State} {ops : List (Dynamic.spec U V n).Op}
    {ν ν_f : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst)} {T : ℝ≥0∞}
    (hex : ExecStepsOfFnBounded h w base s ops ν ν_f T)
    (hvh : (Dynamic.spec U V n).ValidHistory s ops)
    (hrep : ∀ p ∈ ν.support, Rep h w base p.1 s p.2)
    (pref : List (Sigma (Dynamic.Op.Result (U := U)))) :
    let S := (Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)
    let mkSeq (tr : List (Sigma (Dynamic.Op.Result (U := U))))
        (p : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
          Data rSubconst) :
        SeqOutcome (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
          S.Result (Data rSubconst) :=
      ⟨p.1, p.2, tr⟩
    ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
      (subroutineCode h w) S
      (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
      w base (fullSpaceWords h w) encode decode ops
      (ν.map (mkSeq pref))
      (ν_f.map (mkSeq (pref ++ ((Dynamic.spec U V n).run s ops).2))) T := by
  intro S mkSeq
  let C := safeChargeImpl h hU hV hfit
  induction hex generalizing pref with
  | nil _ _ =>
    rw [StateTransitionSpec.run_nil, List.append_nil]
    exact ExecStepsBy.nil _
  | @cons st o ops' ν' _ μ_step T_step _ hstep _ ih =>
    obtain ⟨hv, hrest⟩ := hvh
    let μ' : SeqOutcome
        (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
        S.Result (Data rSubconst) →
        PMF (StepOutcome
          (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
          (S.Result o) (Data rSubconst)) :=
      fun t => (μ_step (t.latent, t.data)).map fun q => ⟨q.1, q.2, (Dynamic.step st o).2⟩
    let T' : SeqOutcome
        (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
        S.Result (Data rSubconst) → ℝ≥0∞ :=
      fun t => T_step (t.latent, t.data)
    have hrep' : ∀ p' ∈ (ν'.bind μ_step).support,
        Rep h w base p'.1 ((Dynamic.spec U V n).stepFn st o).1 p'.2 := by
      intro p' hp'
      obtain ⟨p, hp, hp'⟩ := (PMF.mem_support_bind_iff ..).mp hp'
      obtain ⟨-, hr', -⟩ := (hstep p hp).2 p' hp'
      exact hr'
    have hbind : (ν'.map (mkSeq pref)).bind (fun t => (μ' t).map (t.appendStep o)) =
        (ν'.bind μ_step).map (mkSeq (pref ++ [⟨o, (Dynamic.step st o).2⟩])) := by
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind ν') (funext fun p => ?_)
      dsimp only [Function.comp_apply, μ', mkSeq]
      rw [PMF.map_comp]
      rfl
    have htr : pref ++ [⟨o, (Dynamic.step st o).2⟩] ++
          ((Dynamic.spec U V n).run ((Dynamic.spec U V n).stepFn st o).1 ops').2 =
        pref ++ ((Dynamic.spec U V n).run st (o :: ops')).2 := by
      rw [List.append_assoc, List.singleton_append, StateTransitionSpec.run_cons]
    have htime : (∑' t, (ν'.map (mkSeq pref)) t * T' t) = ∑' p, ν' p * T_step p :=
      PMF.tsum_map_mul ν' (mkSeq pref) T'
    rw [← htime, ← htr]
    refine ExecStepsBy.cons (μ_step := μ') (T_step := T') (fun t ht => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      obtain ⟨he, hq⟩ := hstep p hp
      have hbd := (hrep p hp).bounded
      have harg := C.arguments_fit o hv
      have hdata : (μ' (mkSeq pref p)).map StepOutcome.data = (μ_step p).map Prod.snd := by
        dsimp only [μ', mkSeq]
        rw [PMF.map_comp]
        rfl
      refine ⟨hbd, harg, C.prepare_bounded hbd harg,
        ExecCodeDistBounded.congr_dist he hdata.symm le_rfl, fun q hqm => ?_⟩
      obtain ⟨p', hp', rfl⟩ := (PMF.mem_support_map_iff ..).mp hqm
      obtain ⟨hdec, hr', hmod⟩ := hq p' hp'
      exact ⟨hr'.bounded, hdec, hmod⟩
    · rw [hbind]
      exact ih hrest hrep' (pref ++ [⟨o, (Dynamic.step st o).2⟩])

private theorem obliviousImpl_steps_exec {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    (ops : List (Dynamic.Op U))
    (ν₀ : PMF (LatentState (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
      (Data rSubconst)))
    (hv : ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)).ValidOpSeq ops)
    (hinv : InitDistInv h w base (ν₀.map fun t => (t.latent, t.data))) :
    let Seed := Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
    let S := (Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)
    ∃ (ν_final : PMF (SeqOutcome Seed S.Result (Data rSubconst))) (T_ops : ℝ≥0∞),
      ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
        (subroutineCode h w) S Seed w base (fullSpaceWords h w) encode decode ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) +
        ((ops.map (amortCharge q_min p_max n R)).sum : ℝ≥0∞) := by
  intro Seed S
  have hvh := ((Dynamic.spec U V n).validOpSeq_iff_validHistory (Dictionary.empty U) ops).mp hv
  obtain ⟨ν_f, T_ops, hex, -, -, hcost⟩ :=
    steps_expected_amortized_of_init h hU hV hfit hinv ops hvh
  let νf : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst) := ν_f
  have hobl := execStepsOfFn_toOblivious (hU := hU) (hV := hV) (hfit := hfit) (ν_f := νf)
    hex hvh (fun p hp => (hinv.support p hp).1) []
  dsimp only at hobl
  have hstart : (ν₀.map fun t => (t.latent, t.data)).map
        (fun p : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
            Data rSubconst =>
          (⟨p.1, p.2, []⟩ : SeqOutcome
            (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
            ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)).Result
            (Data rSubconst))) =
      ν₀.map SeqOutcome.ofLatentState := by
    rw [PMF.map_comp]
    rfl
  rw [hstart, List.nil_append] at hobl
  refine ⟨_, T_ops, hobl, ?_, le_self_add.trans hcost⟩
  refine ((Dynamic.spec U V n).toObliviousSequenceSpec_contract_iff_of_hasStepFn
    (Dictionary.empty U) hvh _).mpr fun out hout => ?_
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hout
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  rfl

/-- `noncomputable` flat `Basis.exact` `Randomized.ObliviousSequenceImpl` certificate for the
Section 5 large-`R` dynamic dictionary (`O(R) + O(w)` redundancy), `space = fullSpaceWords h w`,
`spanTime = 3`, `setupTime = setupTimeBound q_min p_max n`, `initPotential = cInitPot * n`, and
the amortized per-operation charge `amortCharge q_min p_max n R`. -/
@[expose] noncomputable def obliviousImpl {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    ObliviousSequenceImpl.{0, 0, 0} (subroutineCode h w)
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)) w base Fin.elim0 :=
  let C := safeChargeImpl h hU hV hfit
  { Latent := Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
    space := fullSpaceWords h w
    spanTime := 3
    setupTime := (setupTimeBound q_min p_max n : ℝ≥0∞)
    initPotential := cInitPot * n
    charge := amortCharge q_min p_max n R
    initInv := fun ν => InitDistInv h w base (ν.map fun t => (t.latent, t.data))
    encode := encode
    decode := decode
    bounded := by exact fun hinv => obliviousImpl_bounded hinv
    clear_nodup := C.clear_nodup
    params_not_clear := C.params_not_clear
    incCur_eval := C.incCur_eval
    span_exec := C.span_exec
    setup_exec := by exact fun hx₁ hb hfr _ _ => obliviousImpl_setup_exec h hU hV hx₁ hb hfr
    steps_exec := by
      refine fun ops ν₀ hv hinv => ?_
      obtain ⟨ν_f, T_ops, hex, hc, hcost⟩ := obliviousImpl_steps_exec h hU hV hfit ops ν₀ hv hinv
      exact ⟨ν_f, T_ops, hex.mono_step (fun hm => ExecCodeDistBounded.toExecCodeDist hm),
        hc, hcost⟩ }

/-- `noncomputable` flat `Basis.standard` `Randomized.ObliviousSequenceImpl` certificate on
`(subroutineCode h w).toStandard`, transported from `obliviousImpl` via
`ObliviousSequenceImpl.toStandard` (whose underlying `ObliviousSequenceImpl.mapSimulates` is
`@[expose]`), so `space`, `spanTime`, `setupTime`, `initPotential`, `charge`, `initTime`, and
`initClearTime` remain definitionally equal to those of `obliviousImpl`. -/
@[expose] noncomputable def obliviousImplStandard {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    ObliviousSequenceImpl.{0, 0, 0} (subroutineCode h w).toStandard
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)) w base Fin.elim0 :=
  (obliviousImpl h hU hV hfit).toStandard

/-- Access-bounded `Basis.exact` operation-sequence companion to `obliviousImpl`: every valid
oblivious sequence keeps all intermediate loads and stores strictly below
`base + fullSpaceWords h w` (exact `[0, fullSpaceWords h w)` at `base = 0`; no `≥ base` lower bound
when `base > 0`) under the same `initPotential` and `amortCharge`. -/
theorem obliviousImpl_hasStepsBy_bounded {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    let C := obliviousImpl h hU hV hfit
    C.HasStepsBy (ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
      (subroutineCode h w)
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U))
      C.Latent w base C.space C.encode C.decode) :=
  obliviousImpl_steps_exec h hU hV hfit

/-- Access-bounded `Basis.standard` operation-sequence companion to `obliviousImplStandard`: every
valid oblivious sequence keeps all intermediate loads and stores strictly below
`base + fullSpaceWords h w` (exact `[0, fullSpaceWords h w)` at `base = 0`; no `≥ base` lower bound
when `base > 0`) under the same `initPotential` and `amortCharge`. -/
theorem obliviousImplStandard_hasStepsBy_bounded {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    let C := obliviousImplStandard h hU hV hfit
    C.HasStepsBy (ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
      (subroutineCode h w).toStandard
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U))
      C.Latent w base C.space C.encode C.decode) := by
  dsimp only [ObliviousSequenceImpl.HasStepsBy]
  intro ops ν₀ hv hinv
  obtain ⟨ν_f, T_ops, hex, hc, hcost⟩ := obliviousImpl_steps_exec h hU hV hfit ops ν₀ hv hinv
  refine ⟨ν_f, T_ops, ?_, hc, hcost⟩
  let S := (Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)
  let Seed := Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
  have hlift : ∀ {os : List S.Op}
      {ν₁ ν₂ : PMF (SeqOutcome Seed S.Result (Data rSubconst))} {T : ℝ≥0∞},
      ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
        (subroutineCode h w) S Seed w base (fullSpaceWords h w) encode decode os ν₁ ν₂ T →
      ExecStepsBy (ExecCodeDistBounded w (base + fullSpaceWords h w))
        (subroutineCode h w).toStandard S Seed w base (fullSpaceWords h w)
        encode decode os ν₁ ν₂ T := by
    intro _ _ _ _ hst
    induction hst with
    | nil ν' => exact .nil ν'
    | cons hstep _ ih =>
      refine .cons (fun t ht => ?_) ih
      obtain ⟨hbdd, harg, hprep, he, hq⟩ := hstep t ht
      exact ⟨hbdd, harg, hprep, ExecCodeDistBounded.mapSimulates .exactStandard he, hq⟩
  exact hlift hex

/-- Expected dirty-memory clearing initialization time of `obliviousImpl` (including the
`4 * fullSpaceWords h w + 6 ≤ 12 * n + 538 ≤ 550 * n` zero-fill pass) is at most
`(cInit + 550) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n`. Because
`obliviousImplStandard.initClearTime` is definitionally equal to `obliviousImpl.initClearTime`,
this bound also applies directly to `obliviousImplStandard`. -/
theorem initClearTime_le {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w)) :
    (obliviousImpl h hU hV hfit).initClearTime ≤
      (((cInit + 550) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞) := by
  dsimp only [ObliviousSequenceImpl.initClearTime, obliviousImpl]
  rw [← Nat.cast_add, ← Nat.cast_add]
  refine Nat.cast_le.mpr ?_
  let Mq := maxLevelStepCost q_min p_max + 1
  have hfsw := fullSpaceWords_le_three_mul h hU.le hV.le
  have hn2 := h.two_le_n
  have hls := h.three_le_logStar
  have hclr : 4 * fullSpaceWords h w + 6 ≤ 550 * n := by omega
  have hn_le : n ≤ Mq * n * Nat.logStar n :=
    (Nat.le_mul_of_pos_left n (Nat.succ_pos (maxLevelStepCost q_min p_max))).trans
      (Nat.le_mul_of_pos_right (Mq * n) (by omega : 0 < Nat.logStar n))
  have hclr' : 4 * fullSpaceWords h w + 6 ≤ 550 * (Mq * n * Nat.logStar n) :=
    hclr.trans (Nat.mul_le_mul_left 550 hn_le)
  have hinit := initTime_nat_le h
  calc
    3 + (4 * fullSpaceWords h w + 6) + setupTimeBound q_min p_max n
        = (3 + setupTimeBound q_min p_max n) + (4 * fullSpaceWords h w + 6) := by ring
    _ ≤ cInit * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n +
          550 * (Mq * n * Nat.logStar n) := Nat.add_le_add hinit hclr'
    _ = (cInit + 550) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n := by
          dsimp only [Mq]
          ring

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
