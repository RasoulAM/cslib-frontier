/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: delta-sigma modulators)

public import CslibFrontier.Languages.Electrical.DeltaSigmaSpur
import CslibFrontier.Languages.Electrical.ChaoticDeltaSigma
import CslibFrontier.Languages.Electrical.IncrementalDeltaSigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Delta-sigma modulators: Banerjee's sequences, periods, ranges and divider rows

Kernel-checked clients of `CslibFrontier.Languages.Electrical.DeltaSigma`.

* **Sequences** (D. Banerjee, *PLL Performance, Simulation, and Design*, 5th ed., TI SNAA106C,
  May 2017): the first-order modulator for `N = 900.2` (Table 10.3, p. 75), the four sequences
  for the fraction `1/10` (Table 10.4, p. 76), the third-order sequence for `3/10` (p. 170), and
  the fourth-order example for `3/10` (Appendix B, p. 182), with its accumulator residues (the
  negated `Q` columns) as well as its output. The accumulators count up from zero, as in the
  book (p. 171).
* **Periods**: the state periods `10, 20, 20, 40` for `1/10` and `20` for `3/10` at third order
  (pp. 76 and 170), from `MASH.minimalPeriod_reset`; the outputs have no smaller period. Orders
  5, 6 and 8, where the general theorem goes beyond Banerjee's table. For Hosseini and Kennedy's
  Fig. 3 (p. 2629), the state period from zero seeds and the accumulator return period from an
  odd first seed, which equal its output sequence lengths, and for the latter the output
  period itself (`MASH.runOutput_add_eq_iff_of_odd_seed`), and a seed that lengthens the
  period of a zero numerator (Banerjee, p. 171).
* **Odd seeds** at orders 2, 4 and 5, accumulator return periods against the rows of Hosseini
  and Kennedy's Table I (p. 2629), at order 1, which is not a row of the table, and at order 8,
  beyond it, where the parity of the input splits the period again.
* **Ranges**: the bound `[1 − 2^k, 2^k]` of `MASH.output_mem_Icc` is attained at orders 2 to 4
  from seeded states (`M = 10`); from the reset state with `M = 10` the outputs of orders 3 and 4
  stay in `[−2, 3]` and `[−5, 5]` for every numerator.
* **Divider rows** for the MAX2871 (datasheet 19-7106 Rev 4, pp. 14–15: "In frac-N mode, the
  minimum N value is 19 and maximum N value is 4091"): with a declared MASH of order at most 4,
  every programmed `N ∈ [26, 4083]` keeps the instantaneous ratio in `[19, 4091]`; a programmed
  `N = 19` with a third-order MASH reaches `16` (witness `F / M = 1/12`, cycle `18`). The
  datasheet does not say whether its limits apply to the programmed or the instantaneous ratio,
  nor which modulator the part uses; both rows take the instantaneous reading and a declared
  modulator.
* **The MAX2871 with a declared MASH 1-1-1** (#10441 milestone 4; zero seed, `SDN = 00`): the
  exact divider range `N ∈ [22, 4087]`, and the state periods and spur-offset grids for a
  declared sample of moduli at the top of the datasheet's range, one per row of Banerjee's
  Table 21.2.
* **Incremental converters** (`CslibFrontier.Languages.Electrical.IncrementalDeltaSigma`): runs
  that satisfy the hypotheses of the accuracy bounds. The ideal first-order modulator, for every
  constant input within the reference, and a second-order modulator with input zero.
* **A second-order converter that does not overload**: for one modulator with disturbances, an
  uncertain comparator and an imperfect reset, `InvariantPolyhedronCert` proves the bound on the
  last integrator that the accuracy theorem assumes, for every input within 70 % of the reference.
-/

public section

namespace CslibFrontierTests.DeltaSigma

open Cslib.Electrical.DeltaSigma ZMod

/-- The outputs of cycles `0, …, n − 1` of the MASH modulator of order `k` from reset, with
constant input `F` and modulus `M`. -/
def mashOut (M F k n : ℕ) : List ℤ :=
  (List.range n).map (runOutput (MASH.step M) (fun _ => F) (MASH.reset k))

/-- The accumulator residues after cycles `0, …, n − 1`. -/
def mashAcc (M F k n : ℕ) : List (List ℕ) :=
  (List.range n).map fun m =>
    (runState (MASH.step M) (fun _ => F) (MASH.reset k) (m + 1)).map MASH.Stage.acc

theorem getD_mashOut {M F k n i : ℕ} (hi : i < n) :
    (mashOut M F k n).getD i 0 = runOutput (MASH.step M) (fun _ => F) (MASH.reset k) i := by
  simp [mashOut, List.getD_eq_getElem?_getD, hi]

/-! ### Banerjee's sequences -/

/-- Table 10.3 (p. 75): `N = 900.2`, first order. The residues are `−10 e[n]`. -/
example : mashOut 10 2 1 10 = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1] ∧
    mashAcc 10 2 1 10 = [[2], [4], [6], [8], [0], [2], [4], [6], [8], [0]] := by
  decide +kernel

/-- Table 10.4 (p. 76), fraction `1/10`, orders 1 to 4. -/
example : mashOut 10 1 1 10 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    mashOut 10 1 2 20 = [0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0] ∧
    mashOut 10 1 3 20 = [0, 0, 1, -1, 0, 1, 0, 0, -1, 2, -2, 2, -1, 1, -1, 0, 1, 1, -2, 1] ∧
    mashOut 10 1 4 40 = [0, 0, 1, -1, 1, -2, 4, -4, 2, 1, -1, -1, 3, -3, 2, -1, 2, -2, 1, 0,
      0, 1, -2, 2, -1, 2, -3, 3, -1, -1, 1, 2, -4, 4, -2, 1, -1, 1, 0, 0] := by
  decide +kernel

/-- p. 170: fraction `3/10`, third order. -/
example : mashOut 10 3 3 20 =
    [0, 1, 0, 0, 0, 1, 1, -1, 0, 2, -2, 3, -2, 2, -1, 0, 2, 0, -1, 1] := by
  decide +kernel

/-- Appendix B (p. 182): fraction `3/10`, fourth order, the output (`SEQUENCE` column) and the
residues of the four accumulators (the negated `Q1`–`Q4` columns), for the 24 printed rows. -/
example : mashOut 10 3 4 24 =
      [0, 1, 0, 0, 1, -2, 5, -5, 3, 1, -1, 0, 2, -2, 2, -1, 3, -3, 2, 0, 0, 2, -3, 3] ∧
    mashAcc 10 3 4 24 =
      [[3, 3, 3, 3], [6, 9, 2, 5], [9, 8, 0, 5], [2, 0, 0, 5], [5, 5, 5, 0], [8, 3, 8, 8],
        [1, 4, 2, 0], [4, 8, 0, 0], [7, 5, 5, 5], [0, 5, 0, 5], [3, 8, 8, 3], [6, 4, 2, 5],
        [9, 3, 5, 0], [2, 5, 0, 0], [5, 0, 0, 0], [8, 8, 8, 8], [1, 9, 7, 5], [4, 3, 0, 5],
        [7, 0, 0, 5], [0, 0, 0, 5], [3, 3, 3, 8], [6, 9, 2, 0], [9, 8, 0, 0], [2, 0, 0, 0]] := by
  decide +kernel

/-! ### Periods -/

/-- The state periods of p. 76 for `1/10` ("every 10 times for the first order modulator, every
20 times for the second and third order modulators, and every 40 times for the fourth order"),
and of p. 170 for `3/10` at third order (a repeat length of 20). -/
example : (List.range' 1 4).map
      (fun k => Function.minimalPeriod (fun s => (MASH.step 10 1 s).2) (MASH.reset k)) =
      [10, 20, 20, 40] ∧
    Function.minimalPeriod (fun s => (MASH.step 10 3 s).2) (MASH.reset 3) = 20 := by
  simp only [List.range', List.map_cons, List.map_nil]
  rw [MASH.minimalPeriod_reset (by norm_num) 1 (by norm_num),
    MASH.minimalPeriod_reset (by norm_num) 1 (by norm_num),
    MASH.minimalPeriod_reset (by norm_num) 1 (by norm_num),
    MASH.minimalPeriod_reset (by norm_num) 1 (by norm_num),
    MASH.minimalPeriod_reset (by norm_num) 3 (by norm_num)]
  decide +kernel

/-- The periods of #10441's untrusted simulation for `M = 12`, now from the theorem. -/
example : (List.range' 1 4).map (fun k => MASH.period k 12) = [12, 24, 72, 144] := by
  decide +kernel

/-- Beyond Banerjee's four orders: for `1/10` the theorem gives the state periods `200` at orders
5 and 6 and `400` at order 8 (`lcm(1, …, 8) = 840`, and `gcd(840, 10^8) = 40`), and a direct
run of the order-5 machine is back at the reset state after 200 cycles. -/
example : (List.range' 5 4).map (fun k => MASH.period k 10) = [200, 200, 200, 400] ∧
    (runState (MASH.step 10) (fun _ => 1) (MASH.reset 5) 200).map MASH.Stage.acc =
      [0, 0, 0, 0, 0] ∧
    (runState (MASH.step 10) (fun _ => 1) (MASH.reset 5) 200).map MASH.Stage.reg =
      [0, 0, 0, 0, 0] := by
  decide +kernel

/-- Hosseini and Kennedy, Fig. 3 (p. 2629): a 14-bit MASH 1-1-1 (`M = 2^14`) with input `8` has
output sequence length 4096 from zero seeds and 32768 with the first seed at `1`. Here the
minimal period of the state from zero seeds is 4096 (`MASH.minimalPeriod_reset`), and with the
first seed at `1` the accumulators return exactly at the multiples of `2^15 = 32768`
(`MASH.map_acc_runState_eq_iff_of_odd`), and the output is periodic with the same minimal period
from cycle 3 on: its sequence length is 32768 (`MASH.runOutput_add_eq_iff_of_odd_seed`). -/
example : Function.minimalPeriod (fun s => (MASH.step (2 ^ 14) 8 s).2) (MASH.reset 3) = 4096 ∧
    (∀ t, (runState (MASH.step (2 ^ 14)) (fun _ => 8) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] t).map
        MASH.Stage.acc = [1, 0, 0] ↔ 2 ^ 15 ∣ t) ∧
    ∀ t, (∀ m, 3 ≤ m → runOutput (MASH.step (2 ^ 14)) (fun _ => 8) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
        (m + t) = runOutput (MASH.step (2 ^ 14)) (fun _ => 8) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] m) ↔
      2 ^ 15 ∣ t := by
  refine ⟨?_, fun t => MASH.map_acc_runState_eq_iff_of_odd 8 (by norm_num) (by norm_num)
    (by norm_num) (by decide) t, fun t => ?_⟩
  · rw [MASH.minimalPeriod_reset (by norm_num) 8 (by norm_num)]
    decide +kernel
  have h := MASH.runOutput_add_eq_iff_of_odd_seed (n := 14) (F := 8) (u := ⟨1, 0⟩)
    (ss := [⟨0, 0⟩, ⟨0, 0⟩]) (by simp) (by norm_num) (by decide) t
  rw [show 14 + Nat.log 2 (if Odd 8 then [(⟨0, 0⟩ : MASH.Stage), ⟨0, 0⟩].length + 1
    else [(⟨0, 0⟩ : MASH.Stage), ⟨0, 0⟩].length) = 15 by decide +kernel] at h
  exact h

/-- A seed can lengthen the period beyond that of the reset state: with numerator `0` the reset
state is fixed, but the seed `1` in the first stage of a third-order MASH with `M = 10` gives
accumulators that first return after 20 cycles, the bound `MASH.period 3 10` (Banerjee, p. 171:
"A fraction with numerator zero can have fractional spurs if the seed is non-zero"). -/
example : Function.minimalPeriod (fun s => (MASH.step 10 0 s).2) (MASH.reset 3) = 1 ∧
    (runState (MASH.step 10) (fun _ => 0) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] 20).map MASH.Stage.acc =
      [1, 0, 0] ∧
    ∀ t < 20, 0 < t →
      (runState (MASH.step 10) (fun _ => 0) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] t).map MASH.Stage.acc ≠
        [1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [MASH.minimalPeriod_reset (by norm_num) 0 (by norm_num)]
    decide +kernel
  · have h := MASH.map_acc_runState_period (M := 10) (by norm_num) 0
      (s := [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]) (by decide) 1
    rwa [one_mul, show MASH.period [⟨1, 0⟩, ⟨0, 0⟩, (⟨0, 0⟩ : MASH.Stage)].length 10 = 20 by
      decide +kernel] at h
  · decide +kernel

/-- For the fourth-order `1/10` sequence of Table 10.4 the output, not only the state, has
minimal period 40. -/
example : Function.Periodic (runOutput (MASH.step 10) (fun _ => 1) (MASH.reset 4)) 40 ∧
    ∀ q, 0 < q → q < 40 →
      ¬ Function.Periodic (runOutput (MASH.step 10) (fun _ => 1) (MASH.reset 4)) q := by
  refine ⟨?_, fun q hq hq' hper => ?_⟩
  · have := MASH.output_add_period (M := 10) (by norm_num) 1 (k := 4) (by norm_num)
    rwa [show MASH.period 4 (10 / Nat.gcd 1 10) = 40 by decide +kernel] at this
  · have h : ∀ q < 40, 0 < q → ∃ n < 40,
        (mashOut 10 1 4 80).getD (n + q) 0 ≠ (mashOut 10 1 4 80).getD n 0 := by
      decide +kernel
    obtain ⟨n, hn, hne⟩ := h q hq' hq
    rw [getD_mashOut (by omega), getD_mashOut (by omega)] at hne
    exact hne (hper n)

/-! ### The quantization error -/

/-- `MASH.lastAcc` unfolds in a client module: it is the residue of the last stage. -/
example : MASH.lastAcc [⟨1, 0⟩, ⟨3, 0⟩] = 3 := rfl

/-- The bound that a client of `MASH.noise_transfer` needs: for `0 < M`, the quantization error
`−e n / M` of the reset run lies in `(−1, 0]`. -/
example {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) (k n : ℕ) :
    -1 < -(MASH.lastAcc (runState (MASH.step M) x (MASH.reset (k + 1)) (n + 1)) : ℚ) / M ∧
      -(MASH.lastAcc (runState (MASH.step M) x (MASH.reset (k + 1)) (n + 1)) : ℚ) / M ≤ 0 := by
  have h := MASH.lastAcc_runState_reset_lt hM x (k + 1) (n + 1)
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have h' : (MASH.lastAcc (runState (MASH.step M) x (MASH.reset (k + 1)) (n + 1)) : ℚ) < M := by
    exact_mod_cast h
  constructor
  · rw [lt_div_iff₀ hM']; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by simp) hM'.le

/-! ### Ranges -/

/-- The bound of `MASH.output_mem_Icc` is attained at orders 2, 3 and 4 (`M = 10`, seeded
accumulators, cleared registers); the entries are `(F, seeds, cycle, output)`. -/
example : runOutput (MASH.step 10) (fun _ => 0) [⟨1, 0⟩, ⟨0, 0⟩] 10 = -1 ∧
    runOutput (MASH.step 10) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] 9 = 2 ∧
    runOutput (MASH.step 10) (fun _ => 0) [⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩] 10 = -3 ∧
    runOutput (MASH.step 10) (fun _ => 4) [⟨0, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩] 7 = 4 ∧
    runOutput (MASH.step 10) (fun _ => 0) [⟨4, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩] 8 = -7 ∧
    runOutput (MASH.step 10) (fun _ => 8) [⟨0, 0⟩, ⟨4, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩] 7 = 8 := by
  decide +kernel

/-- From the reset state with `M = 10`, the outputs of orders 3 and 4 stay in `[−2, 3]` and
`[−5, 5]` for every numerator `F < 10` and every cycle: narrower than the bounds `[−3, 4]` and
`[−7, 8]` over all seeds. -/
example (F : ℕ) (hF : F < 10) (n : ℕ) :
    runOutput (MASH.step 10) (fun _ => F) (MASH.reset 3) n ∈ Set.Icc (-2 : ℤ) 3 ∧
      runOutput (MASH.step 10) (fun _ => F) (MASH.reset 4) n ∈ Set.Icc (-5 : ℤ) 5 := by
  have hP : ∀ k ∈ [3, 4], ∀ F < 10, MASH.period k (10 / Nat.gcd F 10) ≤ 40 := by
    decide +kernel
  have h : ∀ F < 10, ∀ m < 40,
      runOutput (MASH.step 10) (fun _ => F) (MASH.reset 3) m ∈ Set.Icc (-2 : ℤ) 3 ∧
        runOutput (MASH.step 10) (fun _ => F) (MASH.reset 4) m ∈ Set.Icc (-5 : ℤ) 5 := by
    decide +kernel
  rw [← (MASH.output_add_period (M := 10) (by norm_num) F (k := 3) (by norm_num)).map_mod_nat n,
    ← (MASH.output_add_period (M := 10) (by norm_num) F (k := 4) (by norm_num)).map_mod_nat n]
  have hpos : ∀ k, 0 < MASH.period k (10 / Nat.gcd F 10) := by
    intro k
    exact Nat.mul_pos (Nat.div_pos (Nat.gcd_le_right _ (by norm_num))
      (Nat.gcd_pos_of_pos_right _ (by norm_num)))
      (Nat.gcd_pos_of_pos_right _ (pow_pos (Nat.div_pos (Nat.gcd_le_right _ (by norm_num))
        (Nat.gcd_pos_of_pos_right _ (by norm_num))) _))
  exact ⟨(h F hF _ (lt_of_lt_of_le (Nat.mod_lt _ (hpos 3)) (hP 3 (by simp) F hF))).1,
    (h F hF _ (lt_of_lt_of_le (Nat.mod_lt _ (hpos 4)) (hP 4 (by simp) F hF))).2⟩

/-! ### Divider rows (MAX2871, frac-N limits `19 ≤ N ≤ 4091`, pp. 14–15) -/

/-- With a declared MASH 1-1-…-1 of order at most 4, any modulus `M ≤ 4095` (p. 14), inputs
`x n ≤ M` (a fraction `F < M`, p. 14, possibly dithered by one), seeds below `M` and cleared
registers, every programmed `N ∈ [26, 4083]` keeps the instantaneous divide ratio `N + y n`
within the frac-N limits `[19, 4091]`. -/
example {M k : ℕ} (hk : k ≤ 3) {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {s : List MASH.Stage}
    (hs : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) (hreg : ∀ t ∈ s, t.reg = 0)
    {N : ℤ} (hN : 26 ≤ N ∧ N ≤ 4083) (n : ℕ) :
    N + runOutput (MASH.step M) x s n ∈ Set.Icc (19 : ℤ) 4091 := by
  have h := MASH.output_mem_Icc hx hs hacc hreg n
  have h8 : (2 : ℤ) ^ k ≤ 8 := by interval_cases k <;> norm_num
  simp only [Set.mem_Icc] at h ⊢
  constructor <;> linarith [h.1, h.2, hN.1, hN.2]

/-- The negative row: a programmed `N = 19` with a third-order MASH from reset and the fraction
`1/12` reaches the ratio `16` in cycle 18, below the frac-N minimum of 19 under the
instantaneous reading. -/
example : 19 + runOutput (MASH.step 12) (fun _ => 1) (MASH.reset 3) 18 = 16 := by
  decide +kernel

/-! ### MAX2871 with a declared modulator (#10441 milestone 4)

The MAX2871 datasheet (19-7106 Rev 4) describes its sigma-delta modulator only through its noise
modes: "three modes for the sigma-delta modulator", low-noise (`SDN = 00`) and two low-spur modes
"for different modes of dithering" (`SDN = 10`, `11`) (p. 17; Register 2, bits 30:29, p. 20). It
gives neither the order nor the architecture. **Declaration:** the rows below assume a MASH 1-1-1
(three stages of `MASH.step M`), started from the reset state (zero seed), with a constant input
`F` (no dithering, `SDN = 00`). The datasheet limits used are `M` from 2 to 4095 and `F` from 0 to
`M − 1` (p. 14), and `19 ≤ N ≤ 4091` in frac-N mode (pp. 14–15). The fractions are a declared
sample, not the output of any product's firmware.

* **Divider row.** Every programmed `N ∈ [22, 4087]` keeps the instantaneous ratio in
  `[19, 4091]`, and the range is exact for the declared modulator: `N = 21` with `1/12` and
  `N = 4088` with `11/12` leave it. For any MASH of order 1 to 4 (no declaration), the row above
  (`N ∈ [26, 4083]`) holds.
* **Periods and offsets** for the declared sample `M ∈ {4092, 4093, 4094, 4095}`, the four rows of
  Banerjee's Table 21.2 at the top of the datasheet's range: `4093` is prime (no sub-fractional
  spurs), `4094 = 2 · 23 · 89` (½), `4095 = 3² · 5 · 7 · 13` (1/3), `4092 = 2² · 3 · 11 · 31` (1/6).
  For every numerator prime to `M`, the state period is `MASH.period 3 M`, that is `4093`,
  `8188`, `12285` and `24552`; for every numerator, the lines of the output lie on the multiples
  of `f_PFD / MASH.period 3 M`.
-/

/-- The divider row under the declaration: a MASH 1-1-1 from reset, for every modulus and every
`F ≤ M`, keeps `N + y n` in the frac-N limits `[19, 4091]` for every programmed `N ∈ [22, 4087]`
(its output range is `[−3, 4]`, `MASH.output_mem_Icc`). -/
example {M F : ℕ} (hM : 0 < M) (hF : F ≤ M) {N : ℤ} (hN : 22 ≤ N ∧ N ≤ 4087) (n : ℕ) :
    N + runOutput (MASH.step M) (fun _ => F) (MASH.reset 3) n ∈ Set.Icc (19 : ℤ) 4091 := by
  have h := MASH.output_mem_Icc (k := 2) (s := MASH.reset 3) (fun _ => hF) rfl
    (by simp [MASH.reset, hM]) (by simp [MASH.reset]) n
  simp only [Set.mem_Icc] at h ⊢
  norm_num at h
  constructor <;> linarith [h.1, h.2, hN.1, hN.2]

/-- The divider row is exact: with `N = 21` and `1/12` the ratio reaches `18` (cycle 18), and with
`N = 4088` and `11/12` it reaches `4092` (cycle 53), both outside `[19, 4091]`. -/
example : 21 + runOutput (MASH.step 12) (fun _ => 1) (MASH.reset 3) 18 = 18 ∧
    4088 + runOutput (MASH.step 12) (fun _ => 11) (MASH.reset 3) 53 = 4092 := by
  decide +kernel

/-- The state periods of the declared sample, for every numerator prime to the modulus
(`MASH.minimalPeriod_reset`). -/
example : ∀ M ∈ [4092, 4093, 4094, 4095], ∀ F, Nat.Coprime F M →
      Function.minimalPeriod (fun s => (MASH.step M F s).2) (MASH.reset 3) = MASH.period 3 M ∧
    [4092, 4093, 4094, 4095].map (MASH.period 3) = [24552, 4093, 8188, 12285] := by
  intro M hM F hF
  refine ⟨?_, by decide +kernel⟩
  have hM0 : 0 < M := (by decide : ∀ M ∈ [4092, 4093, 4094, 4095], 0 < M) M hM
  rw [MASH.minimalPeriod_reset hM0 F (by norm_num), hF.gcd_eq_one, Nat.div_one]

/-- Offsets for `M = 4093` (prime): for every numerator, a window of `L` periods of `4093` outputs
has its lines on the multiples of `L`, the primary fractional spurs at the multiples of
`f_PFD / 4093`; no sub-fractional spurs (`MASH.dft_output_eq_zero_table`). -/
example {F L : ℕ} [NeZero (L * 4093)] (n₀ : ℕ) (j : ZMod (L * 4093)) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod (L * 4093) ↦
      ((runOutput (MASH.step 4093) (fun _ ↦ F) (MASH.reset 3) (n₀ + i.val) : ℤ) : ℂ)) j = 0 :=
  MASH.dft_output_eq_zero_table (by norm_num) (by norm_num) n₀ j hj

/-- Offsets for `M = 4094 = 2 · 23 · 89`: lines on the multiples of `f_PFD / 8188`, the ½
sub-fractional grid. -/
example {F L : ℕ} [NeZero (L * 8188)] (n₀ : ℕ) (j : ZMod (L * 8188)) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod (L * 8188) ↦
      ((runOutput (MASH.step 4094) (fun _ ↦ F) (MASH.reset 3) (n₀ + i.val) : ℤ) : ℂ)) j = 0 :=
  MASH.dft_output_eq_zero_table (by norm_num) (by norm_num) n₀ j hj

/-- Offsets for `M = 4095 = 3² · 5 · 7 · 13`: lines on the multiples of `f_PFD / 12285`, the 1/3
sub-fractional grid. -/
example {F L : ℕ} [NeZero (L * 12285)] (n₀ : ℕ) (j : ZMod (L * 12285)) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod (L * 12285) ↦
      ((runOutput (MASH.step 4095) (fun _ ↦ F) (MASH.reset 3) (n₀ + i.val) : ℤ) : ℂ)) j = 0 :=
  MASH.dft_output_eq_zero_table (by norm_num) (by norm_num) n₀ j hj

/-- Offsets for `M = 4092 = 2² · 3 · 11 · 31`: lines on the multiples of `f_PFD / 24552`, the 1/6
sub-fractional grid. -/
example {F L : ℕ} [NeZero (L * 24552)] (n₀ : ℕ) (j : ZMod (L * 24552)) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod (L * 24552) ↦
      ((runOutput (MASH.step 4092) (fun _ ↦ F) (MASH.reset 3) (n₀ + i.val) : ℤ) : ℂ)) j = 0 :=
  MASH.dft_output_eq_zero_table (by norm_num) (by norm_num) n₀ j hj

/-! ### Error-feedback modulators -/

/-- The second-order error-feedback modulator for `1/10` from the zero state: its first twenty
outputs (the same as the second-order MASH of Table 10.4) and the return of its state to zero
after 20 cycles. -/
example : (List.range 20).map (runOutput (EFM2.step 10) (fun _ => 1) ⟨0, 0⟩) =
      [0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0] ∧
    (runState (EFM2.step 10) (fun _ => 1) ⟨0, 0⟩ 20).e1 = 0 ∧
    (runState (EFM2.step 10) (fun _ => 1) ⟨0, 0⟩ 20).e2 = 0 := by
  decide +kernel

/-! ### Odd seeds: accumulator return periods against Hosseini and Kennedy's Table I (p. 2629) -/

/-- Order 1 (not a row of the table): the period is `M / gcd F M` whatever the seed; with
`M = 8` and input `2` the odd seed 1 first returns after 4 cycles. -/
example : (runState (MASH.step 8) (fun _ => 2) [⟨1, 0⟩] 4).map MASH.Stage.acc = [1] ∧
    ∀ t < 4, 0 < t → (runState (MASH.step 8) (fun _ => 2) [⟨1, 0⟩] t).map MASH.Stage.acc ≠ [1] := by
  decide +kernel

/-- Order 2 with `M = 2^4`: the minimum `2^(n-1) = 8` (input 2, seeds `(1, 0)`) and the maximum
`2^(n+1) = 32` (input 1) of the table's row. -/
example : (runState (MASH.step 16) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] 8).map MASH.Stage.acc =
      [1, 0] ∧
    (∀ t < 8, 0 < t → (runState (MASH.step 16) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] t).map
      MASH.Stage.acc ≠ [1, 0]) ∧
    (runState (MASH.step 16) (fun _ => 1) [⟨1, 0⟩, ⟨0, 0⟩] 32).map MASH.Stage.acc = [1, 0] ∧
    (∀ t < 32, 0 < t → (runState (MASH.step 16) (fun _ => 1) [⟨1, 0⟩, ⟨0, 0⟩] t).map
      MASH.Stage.acc ≠ [1, 0]) := by
  decide +kernel

/-- Order 4 with `M = 2^3`: the table's minimum `2^(n+1) = 16` (input 0) and maximum
`2^(n+2) = 32` (input 1), from the odd seed `(1, 0, 0, 0)`, by direct runs;
`MASH.map_acc_runState_eq_iff_of_odd_seed` gives the same split by the parity of the input for
every `n` and every other seed. -/
example : (runState (MASH.step 8) (fun _ => 0) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] 16).map
      MASH.Stage.acc = [1, 0, 0, 0] ∧
    (∀ t < 16, 0 < t → (runState (MASH.step 8) (fun _ => 0)
      [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] t).map MASH.Stage.acc ≠ [1, 0, 0, 0]) ∧
    (runState (MASH.step 8) (fun _ => 1) [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] 32).map
      MASH.Stage.acc = [1, 0, 0, 0] ∧
    (∀ t < 32, 0 < t → (runState (MASH.step 8) (fun _ => 1)
      [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] t).map MASH.Stage.acc ≠ [1, 0, 0, 0]) := by
  decide +kernel

/-- Order 5 with `M = 2^3`, input 3 and seeds `(1, 2, 3, 4, 5)`: a direct run first returns
after `2^(n+2) = 32` cycles, the row's value (`MASH.map_acc_runState_eq_iff_of_odd_seed`). -/
example : (runState (MASH.step 8) (fun _ => 3) [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩] 32).map
      MASH.Stage.acc = [1, 2, 3, 4, 5] ∧
    ∀ t < 32, 0 < t → (runState (MASH.step 8) (fun _ => 3)
      [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩] t).map MASH.Stage.acc ≠ [1, 2, 3, 4, 5] := by
  decide +kernel

/-- Beyond Table I, order 8 with `M = 2^2` and the odd seed `1` in the first of eight stages: by
`MASH.map_acc_runState_eq_iff_of_odd_seed` the accumulators return exactly at the multiples of
`2^(2 + ⌊log₂ 7⌋) = 16` for the even input `2`, and of `2^(2 + ⌊log₂ 8⌋) = 32` for the odd input
`1`; direct runs agree. -/
example : (∀ t, (runState (MASH.step (2 ^ 2)) (fun _ => 2)
        (⟨1, 0⟩ :: List.replicate 7 ⟨0, 0⟩) t).map MASH.Stage.acc =
        (⟨1, 0⟩ :: List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).map MASH.Stage.acc ↔ 2 ^ 4 ∣ t) ∧
    (∀ t, (runState (MASH.step (2 ^ 2)) (fun _ => 1)
        (⟨1, 0⟩ :: List.replicate 7 ⟨0, 0⟩) t).map MASH.Stage.acc =
        (⟨1, 0⟩ :: List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).map MASH.Stage.acc ↔ 2 ^ 5 ∣ t) ∧
    (runState (MASH.step 4) (fun _ => 2) (⟨1, 0⟩ :: List.replicate 7 ⟨0, 0⟩) 16).map
      MASH.Stage.acc = [1, 0, 0, 0, 0, 0, 0, 0] ∧
    (runState (MASH.step 4) (fun _ => 1) (⟨1, 0⟩ :: List.replicate 7 ⟨0, 0⟩) 16).map
      MASH.Stage.acc ≠ [1, 0, 0, 0, 0, 0, 0, 0] := by
  have hs : ∀ v ∈ (⟨1, 0⟩ :: List.replicate 7 ⟨0, 0⟩ : List MASH.Stage), v.acc < 2 ^ 2 := by
    decide +kernel
  refine ⟨fun t => ?_, fun t => ?_, by decide +kernel, by decide +kernel⟩
  · rw [MASH.map_acc_runState_eq_iff_of_odd_seed (by simp) hs (by decide) t]
    rw [show 2 + Nat.log 2 (if Odd 2 then (List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).length + 1
      else (List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).length) = 4 by decide +kernel]
  · rw [MASH.map_acc_runState_eq_iff_of_odd_seed (by simp) hs (by decide) t]
    rw [show 2 + Nat.log 2 (if Odd 1 then (List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).length + 1
      else (List.replicate 7 (⟨0, 0⟩ : MASH.Stage)).length) = 5 by decide +kernel]

namespace Incremental

open Finset Cslib.Electrical.IncrementalDeltaSigma

/-! ### Incremental converters, first order -/

/-- The integrator of the ideal first-order modulator with constant input `u`. -/
private noncomputable def ideal (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ideal u n + u - if 0 ≤ ideal u n then 1 else -1

/-- Without disturbances the mean of the bits is within `2 / N` of every input within the
reference. -/
example {u : ℝ} (hu : |u| ≤ 1) {N : ℕ} (hN : N ≠ 0) :
    |(∑ n ∈ range N, if 0 ≤ ideal u n then (1 : ℝ) else -1) / N - u| ≤ 2 / N := by
  have hv : ∀ n < N, |ideal u (n + 1) - (ideal u n + u - if 0 ≤ ideal u n then 1 else -1)| ≤ 0 :=
    fun n _ => by simp [ideal]
  have hy : ∀ n < N, Decides 0 (ideal u n) (if 0 ≤ ideal u n then 1 else -1) := fun n _ => by
    by_cases h : 0 ≤ ideal u n
    · exact Or.inl ⟨by simp [h], by linarith⟩
    · exact Or.inr ⟨by simp [h], by linarith⟩
  have hV := abs_integrator_le (U := 1) (by norm_num) (by norm_num [ideal]) (fun _ _ => hu) hy hv
  have h := abs_mean_sub_mean_le (ρ := 0) (by simp [ideal]) hV hv
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hN'] at h
  exact h.trans_eq (by ring)

/-! ### Incremental converters, second order -/

/-- The first integrator of a second-order modulator with gains `b = c = 1 / 2` and `a = 1`, for the
input zero: a run of period four. -/
private noncomputable def first (n : ℕ) : ℝ := ![0, -1 / 2, 0, 1 / 2] (Fin.ofNat 4 n)

/-- The second integrator of the same run. -/
private noncomputable def second (n : ℕ) : ℝ := ![0, -1, -1 / 4, 3 / 4] (Fin.ofNat 4 n)

/-- The bits of the same run. -/
private noncomputable def bits (n : ℕ) : ℝ := ![1, -1, -1, 1] (Fin.ofNat 4 n)

private theorem ofNat_succ (n : ℕ) : Fin.ofNat 4 (n + 1) = Fin.ofNat 4 n + 1 := by
  ext
  simp [Fin.val_add]

/-- The bits are the decisions of an ideal comparator on the second integrator. -/
example (n : ℕ) : Decides 0 (second n) (bits n) := by
  unfold second bits
  generalize Fin.ofNat 4 n = i
  fin_cases i <;> norm_num [Decides]

/-- The second integrator stays within `1`, so the estimate of the input zero is within
`4 / N.choose 2`. -/
example {N : ℕ} (hN : 2 ≤ N) : |estimate (1 / 2 * (1 / 2)) 1 bits N| ≤ 4 / N.choose 2 := by
  have h := abs_estimate_sub_rampMean_le (u := fun _ => 0) (y := bits) (z := first) (w := second)
    (a := 1) (b := 1 / 2) (c := 1 / 2) (ρ₁ := 0) (ρ₂ := 0) (e₁ := 0) (e₂ := 0) (W := 1) (N := N)
    (by norm_num) (by simp [first]) (by simp [second])
    (fun n _ => by
      unfold first bits
      rw [ofNat_succ]
      generalize Fin.ofNat 4 n = i
      fin_cases i <;> norm_num [Fin.add_def])
    (fun n _ => by
      unfold first second bits
      rw [ofNat_succ]
      generalize Fin.ofNat 4 n = i
      fin_cases i <;> norm_num [Fin.add_def])
    (by
      unfold second
      generalize Fin.ofNat 4 N = i
      fin_cases i <;> norm_num [abs_le])
  rw [rampMean_const 0 hN, sub_zero] at h
  refine h.trans_eq ?_
  norm_num [abs_of_pos, div_eq_mul_inv, mul_comm]

end Incremental

/-! ### A second-order converter that does not overload

`z' = z + (u - y) / 2` and `w' = w + z / 2 - y`, up to disturbances of at most `1/500` and `1/250`,
with a comparator that is uncertain within `± 1/50`, from start values within `± 1/100`. -/

section NoOverload

open Cslib.Electrical.IncrementalDeltaSigma Cslib.LinearAlgebra Mathlib.Tactic.Matrix Finset

/-- The modulator. The inputs are `u` and the two disturbances. The guards overlap in the band
where the comparator is uncertain. -/
private def secondOrder : PiecewiseAffine where
  modes := [⟨[[1, 0], [1/2, 1]], [[1/2, 1, 0], [0, 0, 1]], [-1/2, -1], [⟨[0, -1], 1/50⟩]⟩,
    ⟨[[1, 0], [1/2, 1]], [[1/2, 1, 0], [0, 0, 1]], [1/2, 1], [⟨[0, 1], 1/50⟩]⟩]
  input := [⟨[1, 0, 0], 7/10⟩, ⟨[-1, 0, 0], 7/10⟩, ⟨[0, 1, 0], 1/500⟩, ⟨[0, -1, 0], 1/500⟩,
    ⟨[0, 0, 1], 1/250⟩, ⟨[0, 0, -1], 1/250⟩]

/-- A polygon with 16 sides that the integrators never leave. -/
private def secondOrderRegion : InvariantPolyhedronCert where
  region := [⟨[-41/50, 1], 856/625⟩,
    ⟨[-1, 519/1000], 911/625⟩,
    ⟨[-1, 0], 1161/500⟩,
    ⟨[-1, -881/1000], 9683/2500⟩,
    ⟨[-159/250, -1], 33107/10000⟩,
    ⟨[-17/125, -1], 22963/10000⟩,
    ⟨[0, -1], 20403/10000⟩,
    ⟨[91/250, -1], 129/80⟩,
    ⟨[41/50, -1], 856/625⟩,
    ⟨[1, -519/1000], 911/625⟩,
    ⟨[1, 0], 1161/500⟩,
    ⟨[1, 881/1000], 9683/2500⟩,
    ⟨[159/250, 1], 33107/10000⟩,
    ⟨[17/125, 1], 22963/10000⟩,
    ⟨[0, 1], 20403/10000⟩,
    ⟨[-91/250, 1], 129/80⟩]
  start := [0, 0]
  input := [0, 0, 0]
  mult := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11/91, 80/91, 0, 0, 41/100, 0, 41/50, 1],
      [269361/1148840, 15746/28721, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1,
       519/1000],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 519/1000, 0, 1/2, 0, 1],
      [0, 2881/2000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3257239/2000000, 0, 1/2, 0, 1, 0,
       881/1000],
      [0, 142/125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99349/62500, 0, 159/500, 0,
       159/250, 0, 1],
      [0, 159/250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 332521/250000, 0, 17/250, 0,
       17/125, 0, 1],
      [0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2519/2000, 0, 0, 0, 0, 0, 1],
      [0, 17/125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133823/125000, 91/500, 0, 91/250, 0,
       0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 8/25, 0, 0, 0, 0, 0, 0, 2606/3125, 41/100, 0, 41/50, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1481/2000, 0, 0, 0, 0, 0, 0, 269361/2000000, 1/2, 0, 1, 0, 0,
       519/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1/2, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 881/2000, 1, 0, 0, 0, 0, 0, 1/2, 0, 1, 0, 881/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102/110125, 1000/881, 0, 0, 0, 0, 0, 159/500, 0, 159/250,
       0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 17/250, 0, 17/125, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91/125, 34/125, 0, 0, 0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 91/500, 0, 91/250, 1]],
    [[0, 8/25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2606/3125, 0, 41/100, 0, 41/50, 1],
      [0, 1481/2000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 269361/2000000, 0, 1/2, 0, 1,
       519/1000],
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1],
      [0, 0, 881/2000, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1, 0, 881/1000],
      [0, 0, 102/110125, 1000/881, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159/500, 0,
       159/250, 0, 1],
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17/250, 0, 17/125, 0, 1],
      [0, 0, 0, 0, 91/125, 34/125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91/500, 0, 91/250, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 11/91, 80/91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41/100, 0, 41/50, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 269361/1148840, 15746/28721, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1, 0,
       0, 519/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 519/1000, 1/2, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 2881/2000, 0, 0, 0, 0, 0, 0, 3257239/2000000, 1/2, 0, 1, 0,
       881/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 142/125, 0, 0, 0, 0, 0, 0, 99349/62500, 159/500, 0, 159/250,
       0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 159/250, 0, 0, 0, 0, 0, 0, 332521/250000, 17/250, 0, 17/125,
       0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 2519/2000, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 17/125, 0, 0, 0, 0, 0, 0, 133823/125000, 0, 91/500, 0, 91/250,
       1]]]

private theorem secondOrderRegion_check : secondOrderRegion.check secondOrder 2 3 = true := by
  decide +kernel

variable {u z w y : ℕ → ℝ}

/-- The last integrator stays within `2.041`. -/
private theorem abs_second_integrator_le (hz0 : |z 0| ≤ 1 / 100) (hw0 : |w 0| ≤ 1 / 100)
    (hu : ∀ n, |u n| ≤ 7 / 10) (hy : ∀ n, Decides (1 / 50) (w n) (y n))
    (hz : ∀ n, |z (n + 1) - (z n + 1 / 2 * (u n - y n))| ≤ 1 / 500)
    (hw : ∀ n, |w (n + 1) - (w n + 1 / 2 * z n - 1 * y n)| ≤ 1 / 250) (n : ℕ) :
    |w n| ≤ 2041 / 1000 := by
  have h0 : ![z 0, w 0] ∈ polyhedron 2 secondOrderRegion.region := by
    have h1 := abs_le.1 hz0
    have h2 := abs_le.1 hw0
    simp only [polyhedron, secondOrderRegion, Set.mem_ofPred_eq, List.forall_mem_cons,
      dotProduct, realOfList, ofList_apply, Fin.sum_univ_two]
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  have key := InvariantPolyhedronCert.mem_of_check secondOrderRegion_check
    (x := fun n => ![z n, w n]) h0 (fun n => ?_) n
  · have b (l : List ℚ) (c : HalfSpace)
        (hc : HalfSpace.follows 2 secondOrderRegion.region l c = true) :=
      HalfSpace.dotProduct_le_of_follows hc key
    have b1 := b (List.replicate 14 0 ++ [1]) ⟨[0, 1], 2041/1000⟩ (by decide +kernel)
    have b2 := b (List.replicate 6 0 ++ [1]) ⟨[0, -1], 2041/1000⟩ (by decide +kernel)
    simp only [dotProduct, realOfList, ofList_apply, Fin.sum_univ_two] at b1 b2
    norm_num at b1 b2
    exact abs_le.2 ⟨by linarith, b1⟩
  · -- what each step misses is a disturbance
    let d : Fin 3 → ℝ := ![u n, z (n + 1) - (z n + 1 / 2 * (u n - y n)),
      w (n + 1) - (w n + 1 / 2 * z n - 1 * y n)]
    have hd : d ∈ polyhedron 3 secondOrder.input := by
      have h1 := abs_le.1 (hu n)
      have h2 := abs_le.1 (hz n)
      have h3 := abs_le.1 (hw n)
      simp only [polyhedron, secondOrder, Set.mem_ofPred_eq, List.forall_mem_cons, d,
        dotProduct, realOfList, ofList_apply, Fin.sum_univ_three]
      norm_num
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    rcases hy n with ⟨h, hs⟩ | ⟨h, hs⟩
    · refine ⟨_, List.mem_cons_self .., ?_, d, hd, ?_⟩
      · simp [polyhedron, dotProduct, realOfList, ofList_apply, Fin.sum_univ_two]
        linarith
      · funext i
        fin_cases i <;> simp [AffineMode.next, Matrix.mulVec, dotProduct, realOfRows, realOfList,
          ofLists_apply, ofList_apply, Fin.sum_univ_two, Fin.sum_univ_three, d, h] <;> ring
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, d, hd, ?_⟩
      · simp [polyhedron, dotProduct, realOfList, ofList_apply, Fin.sum_univ_two]
        linarith
      · funext i
        fin_cases i <;> simp [AffineMode.next, Matrix.mulVec, dotProduct, realOfRows, realOfList,
          ofLists_apply, ofList_apply, Fin.sum_univ_two, Fin.sum_univ_three, d, h] <;> ring

/-- **The accuracy without an assumption about overload**: for every constant input `x` within 70 %
of the reference, the decoded value is within the stated bound of `x`. -/
private theorem abs_estimate_sub_le {x : ℝ} (hx : |x| ≤ 7 / 10) (hz0 : |z 0| ≤ 1 / 100)
    (hw0 : |w 0| ≤ 1 / 100) (hy : ∀ n, Decides (1 / 50) (w n) (y n))
    (hz : ∀ n, |z (n + 1) - (z n + 1 / 2 * (x - y n))| ≤ 1 / 500)
    (hw : ∀ n, |w (n + 1) - (w n + 1 / 2 * z n - 1 * y n)| ≤ 1 / 250) {N : ℕ} (hN : 2 ≤ N) :
    |estimate (1 / 2 * (1 / 2)) 1 y N - x| ≤
      (2041 / 1000 + 1 / 100 + |1 / 2| * (N * (1 / 100) + N.choose 2 * (1 / 500)) + N * (1 / 250)) /
        (|1 / 2 * (1 / 2)| * N.choose 2) := by
  have := abs_estimate_sub_rampMean_le (u := fun _ => x) (N := N) (by norm_num) hz0 hw0
    (fun n _ => hz n) (fun n _ => hw n)
    (abs_second_integrator_le hz0 hw0 (fun _ => hx) hy hz hw N)
  rwa [rampMean_const x hN] at this

end NoOverload

end CslibFrontierTests.DeltaSigma
