/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic
public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Probabilistic
public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMProgram

import CslibFrontier.Foundations.Data.Nat.Subexponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-`2 ^ n` `GF(2)` Degree-`d` Polynomial-System `SAT` on the Word RAM

Self-contained Lean 4 formalization of the Lokshtanov–Paturi–Tamaki–Williams–Yu (`LPTWY`)
sub-`2 ^ n` randomized satisfiability algorithm for degree-`d` polynomial systems over `𝔽₂`
([LokshtanovPaturiTamakiWilliamsYu2017], *SODA* 2017) on the width-blind randomized standard-basis
Word RAM (`Cslib.WordRAM`, `Basis.standard`).

Scope note: this development formalizes the `GF(2)` decision case of
[LokshtanovPaturiTamakiWilliamsYu2017] (not general `GF(q)` for `q > 2`); for `d = 2`,
the unified block split `lptwyBlock n 2` (`(2 * n - 38) / 17` for `n ≥ 19`) gives
`< 2 ^ (n - n / 10)` rather than LPTWY's specialized quadratic bound `O*(2 ^ (0.8765 n))`.

## Module layout

* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic`: explicit multilinear `𝔽₂` polynomials and
  systems (`F2Poly`, `F2PolySystem`), suffix-block parameters (`lptwyBlock`) with linear lower
  bounds (`lptwyBlock_ge_div_six_mul`, `lptwyBlock_ge_div_five_mul`), flat Word-RAM input encoding
  (`encodeLptwyInput`), and explicit sub-`2 ^ n` time bound (`lptwyWordRAMTime_lt_two_pow`).
* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Probabilistic`: 2-FMT low-degree reconstruction,
  random isolating products, majority block-isolation, capped candidate verification, single-round
  and amplified `PMF` distributions (`lptwyPMF`, `lptwyAmplifiedPMF`), and `k`-round amplification
  theorems (`lptwyAmplifiedPMF_false_of_not_satisfiable`,
  `lptwyAmplifiedPMF_true_ge_of_satisfiable`).
* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMFMT`: internal parametric in-place `𝔽₂`
  Fast Möbius Transform butterfly subroutine (`f2FmtSub`) on `Code .standard`.
* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMEval`: internal register file (`LptwyReg`),
  immutable frame invariant (`LptwyFrame`), and core deterministic evaluation subroutines
  (`popcountCode`, `evalSysCode`, `evalFRCode`).
* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMSubroutines`: internal table construction,
  degree masking, vote accumulation, and capped suffix-verification subroutines (`zeroVotesCode`,
  `maskLowDegCode`, `accVotesCode`, `fillTblCode`, `verifyScanCode`).
* `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMProgram`: certified width-blind randomized
  Word-RAM solver (`lptwyProgram`) and width-blindness (`not_readsWidth_lptwyProgram`).

## Main definitions

* `Cslib.Algorithms.SAT.F2Poly`, `Cslib.Algorithms.SAT.F2PolySystem`: explicit multilinear `𝔽₂`
  polynomials and polynomial systems (`eval`, `degreeBound`, `totalLiterals`, `Satisfies`,
  `IsSatisfiable`, `syntaxSize`).
* `Cslib.Algorithms.SAT.lptwyBlock`: LPTWY suffix-block split `n₂ = lptwyBlock n d`.
* `Cslib.Algorithms.SAT.lptwyPMF`, `Cslib.Algorithms.SAT.lptwyAmplifiedPMF`: single-round and
  `reps`-round amplified LPTWY acceptance distributions.
* `Cslib.Algorithms.SAT.encodeLptwyInput`, `Cslib.Algorithms.SAT.lptwyWordBound`,
  `Cslib.Algorithms.SAT.lptwyWordRAMTime`, `Cslib.Algorithms.SAT.lptwyRandCalls`,
  `Cslib.Algorithms.SAT.lptwyProgram`: flat Word-RAM input encoding, word/time/entropy bounds, and
  width-blind `Basis.standard` randomized LPTWY program.

## Main results

* `Cslib.Algorithms.SAT.lptwyPMF_false_of_not_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyPMF_true_ge_of_satisfiable`: zero false positives and `≥ 3 / 8`
  single-round detection probability.
* `Cslib.Algorithms.SAT.exists_lptwyWordRAMTime_lt_two_pow`,
  `Cslib.Algorithms.SAT.exists_lptwyWordRAMTime_lt_two_pow_of_two_le`: asymptotic exponential
  Word-RAM running-time upper bounds (`2 ^ (n - n / (6 * max d 1))` for all `d` and
  `2 ^ (n - n / (5 * d))` for all `d ≥ 2`) under polynomial syntactic size and repetition counts.
* `Cslib.Algorithms.SAT.lptwyProgram_spec`,
  `Cslib.Algorithms.SAT.lptwyProgram_reject_of_not_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyProgram_accept_ge_of_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyProgram_accept_two_mul_ge_of_satisfiable`,
  `Cslib.Algorithms.SAT.exists_lptwyProgram_asymptotic_of_two_le`: end-to-end sub-`2 ^ n`
  randomized Word-RAM `GF(2)` degree-`d` polynomial-system `SAT` upper bounds.

## Implementation notes

* All primary registered theorems live directly in this top-level module so downstream consumers
  and result registries observe a single canonical defining module, while the algebraic,
  probabilistic, and Word-RAM verification layers remain factored into cohesive submodules.
* `WordRAMFMT`, `WordRAMEval`, and `WordRAMSubroutines` are imported privately by
  `WordRAMProgram`, keeping internal Word-RAM register assignments, loop code, and invariant
  predicates out of the public surface exposed to importers of this module.
* Shared internal definitions required across submodules live under
  `Cslib.Algorithms.SAT.LptwyInternal`, preserving the exact `Cslib.Algorithms.SAT` public API.

## References

* [D. Lokshtanov, R. Paturi, S. Tamaki, R. R. Williams, H. Yu, *Beating Brute Force for Systems of
  Polynomial Equations over Finite Fields*][LokshtanovPaturiTamakiWilliamsYu2017]
* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
-/

public section

namespace Cslib.Algorithms.SAT

open Cslib Cslib.Probability Cslib.WordRAM
open scoped ENNReal

section Headlines

variable {w n m d reps : ℕ}

/-- **Perfect one-sided soundness (`0` false positives):** if `sys` is unsatisfiable, `lptwyPMF`
returns `false` with probability `1`. -/
theorem lptwyPMF_false_of_not_satisfiable {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable) :
    lptwyPMF d sys = PMF.pure false := by
  have hconst : LptwyInternal.lptwyDecide d sys = Function.const _ false := by
    funext ω
    unfold LptwyInternal.lptwyDecide
    cases hf : LptwyInternal.lptwyFind d sys ω with
    | none => rfl
    | some z => exact absurd ⟨z, LptwyInternal.lptwyFind_sound sys ω hf⟩ hunsat
  rw [LptwyInternal.lptwyPMF_def, hconst, PMF.map_const]

/-- **Single-round LPTWY detection probability (`≥ 3 / 8`):** when `sys` is satisfiable and
satisfies `sys.degreeBound d`, `lptwyPMF d sys` accepts with probability at least
`3 / 8` (and in particular at least `1 / 4`). -/
theorem lptwyPMF_true_ge_of_satisfiable {sys : F2PolySystem n m}
    (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    (3 / 8 : ℝ≥0∞) ≤ lptwyPMF d sys true := by
  have hcard := LptwyInternal.card_lptwyDecide_true_ge_of_satisfiable hdeg hsat
  rw [LptwyInternal.lptwyPMF_def, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  have hle := LptwyInternal.ennreal_div_le_div_of_mul_le (a := 3) (b := 8) (by decide)
    Fintype.card_ne_zero (mul_comm _ 8 ▸ hcard)
  simpa only [Nat.cast_ofNat] using hle

private theorem exists_lptwyWordRAMTime_lt_two_pow_of_margin (d c A r B s q N_blk : ℕ)
    (hq : 0 < q) (hmargin : ∀ n, N_blk ≤ n → n / s + n / q ≤ lptwyBlock n d) :
    ∃ N₀ : ℕ, ∀ (n m reps : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ A * (n + 1) ^ c → reps ≤ B * (n + 1) ^ r →
      lptwyWordRAMTime d reps sys < 2 ^ (n - n / s) := by
  let C := 250 * (B + 1) * (A + 1)
  let e := c + r + 3
  have hsubexp : SubexponentiallyBounded (fun n => C * (n + 1) ^ e + 1) :=
    ((SubexponentiallyBounded.const C).mul
      ((SubexponentiallyBounded.id.add (SubexponentiallyBounded.const 1)).pow e)).add
      (SubexponentiallyBounded.const 1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hsubexp.eventually_le_two_pow_div q hq)
  refine ⟨max (max N_blk 3) N₁, fun n m reps sys hn hsz hreps => ?_⟩
  have hn_blk : N_blk ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hpow_le : C * (n + 1) ^ e + 1 ≤ 2 ^ (n / q) := hN₁ n ((le_max_right _ _).trans hn)
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  set k := n / s
  have hblk : k + n / q ≤ n₂ := hmargin n hn_blk
  have hn₂_le : n₂ ≤ n := LptwyInternal.lptwyBlock_le n d
  have hmul_bound := LptwyInternal.lptwyWordRAMTime_overhead_le (d := d) (c := c) (A := A)
    (reps := reps) sys hn3 hsz
  have hreps_le : reps + 1 ≤ (B + 1) * (n + 1) ^ r := by
    have h1 : 1 ≤ (n + 1) ^ r := Nat.one_le_pow r (n + 1) (by omega)
    rw [add_mul, one_mul]
    omega
  have hpoly : 250 * (reps + 1) * (A + 1) * (n + 1) ^ (c + 3) ≤ C * (n + 1) ^ e := by
    calc 250 * (reps + 1) * (A + 1) * (n + 1) ^ (c + 3)
        ≤ 250 * ((B + 1) * (n + 1) ^ r) * (A + 1) * (n + 1) ^ (c + 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 250 hreps_le))
      _ = C * ((n + 1) ^ r * (n + 1) ^ (c + 3)) := by
          dsimp only [C]
          ring
      _ = C * (n + 1) ^ e := by
          rw [← pow_add, show r + (c + 3) = e by dsimp only [e]; omega]
  have hdom : reps * ((2 * n₂ + 1) *
      (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
      (20 * sys.syntaxSize + 64)) + 64 < 2 ^ (n₂ - k) :=
    lt_of_le_of_lt (hmul_bound.trans hpoly)
      (lt_of_lt_of_le (by omega : C * (n + 1) ^ e < 2 ^ (n / q))
        (Nat.pow_le_pow_right (by decide) (by omega : n / q ≤ n₂ - k)))
  have hexp : n₂ - k + n₁ = n - k := by
    have hk : k ≤ n₂ := Nat.le_of_add_right_le hblk
    have hadd : n₂ + n₁ = n := Nat.add_sub_of_le hn₂_le
    omega
  calc lptwyWordRAMTime d reps sys
      ≤ _ * 2 ^ n₁ := LptwyInternal.lptwyWordRAMTime_le_mul_two_pow sys
    _ < 2 ^ (n₂ - k) * 2 ^ n₁ := Nat.mul_lt_mul_of_pos_right hdom (by positivity)
    _ = 2 ^ (n - k) := by rw [← pow_add, hexp]

/-- **Asymptotic exponential sub-`2 ^ n` theorem for ALL `d : ℕ`:** for every degree bound `d`,
every polynomial size bound `A * (n + 1) ^ c`, and every polynomial repetition bound
`B * (n + 1) ^ r`, there exists a threshold `N₀` such that for ALL `n ≥ N₀`, ALL repetition counts
`reps ≤ B * (n + 1) ^ r`, and ALL polynomial systems `sys : F2PolySystem n m` with
`sys.syntaxSize ≤ A * (n + 1) ^ c`, the actual Word-RAM running time `lptwyWordRAMTime d reps sys`
is strictly below `2 ^ (n - n / (6 * max d 1))`. -/
theorem exists_lptwyWordRAMTime_lt_two_pow (d c A r B : ℕ) :
    ∃ N₀ : ℕ, ∀ (n m reps : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ A * (n + 1) ^ c → reps ≤ B * (n + 1) ^ r →
      lptwyWordRAMTime d reps sys < 2 ^ (n - n / (6 * max d 1)) :=
  exists_lptwyWordRAMTime_lt_two_pow_of_margin d c A r B (6 * max d 1) (144 * max d 1)
    (864 * max d 1 + 720) (by have := le_max_right d 1; omega)
    fun _ hn => LptwyInternal.lptwyBlock_ge_div_six_mul_add_margin hn

/-- **Asymptotic `2 ^ (n - n / (5 * d))` Word-RAM time bound for `d ≥ 2`:** for every degree bound
`d ≥ 2`, every polynomial size bound `A * (n + 1) ^ c`, and every polynomial repetition bound
`B * (n + 1) ^ r`, there exists a threshold `N₀` such that for ALL `n ≥ N₀`, ALL repetition counts
`reps ≤ B * (n + 1) ^ r`, and ALL polynomial systems `sys : F2PolySystem n m` with
`sys.syntaxSize ≤ A * (n + 1) ^ c`, the actual Word-RAM running time `lptwyWordRAMTime d reps sys`
is strictly below `2 ^ (n - n / (5 * d))`. -/
theorem exists_lptwyWordRAMTime_lt_two_pow_of_two_le (d : ℕ) (hd : 2 ≤ d) (c A r B : ℕ) :
    ∃ N₀ : ℕ, ∀ (n m reps : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ A * (n + 1) ^ c → reps ≤ B * (n + 1) ^ r →
      lptwyWordRAMTime d reps sys < 2 ^ (n - n / (5 * d)) :=
  exists_lptwyWordRAMTime_lt_two_pow_of_margin d c A r B (5 * d) (70 * d)
    (210 * d + 175) (by omega)
    fun _ hn => LptwyInternal.lptwyBlock_ge_div_five_mul_add_margin hd hn

/-- **End-to-end randomized Word-RAM specification of the LPTWY `GF(2)` degree-`d` polynomial-system
`SAT` algorithm:** at any word width `w` satisfying `Fits w (lptwyWordBound d reps sys)` and fuel
`T ≥ lptwyWordRAMTime d reps sys`:

1. every execution path halts cleanly within `T` instructions (`RandHaltsWithin`);
2. every path makes at most `lptwyRandCalls d reps` `rand` calls (`RandCallsBounded`) and consumes
   at most `lptwyRandCalls d reps` entropy bits (`RandBitsBounded`);
3. the acceptance observation `RandCfg.accepts` has exact distribution
   `lptwyAmplifiedPMF reps d sys`. -/
theorem lptwyProgram_spec {T : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    RandHaltsWithin w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T ∧
      RandCallsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
        (lptwyRandCalls (n := n) (m := m) d reps) ∧
      RandBitsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
        (lptwyRandCalls (n := n) (m := m) d reps) ∧
      (evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts =
        lptwyAmplifiedPMF reps d sys := by
  obtain ⟨hhalt, hcalls, hlaw⟩ := LptwyInternal.lptwyProgram_halts_calls_law sys hw hT
  exact ⟨hhalt, hcalls, LptwyInternal.randBitsBounded_lptwyProgram sys hw hT, hlaw⟩

/-- **Zero false positives on the randomized Word RAM:** when `sys` is unsatisfiable, `lptwyProgram`
rejects with probability `1`. -/
theorem lptwyProgram_reject_of_not_satisfiable {T : ℕ}
    {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    (evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts =
      PMF.pure false := by
  obtain ⟨_, _, _, hlaw⟩ := lptwyProgram_spec sys hw hT
  rw [hlaw, lptwyAmplifiedPMF_false_of_not_satisfiable reps hunsat]

/-- **Certified detection probability (`≥ 1 - (5 / 8) ^ reps`, in particular `≥ 3 / 8` for
`reps = 1`) on the randomized Word RAM:** when `sys` is satisfiable and satisfies
`sys.degreeBound d`, `lptwyProgram` accepts with probability at least `1 - (5 / 8) ^ reps`. -/
theorem lptwyProgram_accept_ge_of_satisfiable {T : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    1 - (5 / 8 : ℝ≥0∞) ^ reps ≤
      ((evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts)
        true := by
  obtain ⟨_, _, _, hlaw⟩ := lptwyProgram_spec sys hw hT
  rw [hlaw]
  exact lptwyAmplifiedPMF_true_ge_of_satisfiable reps hdeg hsat

/-- **Amplified detection probability (`≥ 1 - 2 ^ (-k)`) on the randomized Word RAM:** running
`2 * k` rounds of `lptwyProgram` on a satisfiable degree-`≤ d` system accepts with probability at
least `1 - 2 ^ (-k)`. -/
theorem lptwyProgram_accept_two_mul_ge_of_satisfiable {k T : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d (2 * k) sys)) (hT : lptwyWordRAMTime d (2 * k) sys ≤ T) :
    1 - (2⁻¹ : ℝ≥0∞) ^ k ≤
      ((evalRand w lptwyProgram T (State.init (encodeLptwyInput d (2 * k) sys))).map
        RandCfg.accepts) true := by
  obtain ⟨_, _, _, hlaw⟩ := lptwyProgram_spec sys hw hT
  rw [hlaw]
  exact LptwyInternal.lptwyAmplifiedPMF_two_mul_ge_of_satisfiable k hdeg hsat

/-- **Unified end-to-end asymptotic Word-RAM `GF(2)` degree-`d` `SAT` theorem (`d ≥ 2`):**
for every degree bound `d ≥ 2` and every polynomial size bound `A * (n + 1) ^ c`, there exists
a threshold `N₀` such that for every `n ≥ N₀`, every polynomial system `sys : F2PolySystem n m`
with `sys.syntaxSize ≤ A * (n + 1) ^ c`, and every word width `w` with
`Fits w (lptwyWordBound d (2 * n) sys)`, running `lptwyProgram` with `reps = 2 * n` and fuel
`2 ^ (n - n / (5 * d))`:

1. satisfies `lptwyWordRAMTime d (2 * n) sys < 2 ^ (n - n / (5 * d))` and halts cleanly on every
   execution path within `2 ^ (n - n / (5 * d))` instructions;
2. rejects every unsatisfiable system with probability `1` (zero false positives);
3. accepts every satisfiable degree-`≤ d` system with probability at least `1 - 2 ^ (-n)`. -/
theorem exists_lptwyProgram_asymptotic_of_two_le (d : ℕ) (hd : 2 ≤ d) (c A : ℕ) :
    ∃ N₀ : ℕ, ∀ (n m w : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ A * (n + 1) ^ c →
      Fits w (lptwyWordBound d (2 * n) sys) →
      lptwyWordRAMTime d (2 * n) sys < 2 ^ (n - n / (5 * d)) ∧
        RandHaltsWithin w lptwyProgram (State.init (encodeLptwyInput d (2 * n) sys))
          (2 ^ (n - n / (5 * d))) ∧
        (¬ sys.IsSatisfiable →
          (evalRand w lptwyProgram (2 ^ (n - n / (5 * d)))
            (State.init (encodeLptwyInput d (2 * n) sys))).map RandCfg.accepts =
            PMF.pure false) ∧
        (sys.degreeBound d → sys.IsSatisfiable →
          1 - (2⁻¹ : ℝ≥0∞) ^ n ≤
            ((evalRand w lptwyProgram (2 ^ (n - n / (5 * d)))
              (State.init (encodeLptwyInput d (2 * n) sys))).map RandCfg.accepts) true) := by
  obtain ⟨N₀, hN₀⟩ := exists_lptwyWordRAMTime_lt_two_pow_of_two_le d hd c A 1 2
  refine ⟨N₀, fun n m w sys hn hsz hw => ?_⟩
  have hlt : lptwyWordRAMTime d (2 * n) sys < 2 ^ (n - n / (5 * d)) :=
    hN₀ n m (2 * n) sys hn hsz (by rw [pow_one]; omega)
  have hT : lptwyWordRAMTime d (2 * n) sys ≤ 2 ^ (n - n / (5 * d)) := hlt.le
  exact ⟨hlt, (lptwyProgram_spec sys hw hT).1,
    fun hunsat => lptwyProgram_reject_of_not_satisfiable hunsat hw hT,
    fun hdeg hsat => lptwyProgram_accept_two_mul_ge_of_satisfiable hdeg hsat hw hT⟩

end Headlines

end Cslib.Algorithms.SAT
