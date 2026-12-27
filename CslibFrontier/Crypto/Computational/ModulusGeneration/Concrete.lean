/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ModulusGeneration
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Event Games, Prime-Output Symmetry, and Small-Bitwidth Boundaries for Modulus Generation

Concrete `Game` error bounds, zero-error prime-output symmetry (`Game.IndistinguishableWithin`),
and exact finite-parameter boundary evaluations (`n = 0, 1, 2, 3`) for
`CslibFrontier/Crypto/Computational/ModulusGeneration.lean`:

1. **Concrete failure and invalid-output `Game` bounds**: plain event games `randomPrimeFailGame`,
   `randomPrimeCompositeGame`, and `genModulusInvalidGame` lift the `ENNReal` bounds of
   `ModulusGeneration.lean` (`nonPrimeRate n ^ (3 * n ^ 2)`, `2⁻ⁿ` for `n ≠ 1`,
   `3 * n ^ 2 / 2 ^ n`, and `(6 * n ^ 2 + 2) / 2 ^ n` for all `n : ℕ`) to `ℝ≥0`
   `Game.succProbability` bounds.
2. **Prime-output symmetry (`0` error)**: `eval_randomPrime_some_eq` gives exact `0`-advantage
   `Game.IndistinguishableWithin` between `randomPrime n` and `Option.map (Equiv.swap p q)` over
   arbitrary `{Within}` for any `n`-bit primes `p, q`
   (`indistinguishableWithin_randomPrimeSwapGame`).
3. **Small-bitwidth boundaries (`n = 0, 1, 2, 3`)**: at `n = 0` and `n = 1`, `randomPrime` and
   `genModulus` fail with exact probability `1` (`succProbability_randomPrimeFailGame_zero`,
   `eval_randomPrime_one`, `eval_genModulus_one`, witnessing sharpness at `n = 1`); at `n = 2` every
   candidate lies in `{2, 3}`, yielding exact `0`-error generation; and at `n = 3` (`{4, 5, 6, 7}`)
   exact `nonPrimeRate 3 = 2⁻¹`.

## Main definitions

* `Cslib.Crypto.nonPrimeRate`: probability in `ℝ≥0` that `primeCandidate n` is composite.
* `Cslib.Crypto.randomPrimeCompositeGame`, `Cslib.Crypto.randomPrimeFailGame`,
  `Cslib.Crypto.genModulusInvalidGame`: plain event `Game`s for composite prime output, prime
  generation failure, and invalid modulus output (characterized in `ℝ≥0∞` by
  `coe_succProbability_randomPrimeCompositeGame`, `coe_succProbability_randomPrimeFailGame`, and
  `coe_succProbability_genModulusInvalidGame`).
* `Cslib.Crypto.randomPrimeIdGame`, `Cslib.Crypto.randomPrimeSwapGame`: concrete
  conditional-uniformity symmetry games.

## Main results

* `Cslib.Crypto.coe_nonPrimeRate`: coercion of `nonPrimeRate n` to `ENNReal`.
* `Cslib.Crypto.succProbability_randomPrimeCompositeGame_le`,
  `Cslib.Crypto.succProbability_randomPrimeFailGame_le`,
  `Cslib.Crypto.succProbability_randomPrimeFailGame_le_inv_two_pow`,
  `Cslib.Crypto.succProbability_genModulusInvalidGame_le`,
  `Cslib.Crypto.succProbability_genModulusInvalidGame_le_inv_two_pow`: `Game.succProbability` error
  bounds.
* `Cslib.Crypto.indistinguishableWithin_randomPrimeSwapGame`: `0`-error prime-output symmetry over
  arbitrary `{Within}`.
* `Cslib.Crypto.eval_randomPrime_one`, `Cslib.Crypto.eval_genModulus_one`,
  `Cslib.Crypto.eval_randomPrime_two_exact`, `Cslib.Crypto.nonPrimeRate_one`,
  `Cslib.Crypto.nonPrimeRate_two`, `Cslib.Crypto.nonPrimeRate_three`: exact finite-bitwidth
  boundary evaluations.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Helpers

/-- Probability in `ℝ≥0` that a uniform `n`-bit candidate from `primeCandidate n` is not prime. -/
noncomputable def nonPrimeRate (n : ℕ) : ℝ≥0 :=
  ((ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime}).toNNReal

/-- Coercion of `nonPrimeRate n` back to the `ENNReal` outer measure. -/
theorem coe_nonPrimeRate (n : ℕ) :
    (nonPrimeRate n : ℝ≥0∞) = (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} :=
  ENNReal.coe_toNNReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply])))

private def isValidGenModulusOut (n : ℕ) : Option (ℕ × ℕ × ℕ) → Bool
  | some (N, p, q) =>
      decide (N = p * q ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n)
  | none => false

end Helpers

section EventGames

/-- Event `Game` outputting `true` iff `randomPrime n` returns `some p` with `¬ p.Prime`. -/
noncomputable def randomPrimeCompositeGame (n : ℕ) : Game :=
  (ProbComp.eval (randomPrime n)).map fun
    | some p => !p.Prime
    | none => false

/-- Event `Game` outputting `true` iff `randomPrime n` fails (`none`). -/
noncomputable def randomPrimeFailGame (n : ℕ) : Game :=
  (ProbComp.eval (randomPrime n)).map Option.isNone

/-- Event `Game` outputting `true` iff `genModulus n` fails to emit a valid `n`-bit RSA triple
`(p * q, p, q)` with primes `p, q`. -/
noncomputable def genModulusInvalidGame (n : ℕ) : Game :=
  (ProbComp.eval (genModulus n)).map fun out => !isValidGenModulusOut n out

/-- Coercion of `Game.succProbability (randomPrimeCompositeGame n)` to `ℝ≥0∞`, characterizing it
as the composite-output outer measure of `randomPrime n`. -/
theorem coe_succProbability_randomPrimeCompositeGame (n : ℕ) :
    (Game.succProbability (randomPrimeCompositeGame n) : ℝ≥0∞) =
      (ProbComp.eval (randomPrime n)).toOuterMeasure
        {found | ∃ p, found = some p ∧ ¬ p.Prime} := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), randomPrimeCompositeGame,
    Probability.PMF.map_apply_eq_toOuterMeasure]
  congr 1; ext (_ | q) <;> simp

/-- `randomPrime n` emits a composite number with probability at most `3 * n ^ 2 / 2 ^ n`. -/
theorem succProbability_randomPrimeCompositeGame_le (n : ℕ) :
    Game.succProbability (randomPrimeCompositeGame n) ≤ (3 * n ^ 2 : ℝ≥0) / 2 ^ n := by
  ennreal_to_nnreal [← coe_succProbability_randomPrimeCompositeGame, div_eq_mul_inv] using
    toOuterMeasure_randomPrime_not_prime_le n

/-- Coercion of `Game.succProbability (randomPrimeFailGame n)` to `ℝ≥0∞`, characterizing it as the
failure probability `ProbComp.eval (randomPrime n) none`. -/
theorem coe_succProbability_randomPrimeFailGame (n : ℕ) :
    (Game.succProbability (randomPrimeFailGame n) : ℝ≥0∞) =
      ProbComp.eval (randomPrime n) none := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), randomPrimeFailGame]
  exact Probability.PMF.map_apply_eq_of_unique _ rfl fun f _ h => by cases f <;> simp_all

/-- `randomPrime n` returns `none` with probability at most `nonPrimeRate n ^ (3 * n ^ 2)`. -/
theorem succProbability_randomPrimeFailGame_le (n : ℕ) :
    Game.succProbability (randomPrimeFailGame n) ≤ nonPrimeRate n ^ (3 * n ^ 2) := by
  ennreal_to_nnreal [← coe_succProbability_randomPrimeFailGame, ← coe_nonPrimeRate] using
    eval_randomPrime_none_le n

/-- For `n ≠ 1`, `randomPrime n` returns `none` with probability at most `(2 ^ n : ℝ≥0)⁻¹`. -/
theorem succProbability_randomPrimeFailGame_le_inv_two_pow {n : ℕ} (hn : n ≠ 1) :
    Game.succProbability (randomPrimeFailGame n) ≤ (2 ^ n : ℝ≥0)⁻¹ := by
  rcases Nat.lt_or_gt_of_ne hn with hn0 | hn1
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
    exact (Game.succProbability_le_one _).trans_eq (by norm_num)
  · ennreal_to_nnreal [← coe_succProbability_randomPrimeFailGame] using
      eval_randomPrime_none_le_inv_two_pow hn1

/-- Coercion of `Game.succProbability (genModulusInvalidGame n)` to `ℝ≥0∞`, characterizing it as
the outer measure of `genModulus n` failing to emit a valid `n`-bit RSA triple. -/
theorem coe_succProbability_genModulusInvalidGame (n : ℕ) :
    (Game.succProbability (genModulusInvalidGame n) : ℝ≥0∞) =
      (ProbComp.eval (genModulus n)).toOuterMeasure
        {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
          2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), genModulusInvalidGame,
    Probability.PMF.map_apply_eq_toOuterMeasure]
  congr 1
  ext out
  rcases out with _ | ⟨N, p', q'⟩
  · simp [isValidGenModulusOut]
  · simp only [Set.mem_ofPred_eq, isValidGenModulusOut, Bool.not_eq_true',
      decide_eq_false_iff_not, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro hnot ⟨p'', q'', ⟨rfl, rfl, rfl⟩, hrest⟩
      exact hnot ⟨rfl, hrest⟩
    · rintro hnot ⟨rfl, hrest⟩
      exact hnot ⟨p', q', ⟨rfl, rfl, rfl⟩, hrest⟩

/-- `genModulus n` fails to produce a valid RSA triple with probability at most
`2 * (nonPrimeRate n ^ (3 * n ^ 2) + 3 * n ^ 2 / 2 ^ n)`. -/
theorem succProbability_genModulusInvalidGame_le (n : ℕ) :
    Game.succProbability (genModulusInvalidGame n) ≤
      2 * (nonPrimeRate n ^ (3 * n ^ 2) + (3 * n ^ 2 : ℝ≥0) / 2 ^ n) := by
  ennreal_to_nnreal [← coe_succProbability_genModulusInvalidGame, ← coe_nonPrimeRate,
    div_eq_mul_inv] using toOuterMeasure_genModulus_invalid_le n

/-- For every `n : ℕ`, `genModulus n` fails to produce a valid RSA triple with probability at most
`(6 * n ^ 2 + 2) / 2 ^ n`. -/
theorem succProbability_genModulusInvalidGame_le_inv_two_pow (n : ℕ) :
    Game.succProbability (genModulusInvalidGame n) ≤ (6 * n ^ 2 + 2 : ℝ≥0) / 2 ^ n := by
  ennreal_to_nnreal [← coe_succProbability_genModulusInvalidGame, div_eq_mul_inv] using
    toOuterMeasure_genModulus_invalid_le_inv_two_pow n

end EventGames

section PrimeUniformitySymmetry

/-- Original `randomPrime` experiment for conditional-uniformity testing. -/
@[expose] noncomputable def randomPrimeIdGame (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D found)

/-- Swapped `randomPrime` experiment exchanging `some p` and `some q` via `Equiv.swap p q`. -/
@[expose] noncomputable def randomPrimeSwapGame (p q : ℕ)
    (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D (found.map (Equiv.swap p q)))

private theorem map_swap_eval_randomPrime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n)
    (hq_low : 2 ^ (n - 1) ≤ q) (hq_high : q < 2 ^ n) :
    (ProbComp.eval (randomPrime n)).map (Option.map (Equiv.swap p q)) =
      ProbComp.eval (randomPrime n) := by
  have hinv : Function.Involutive (Option.map (Equiv.swap p q)) := fun x => by
    cases x with
    | none => rfl
    | some r => simp [Equiv.swap_apply_self]
  ext x
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := x.map (Equiv.swap p q)) (hinv x)
    fun y _ h => h ▸ (hinv y).symm]
  rcases x with _ | r
  · rfl
  · rw [Option.map_some]
    by_cases hrp : r = p
    · subst hrp
      rw [Equiv.swap_apply_left]
      exact (eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high).symm
    · by_cases hrq : r = q
      · subst hrq
        rw [Equiv.swap_apply_right]
        exact eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high
      · rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]

/-- **Exact `0`-error prime-output symmetry**: for any `n`-bit primes `p` and `q`, swapping
`some p` and `some q` yields `0` distinguishing advantage over arbitrary `{Within}`. -/
theorem indistinguishableWithin_randomPrimeSwapGame {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n)
    (hq_low : 2 ^ (n - 1) ≤ q) (hq_high : q < 2 ^ n)
    {Resource : Type*} (Within : ℕ → Resource → (Option ℕ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (fun D _ => randomPrimeIdGame D n)
      (fun D _ => randomPrimeSwapGame p q D n) Within (fun _ _ => 0) := by
  intro _ _ D _
  have hswap : randomPrimeSwapGame p q D n = randomPrimeIdGame D n := by
    have hmap := congrArg (fun μ : PMF (Option ℕ) => μ.bind fun out => ProbComp.eval (D out))
      (map_swap_eval_randomPrime hp hq hp_low hp_high hq_low hq_high)
    simpa only [randomPrimeSwapGame, randomPrimeIdGame, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def] using hmap
  change Game.advantage (randomPrimeIdGame D n) (randomPrimeSwapGame p q D n) ≤ 0
  rw [hswap, Game.advantage_self]

end PrimeUniformitySymmetry

section SmallBitwidthBoundaries

/-- At bitwidth `n = 1`, `primeCandidate 1` puts mass `1` on `1` (which is not prime). -/
private theorem eval_primeCandidate_one : ProbComp.eval (primeCandidate 1) = PMF.pure 1 := by
  simp only [primeCandidate, Nat.sub_self, BitString.eval_sampleList, BitString.uniformList_zero,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, List.nil_append]
  rfl

/-- At bitwidth `n = 1`, `nonPrimeRate 1 = 1` since `primeCandidate 1` only outputs `1`. -/
theorem nonPrimeRate_one : nonPrimeRate 1 = 1 := by
  rw [← ENNReal.coe_inj, coe_nonPrimeRate, eval_primeCandidate_one, PMF.toOuterMeasure_pure_apply]
  simp [Nat.not_prime_one]

/-- At bitwidth `n = 1`, Miller–Rabin rejects `1` with probability `1`. -/
private theorem eval_millerRabinRound_one :
    ProbComp.eval (millerRabinRound 1) = PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [millerRabinRound]
  simp [Complexity.MillerRabin.verifier]

private theorem eval_primeAttempt_one : ProbComp.eval (primeAttempt 1) = PMF.pure (1, false) := by
  have hrep : ProbComp.eval (OracleComp.replicate 1 (millerRabinRound 1)) = PMF.pure [false] := by
    simp only [OracleComp.replicate_succ, OracleComp.replicate_zero, ProbComp.eval_bind,
      eval_millerRabinRound_one, PMF.pure_bind]
    rfl
  simp only [primeAttempt, millerRabinTest, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_primeCandidate_one, hrep, PMF.pure_bind]
  rfl

/-- **Exact `n = 1` failure witness**: `randomPrime 1` returns `none` with probability `1`,
showing the `1 < n` hypothesis of `eval_randomPrime_none_le_inv_two_pow` is sharp. -/
theorem eval_randomPrime_one : ProbComp.eval (randomPrime 1) = PMF.pure none := by
  have hnone : ProbComp.eval (randomPrime 1) none = 1 := by
    have hretry :
        ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
            (primeAttempt 1) (3 * 1 ^ 2)) none = 1 := by
      rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_none, ← ProbComp.eval_eq_evalWith,
        eval_primeAttempt_one, PMF.toOuterMeasure_pure_apply]
      simp
    have hmap : ProbComp.eval (randomPrime 1) =
        (ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
          (primeAttempt 1) (3 * 1 ^ 2))).map fun found => found.map Prod.fst := by
      simp only [randomPrime, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [hmap]
    rw [Probability.PMF.map_apply_eq_of_unique (f := fun found => found.map Prod.fst)
      (a₀ := none) (b := none) _ rfl fun _ _ h => Option.map_eq_none_iff.mp h, hretry]
  have hsupp : (ProbComp.eval (randomPrime 1)).support = {none} :=
    (PMF.apply_eq_one_iff _ _).mp hnone
  ext x
  cases x with
  | none => simp [hnone]
  | some q =>
    have hns : some q ∉ (ProbComp.eval (randomPrime 1)).support := by rw [hsupp]; simp
    exact ((PMF.apply_eq_zero_iff _ _).2 hns).trans (by simp)

/-- At bitwidth `n = 1`, `genModulus 1` returns `none` with probability `1`. -/
theorem eval_genModulus_one : ProbComp.eval (genModulus 1) = PMF.pure none := by
  simp [genModulus, eval_randomPrime_one, ProbComp.eval_bind]

/-- At `n = 0`, `randomPrimeFailGame 0` succeeds with exact probability `1`. -/
theorem succProbability_randomPrimeFailGame_zero :
    Game.succProbability (randomPrimeFailGame 0) = 1 := by
  simp [randomPrimeFailGame, randomPrime, ProbComp.eval_pure, Game.succProbability]

/-- At `n = 1`, `randomPrimeFailGame 1` succeeds with exact probability `1`, witnessing sharpness
at `n = 1` of the `n ≠ 1` hypothesis in `succProbability_randomPrimeFailGame_le_inv_two_pow`. -/
theorem succProbability_randomPrimeFailGame_one :
    Game.succProbability (randomPrimeFailGame 1) = 1 := by
  simp [randomPrimeFailGame, eval_randomPrime_one, Game.succProbability]

/-- At `n = 1`, `genModulusInvalidGame 1` succeeds with exact probability `1`. -/
theorem succProbability_genModulusInvalidGame_one :
    Game.succProbability (genModulusInvalidGame 1) = 1 := by
  simp [genModulusInvalidGame, eval_genModulus_one, isValidGenModulusOut, Game.succProbability]

/-- At bitwidth `n = 2`, every candidate in `(primeCandidate 2).support` is prime (`2` or `3`),
so `nonPrimeRate 2 = 0`. -/
theorem nonPrimeRate_two : nonPrimeRate 2 = 0 := by
  have hzero : (ProbComp.eval (primeCandidate 2)).toOuterMeasure {p | ¬ p.Prime} = 0 :=
    Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp_supp hp_not => by
      have hbits := mem_support_primeCandidate (by norm_num) hp_supp
      have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl <;> exact hp_not (by decide)
  rw [nonPrimeRate, hzero, ENNReal.toNNReal_zero]

/-- At bitwidth `n = 2`, `randomPrime 2` fails with exact probability `0` and never emits a
composite number. -/
theorem eval_randomPrime_two_exact :
    ProbComp.eval (randomPrime 2) none = 0 ∧
    (ProbComp.eval (randomPrime 2)).toOuterMeasure
      {found | ∃ p, found = some p ∧ ¬ p.Prime} = 0 := by
  have hnone : ProbComp.eval (randomPrime 2) none = 0 := by
    have hle := eval_randomPrime_none_le 2
    have hrate : (ProbComp.eval (primeCandidate 2)).toOuterMeasure {p | ¬ p.Prime} = 0 := by
      rw [← coe_nonPrimeRate, nonPrimeRate_two, ENNReal.coe_zero]
    rw [hrate, zero_pow (by norm_num)] at hle
    exact le_antisymm hle zero_le
  refine ⟨hnone, Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun found hp_supp ⟨p, hp, hp_not⟩ => by
      subst hp
      have hbits := mem_support_randomPrime hp_supp
      have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl <;> exact hp_not (by decide)⟩

private theorem support_randomPrime_two {found : Option ℕ}
    (hsupp : found ∈ (ProbComp.eval (randomPrime 2)).support) :
    ∃ p, found = some p ∧ p.Prime ∧ 2 ^ (2 - 1) ≤ p ∧ p < 2 ^ 2 := by
  rcases found with _ | p
  · rw [PMF.mem_support_iff] at hsupp
    exact (hsupp eval_randomPrime_two_exact.1).elim
  · have hbits := mem_support_randomPrime hsupp
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl
    · exact ⟨2, rfl, by decide, hbits.1, hbits.2⟩
    · exact ⟨3, rfl, by decide, hbits.1, hbits.2⟩

/-- At `n = 2`, `randomPrimeFailGame 2` has exact probability `0`. -/
theorem succProbability_randomPrimeFailGame_two :
    Game.succProbability (randomPrimeFailGame 2) = 0 := by
  rw [← ENNReal.coe_inj, coe_succProbability_randomPrimeFailGame, eval_randomPrime_two_exact.1,
    ENNReal.coe_zero]

/-- At `n = 2`, `randomPrimeCompositeGame 2` has exact probability `0`. -/
theorem succProbability_randomPrimeCompositeGame_two :
    Game.succProbability (randomPrimeCompositeGame 2) = 0 := by
  rw [← ENNReal.coe_inj, coe_succProbability_randomPrimeCompositeGame,
    eval_randomPrime_two_exact.2, ENNReal.coe_zero]

/-- At `n = 2`, `genModulusInvalidGame 2` has exact probability `0`. -/
theorem succProbability_genModulusInvalidGame_two :
    Game.succProbability (genModulusInvalidGame 2) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [genModulusInvalidGame, genModulus] with ⟨_, ⟨first, hf, second, hs, rfl⟩, rfl⟩
  obtain ⟨p, rfl, hp, hp1, hp2⟩ := support_randomPrime_two hf
  obtain ⟨q, rfl, hq, hq1, hq2⟩ := support_randomPrime_two hs
  norm_num at hp1 hp2 hq1 hq2
  simp [isValidGenModulusOut, hp, hq]
  omega

/-- At bitwidth `n = 3`, candidates are uniform over `{4, 5, 6, 7}`, giving exact composite
candidate density `nonPrimeRate 3 = 2⁻¹`. -/
theorem nonPrimeRate_three : nonPrimeRate 3 = (2 : ℝ≥0)⁻¹ := by
  have hpc : (ProbComp.eval (primeCandidate 3)).toOuterMeasure {p | ¬ p.Prime} = 2⁻¹ := by
    have hset : {p : ℕ | ¬ p.Prime} ∩ (ProbComp.eval (primeCandidate 3)).support = {4, 6} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp_not, hp_supp⟩
        have hbits := mem_support_primeCandidate (by norm_num) hp_supp
        have hcases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hp_not (by decide)).elim
        · exact Or.inr rfl
        · exact (hp_not (by decide)).elim
      · rintro (rfl | rfl)
        · refine ⟨by decide, (PMF.mem_support_iff _ _).2 ?_⟩
          rw [eval_primeCandidate_apply (by norm_num) (by norm_num)]
          simp
        · refine ⟨by decide, (PMF.mem_support_iff _ _).2 ?_⟩
          rw [eval_primeCandidate_apply (by norm_num) (by norm_num)]
          simp
    rw [← PMF.toOuterMeasure_apply_inter_support, hset,
      show ({4, 6} : Set ℕ) = ↑({4, 6} : Finset ℕ) by simp,
      PMF.toOuterMeasure_apply_finset, Finset.sum_pair (by decide),
      eval_primeCandidate_apply (by norm_num) (by norm_num),
      eval_primeCandidate_apply (by norm_num) (by norm_num)]
    norm_num
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [nonPrimeRate, hpc, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

end SmallBitwidthBoundaries

end Cslib.Crypto
