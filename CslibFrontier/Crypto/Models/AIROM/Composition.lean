/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Through
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Adaptive Composition of a Universal Hash Family with a Uniform Outer Random Function

This module proves the generic adaptive `q`-query switching bound between composing a keyed hash
family `(seed : PMF Seed, hash : Seed -> M -> Mid)` with pairwise collision bound `ε`
(`Cslib.Probability.IsUniversalHash seed hash ε`) and an independent uniform outer random function
`fOut : Mid -> Tag`, versus a single uniform random function `rf : M -> Tag`:

```
Adv(fOut . hash s, rf) <= q.choose 2 * ε.
```

The lazy-coupling step reuses `Cslib.RandomOracle.closeTo_runWith_memoize_simulate_query`,
`Cslib.RandomOracle.memoize_cache_bounds_prob`, and
`Cslib.Probability.IsUniversalHash.toOuterMeasure_not_injOn_le`.

## Main results

* `Cslib.Crypto.AIROM.isTwoUniversal_uniformOracle_id`: a uniform random function `M → Mid` is
  two-universal (`IsTwoUniversal`).
* `Cslib.Crypto.AIROM.advantage_compose_le`: adaptive `q`-query switching bound
  `(q.choose 2 : ℝ) * ε` for any `IsUniversalHash seed hash ε` with `ε : ℝ≥0`.
* `Cslib.Crypto.AIROM.advantage_compose_twoUniversal_le`: specialization to `IsTwoUniversal`,
  giving `(q.choose 2 : ℝ) / |Mid|`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- A uniform random oracle `M → Mid` is two-universal under evaluation `id`. -/
public theorem isTwoUniversal_uniformOracle_id {M Mid : Type}
    [Fintype M] [DecidableEq M] [Fintype Mid] [Nonempty Mid] :
    IsTwoUniversal (uniformOracle M Mid) id :=
  fun _ _ hne => (Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eq_pair hne).le

/-- **Adaptive Composition Switching Bound.** Any `q`-query Boolean oracle program distinguishes
`fOut ∘ hash s` (with `s ← seed` and independent uniform `fOut : Mid → Tag`) from a single uniform
random function `rf : M → Tag` with advantage at most `q.choose 2 * ε` whenever
`IsUniversalHash seed hash ε`. -/
public theorem advantage_compose_le {Seed M Mid Tag : Type}
    [Fintype M] [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (seed : PMF Seed) (hash : Seed → M → Mid) {ε : ℝ≥0}
    (hh : IsUniversalHash seed hash ε) {q : ℕ}
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (hP : P.IsQueryBounded q) :
    (Game.advantage
      (seed.bind fun s =>
        (uniformOracle Mid Tag).bind fun fOut =>
          ProbComp.eval (P.run fun m => pure (fOut (hash s m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ) ≤
      (q.choose 2 : ℝ) * (ε : ℝ) := by
  let μ := ProbOracleComp.runWith (memoize fun _ : M => PMF.uniformOfFintype Tag) P []
  have hideal : ((uniformOracle M Tag).bind fun rf => ProbComp.eval (P.run fun m => pure (rf m))) =
      μ.map Prod.fst := by
    have hm := RandomOracle.interpret_prob_eq_memoize (fun _ : M => PMF.uniformOfFintype Tag) P
    rw [Probability.PMF.pi_uniformOfFintype, Probability.PMF.monad_bind_eq_bind] at hm
    simpa only [uniformOracle, ProbOracleComp.interpret_pure_eq_eval_run] using hm
  have hpw (s : Seed) :
      (Game.advantage
        ((uniformOracle Mid Tag).bind fun fOut =>
          ProbComp.eval (P.run fun m => pure (fOut (hash s m))))
        ((uniformOracle M Tag).bind fun rf =>
          ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
        μ.toOuterMeasure {x | RandomOracle.HasImageCollision (hash s) x.2} := by
    have hreal :
        ((uniformOracle Mid Tag).bind fun fOut =>
          ProbComp.eval (P.run fun m => pure (fOut (hash s m)))) =
        (ProbOracleComp.runWith (RandomOracle.answer fun _ : Mid => PMF.uniformOfFintype Tag)
          (ProbOracleComp.simulate (fun m => ProbOracleComp.query (hash s m)) P)
          (fun _ => none)).map Prod.fst := by
      have hl := RandomOracle.uniform_interpret_prob_eq_lazy (Response := fun _ : Mid => Tag)
        (ProbOracleComp.simulate (fun m => ProbOracleComp.query (hash s m)) P)
      rw [Probability.PMF.monad_bind_eq_bind] at hl
      simpa only [uniformOracle, ProbOracleComp.interpret_pure_eq_eval_run,
        ProbOracleComp.run_simulate, ProbOracleComp.run_query] using hl
    rw [hreal, hideal, Game.advantage_comm, ← Game.closeTo_iff_coe_advantage_le]
    exact RandomOracle.closeTo_runWith_memoize_simulate_query (hash s)
      (PMF.uniformOfFintype Tag) P
  have hbd : (Game.advantage
      (seed.bind fun s => (uniformOracle Mid Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (hash s m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤ (q.choose 2 : ℕ) * (ε : ℝ≥0∞) := by
    rw [← PMF.bind_const seed ((uniformOracle M Tag).bind _)]
    refine ((Game.coe_advantage_bind_le_tsum seed _ _).trans
      (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left (hpw s) zero_le)).trans ?_
    calc ∑' s, seed s * μ.toOuterMeasure {x | RandomOracle.HasImageCollision (hash s) x.2}
        = ∑' x, μ x * seed.toOuterMeasure {s | RandomOracle.HasImageCollision (hash s) x.2} := by
            simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            exact tsum_congr fun x => tsum_congr fun s => by
              by_cases h : RandomOracle.HasImageCollision (hash s) x.2 <;> simp [h, mul_comm]
      _ ≤ (q.choose 2 : ℕ) * (ε : ℝ≥0∞) := by
            refine Probability.PMF.tsum_mul_le_of_support μ fun x hx => ?_
            have hset : {s | RandomOracle.HasImageCollision (hash s) x.2} =
                {s | ¬ Set.InjOn (hash s) (x.2.map Prod.fst).toFinset} := by
              ext s
              simp only [Set.mem_ofPred_eq, RandomOracle.hasImageCollision_iff, Set.InjOn,
                Finset.mem_coe, List.mem_toFinset, not_forall]
              exact ⟨fun ⟨m, hm, m', hm', hne, heq⟩ => ⟨m, hm, m', hm', heq, hne⟩,
                fun ⟨m, hm, m', hm', heq, hne⟩ => ⟨m, hm, m', hm', hne, heq⟩⟩
            have hlen : (x.2.map Prod.fst).toFinset.card ≤ q := by
              have hcb := (RandomOracle.memoize_cache_bounds_prob
                (fun _ : M => PMF.uniformOfFintype Tag) P (fun _ => 0) q 0 hP
                (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) P) [] x.2 x.1 hx).1
              exact (List.toFinset_card_le _).trans (by simpa using hcb)
            rw [hset]
            exact (hh.toOuterMeasure_not_injOn_le _).trans
              (mul_le_mul_left (Nat.cast_le.mpr (Nat.choose_le_choose 2 hlen)) (ε : ℝ≥0∞))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) hbd

/-- **Two-Universal Composition Switching Bound.** Specialization of `advantage_compose_le` to
any two-universal family `IsTwoUniversal seed hash`, yielding `q.choose 2 / |Mid|`. -/
public theorem advantage_compose_twoUniversal_le {Seed M Mid Tag : Type}
    [Fintype M] [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Nonempty Mid]
    [Fintype Tag] [Nonempty Tag]
    (seed : PMF Seed) (hash : Seed → M → Mid)
    (hh : IsTwoUniversal seed hash) {q : ℕ}
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (hP : P.IsQueryBounded q) :
    (Game.advantage
      (seed.bind fun s =>
        (uniformOracle Mid Tag).bind fun fOut =>
          ProbComp.eval (P.run fun m => pure (fOut (hash s m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ) ≤
      (q.choose 2 : ℝ) / (Fintype.card Mid : ℝ) := by
  have hne : (Fintype.card Mid : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := advantage_compose_le seed hash (ε := (Fintype.card Mid : ℝ≥0)⁻¹)
    (by simpa only [ENNReal.coe_inv hne, ENNReal.coe_natCast] using hh) P hP
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, ← div_eq_mul_inv] using h

end Cslib.Crypto.AIROM
