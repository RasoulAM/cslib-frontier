/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Two-Point Oracle Planting and Latch Hit-Sum Bounds

Helper lemmas for `CslibFrontier.Crypto.Models.AIROM.SaltedGGM`: overwriting the two branch
coordinates `(a, false, u)` and `(a, true, u)` of a salted PRG oracle preserves `BitFixingOracle`
distributions when unfixed, differs from the original oracle by at most the sticky-latch hit
probability (`ProbOracleComp.identicalUntilBad_latchHandler`), and sums over `u : Seed` to at most
the program's query budget.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt Seed : Type}

/-- Overwrite `(a, false, u) |-> v0` and `(a, true, u) |-> v1` in oracle `H`. -/
@[expose] public def plant2 [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    Salt × Bool × Seed → Seed :=
  Function.update (Function.update H (a, false, u) v0) (a, true, u) v1

/-- `plant2` reads `v0` at `(a, false, u)`. -/
@[simp] public theorem plant2_false [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, false, u) = v0 := by
  simp [plant2]

/-- `plant2` reads `v1` at `(a, true, u)`. -/
@[simp] public theorem plant2_true [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, true, u) = v1 := by
  simp [plant2]

private theorem plant2_of_not_hit [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed)
    {q : Salt × Bool × Seed} (hq : ¬ (q.1 = a ∧ q.2.2 = u)) :
    plant2 a u H v0 v1 q = H q := by
  have h1 : q ≠ (a, true, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  have h0 : q ≠ (a, false, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  simp [plant2, Function.update_of_ne h1, Function.update_of_ne h0]

/-- Planting independent uniform values at unfixed `(a, false, u)` and `(a, true, u)` preserves
`O.toPMF`. -/
public theorem toPMF_bind_plant2
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {P : ℕ} (O : BitFixingOracle (Salt × Bool × Seed) Seed P) (a : Salt) (u : Seed)
    (h0 : (a, false, u) ∉ O.fixed) (h1 : (a, true, u) ∉ O.fixed) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
      (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1) = O.toPMF := by
  calc (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
          (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1)
      = ((O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).map fun v0 =>
          Function.update H (a, false, u) v0).bind fun H =>
            (PMF.uniformOfFintype Seed).map fun v1 => Function.update H (a, true, u) v1) := by
          simp only [plant2, pmf_norm, Function.comp_def]
    _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform h0, O.toPMF_bind_update_uniform h1]

private def badSeedQuery [DecidableEq Salt] [DecidableEq Seed] (a : Salt) (u : Seed)
    (q : Salt × Bool × Seed) (_ : Seed) : Bool :=
  decide (q.1 = a ∧ q.2.2 = u)

/-- Probability that `p` run against `H` ever queries `(a, _, u)`. -/
public noncomputable def latchHitProb [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) : ℝ :=
  ((runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u)) p
    false).toOuterMeasure {x | x.2 = true}).toReal

/-- Difference bound for `plant2` via `ProbOracleComp.identicalUntilBad_latchHandler`. -/
public theorem abs_prob_plant2_sub_le [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u v0 v1 : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    |Pr[p.run fun q => pure (plant2 a u H v0 v1 q)] - Pr[p.run fun q => pure (H q)]| ≤
      latchHitProb H a u p := by
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (plant2 a u H v0 v1 q)) (fun q => PMF.pure (H q)) (badSeedQuery a u)
    fun q _ hr => by
      have hnh : ¬ (q.1 = a ∧ q.2.2 = u) := by simpa [badSeedQuery] using hr
      rw [plant2_of_not_hit a u H v0 v1 hnh]
  have hdiff := hiub.abs_sub_le p false (fun x => PMF.pure x.1) true
  have hfst (K : Salt × Bool × Seed → Seed) :
      ((runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).bind fun x => PMF.pure x.1) = ProbComp.eval (p.run fun q => pure (K q)) := by
    rw [show ((runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).bind fun x => PMF.pure x.1) =
        (runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).map Prod.fst from rfl,
      runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [hfst, hfst, hiub.bad_eq p false] at hdiff
  exact hdiff

/-- Summing `latchHitProb H a u p` over all seeds `u : Seed` is bounded by `p`'s query count. -/
public theorem sum_latchHitProb_le [Fintype Seed] [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool} {n : ℕ}
    (hp : p.IsQueryBounded n) :
    ∑ u : Seed, latchHitProb H a u p ≤ (n : ℝ) := by
  let O : Salt × Bool × Seed → ProbComp Seed := fun q => pure (H q)
  let μ := ProbComp.eval (p.runLog O)
  let hitSeeds (z : Bool × List ((Salt × Bool × Seed) × Seed)) : Finset Seed :=
    (z.2.filterMap fun e => if e.1.1 = a then some e.1.2.2 else none).toFinset
  have hterm (u : Seed) :
      (runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u)) p
        false).toOuterMeasure {x | x.2 = true} =
        ∑' z, μ z * if u ∈ hitSeeds z then 1 else 0 := by
    have hlog := runWith_latchHandler_eq_eval_runLog O (badSeedQuery a u) p
    simp only [O, ProbComp.eval_pure] at hlog
    rw [hlog, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    have hiff : z ∈ (fun x : Bool × List ((Salt × Bool × Seed) × Seed) =>
        (x.1, x.2.any fun e => badSeedQuery a u e.1 e.2)) ⁻¹' {x | x.2 = true} ↔
        u ∈ hitSeeds z := by
      simp [hitSeeds, badSeedQuery, List.any_eq_true]
    by_cases hu : u ∈ hitSeeds z
    · rw [Set.indicator_of_mem (hiff.mpr hu), ite_eq_left hu, mul_one]
    · rw [Set.indicator_of_notMem (mt hiff.mp hu), ite_eq_right hu, mul_zero]
  have hsum_enn : ∑ u : Seed,
      (runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u)) p
        false).toOuterMeasure {x | x.2 = true} ≤ (n : ℝ≥0∞) := by
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    calc ∑' z, ∑ u : Seed, μ z * (if u ∈ hitSeeds z then (1 : ℝ≥0∞) else 0)
        = ∑' z, μ z * ((hitSeeds z).card : ℝ≥0∞) :=
          tsum_congr fun z => by
            rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              nsmul_eq_mul, mul_one]
      _ ≤ ∑' z, μ z * (n : ℝ≥0∞) :=
          tsum_le_tsum fun z => by
            by_cases hz : z ∈ μ.support
            · gcongr
              exact_mod_cast (List.toFinset_card_le _).trans
                ((List.length_filterMap_le _ _).trans (hp.length_runLog_le O z hz))
            · simp [(μ.apply_eq_zero_iff z).mpr hz]
      _ = (n : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hfin (u : Seed) :
      (runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u)) p
        false).toOuterMeasure {x | x.2 = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)
  simp_rw [latchHitProb]
  rw [← ENNReal.toReal_sum fun u _ => hfin u]
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) (by simpa using hsum_enn)

end Cslib.Crypto.AIROM.SaltedGGM
