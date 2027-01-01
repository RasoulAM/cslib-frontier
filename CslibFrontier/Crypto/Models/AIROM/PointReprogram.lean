/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared Point-Reprogramming and Fixed-Coordinate Splitting Helpers for `BF-ROM`

This module extracts generic `BitFixingOracle` proof primitives shared across salted `BF-ROM`
reductions (`SaltedPKE`, `SaltedKEM`, `SaltedOAEP`):

* `Cslib.Crypto.AIROM.badFixedMassEmb_le`: bad-fixed coordinate mass bound `P / (|Salt| * |X|)` for
  any injective embedding `(a, x) ↦ emb a pk x` into `O.fixed`.
* `Cslib.Crypto.AIROM.bfrom_avg_salt_pk_split_fixed`: average-over-`(Salt, PK, X)` splitting bound
  charging `P / (|Salt| * |X|)` on fixed coordinates and `c * Pr[avg hit]` on unfixed coordinates.
* `Cslib.Crypto.AIROM.advantage_run_pointUpdate_le`: single-point `Function.update` oracle
  reprogramming bound via `identicalUntilBad_latchHandler`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Bad-fixed coordinate mass bound `P / (|Salt| * |X|)` for any injective embedding
`(a, x) ↦ emb a pk x` into `O.fixed`. -/
public theorem badFixedMassEmb_le {Salt PK D Out X : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq D]
    {P : ℕ} (O : BitFixingOracle D Out P)
    (pkGen : ProbComp PK) (emb : Salt → PK → X → D)
    (hinj : ∀ pk, Function.Injective fun p : Salt × X => emb p.1 pk p.2) :
    Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype X).bind fun x =>
        PMF.pure (decide (emb a pk x ∈ O.fixed))) ≤
      (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card X : ℝ≥0)) := by
  classical
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS0' : (Fintype.card Salt : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX0' : (Fintype.card X : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have henn : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype X).bind fun x => PMF.pure (decide (emb a pk x ∈ O.fixed))) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)) := by
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun pk _ => ?_
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
    have hcard : ∑ a : Salt, ∑ x : X, PMF.pure (decide (emb a pk x ∈ O.fixed)) true ≤
        (P : ℝ≥0∞) := by
      rw [← Fintype.sum_prod_type']
      let s : Finset (Salt × X) := Finset.univ.filter fun p => emb p.1 pk p.2 ∈ O.fixed
      have heq : ∑ p : Salt × X, PMF.pure (decide (emb p.1 pk p.2 ∈ O.fixed)) true =
          (s.card : ℝ≥0∞) := by
        simp only [s, PMF.pure_apply, Bool.true_eq, decide_eq_true_eq, Finset.sum_boole]
      rw [heq]
      have hsub : s.image (fun p => emb p.1 pk p.2) ⊆ O.fixed := fun d hd => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        exact (Finset.mem_filter.mp hp).2
      exact Nat.cast_le.mpr <| by
        rw [← Finset.card_image_of_injective s (hinj pk)]
        exact (Finset.card_le_card hsub).trans O.card_le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard zero_le) zero_le).trans_eq ?_
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (mul_ne_zero hS0' hX0'), ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact henn

/-- Average-over-`(Salt, PK, X)` splitting bound for `BitFixingOracle` along an injective
embedding `emb : Salt → PK → X → D`: charges `P / (|Salt| * |X|)` for `emb a pk x ∈ O.fixed` and
`c * Pr[avg hit]` on unfixed points. -/
public theorem bfrom_avg_salt_pk_split_fixed {Salt PK X D Out : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    {P : ℕ} (O : BitFixingOracle D Out P)
    (pkGen : ProbComp PK) (emb : Salt → PK → X → D)
    (hinj : ∀ pk, Function.Injective fun p : Salt × X => emb p.1 pk p.2)
    (g₁ g₂ hit : Salt → PK → X → Game) (c : ℝ≥0)
    (hfree : ∀ a pk x, emb a pk x ∉ O.fixed →
      Game.advantage (g₁ a pk x) (g₂ a pk x) ≤ c * Game.succProbability (hit a pk x)) :
    let avg (h : Salt → PK → X → Game) : Game :=
      (PMF.uniformOfFintype Salt).bind fun a =>
        (ProbComp.eval pkGen).bind fun pk =>
          (PMF.uniformOfFintype X).bind fun x => h a pk x
    (Game.advantage (avg g₁) (avg g₂) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (c : ℝ) * (Game.succProbability (avg hit) : ℝ) := by
  intro avg
  classical
  have hS0 : (Fintype.card Salt : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX0 : (Fintype.card X : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
    (PMF.uniformOfFintype X).bind fun x => PMF.pure (a, pk, x)
  have havg (h : Salt → PK → X → Game) :
      avg h = μ.bind fun ⟨a, pk, x⟩ => h a pk x := by
    simp only [avg, μ, PMF.bind_bind, PMF.pure_bind]
  have hpt (a : Salt) (pk : PK) (x : X) :
      (Game.advantage (g₁ a pk x) (g₂ a pk x) : ℝ≥0∞) ≤
        PMF.pure (decide (emb a pk x ∈ O.fixed)) true + (c : ℝ≥0∞) * hit a pk x true := by
    by_cases hp : emb a pk x ∈ O.fixed
    · simp only [hp, decide_true, PMF.pure_apply_self]
      exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simp only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      have hfree' := ENNReal.coe_le_coe.mpr (hfree a pk x hp)
      rwa [ENNReal.coe_mul, Game.coe_succProbability_ennreal] at hfree'
  let badG : Game := μ.bind fun ⟨a, pk, x⟩ => PMF.pure (decide (emb a pk x ∈ O.fixed))
  have hbd : (Game.advantage (avg g₁) (avg g₂) : ℝ≥0∞) ≤
      badG true + (c : ℝ≥0∞) * avg hit true := by
    rw [havg g₁, havg g₂, havg hit]
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
    refine (tsum_le_tsum (g := fun ⟨a, pk, x⟩ =>
        μ (a, pk, x) * PMF.pure (decide (emb a pk x ∈ O.fixed)) true +
          μ (a, pk, x) * ((c : ℝ≥0∞) * hit a pk x true)) fun ⟨a, pk, x⟩ =>
      (mul_le_mul_of_nonneg_left (hpt a pk x) zero_le).trans_eq (mul_add ..)).trans ?_
    rw [tsum_add, ← PMF.bind_apply]
    refine add_le_add le_rfl ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun _ => (mul_left_comm ..).le
  have hbad : badG true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)) := by
    have hm := ENNReal.coe_le_coe.mpr (badFixedMassEmb_le O pkGen emb hinj)
    rw [Game.coe_succProbability_ennreal, ENNReal.coe_div (mul_ne_zero hS0 hX0), ENNReal.coe_mul,
      ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast] at hm
    simpa only [badG, μ, PMF.bind_bind, PMF.pure_bind] using hm
  have hbd' : (Game.advantage (avg g₁) (avg g₂) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card X) + (c : ℝ≥0∞) * avg hit true :=
    hbd.trans (add_le_add hbad le_rfl)
  have hd : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card X) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (mul_ne_zero (ENNReal.coe_ne_zero.mpr hS0) (ENNReal.coe_ne_zero.mpr hX0))
  have hc' : (c : ℝ≥0∞) * avg hit true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd, hc'⟩) hbd'
  rw [ENNReal.toReal_add hd hc', ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  simpa only [ENNReal.coe_toReal, Game.coe_succProbability] using hr

/-- Single-point oracle reprogramming bound: changing `H₀` at `q₀` to `v₀` via `Function.update`
changes the output distribution of `prog` by at most the probability that `prog` queries `q₀`
against `H₀`. -/
public theorem advantage_run_pointUpdate_le {D Out : Type} [DecidableEq D]
    (prog : ProbOracleComp (fun _ : D => Out) Bool)
    (H₀ : D → Out) (q₀ : D) (v₀ : Out) :
    Game.advantage
      (ProbComp.eval (prog.run fun q => pure (Function.update H₀ q₀ v₀ q)))
      (ProbComp.eval (prog.run fun q => pure (H₀ q))) ≤
      Game.succProbability ((ProbComp.eval (prog.runLog fun q => pure (H₀ q))).map
        fun z => z.2.any fun p => decide (p.1 = q₀)) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  let bad : D → Out → Bool := fun q _ => decide (q = q₀)
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun q => PMF.pure (H₀ q))
    (fun q => PMF.pure (Function.update H₀ q₀ v₀ q)) bad fun q _ hq => by
      have hne : q ≠ q₀ := fun h => by simp [bad, h] at hq
      simp [hne]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun q => PMF.pure (H₀ q)) = fun q => ProbComp.eval (pure (H₀ q)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun q => pure (H₀ q)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

end Cslib.Crypto.AIROM
