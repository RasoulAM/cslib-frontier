/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salt-Freshness Reduction for Salted `BF-ROM` Experiments

This module proves a generic reduction for every experiment over an oracle `Salt x E -> R` of the
form "sample a uniform salt `a`, then run a salt-indexed body `body a`". Against a `P`-bit-fixing
oracle `O`, at most `P` salts carry a fixed coordinate; for every other salt `a`, the oracle `O`
is already *salt-fresh at `a`* (no fixed coordinate has salt `a`). Hence the `BF-ROM` success
probability (resp. distinguishing advantage) exceeds the worst salt-fresh success probability
(resp. advantage) by at most `P / |Salt|`.

The salt-fresh bound is the natural interface to ordinary random-oracle security arguments: when
every query of the honest parties in `body a` carries the salt `a`, the fixed coordinates of a
salt-fresh oracle are disjoint from every such query, and all those queries are answered by
independent uniform values.

## Main definitions

* `Cslib.Crypto.AIROM.SaltFreshSearchBound`: every salt-fresh `P`-bit-fixing oracle yields success
  probability at most `eps` for the body at the fresh salt.
* `Cslib.Crypto.AIROM.SaltFreshDistBound`: every salt-fresh `P`-bit-fixing oracle yields
  distinguishing advantage at most `eps` between two bodies at the fresh salt.

## Main results

* `Cslib.Crypto.AIROM.bfrom_salted_search_le`: `Pr[O, salted body] <= P / |Salt| + eps`.
* `Cslib.Crypto.AIROM.bfrom_salted_dist_le`: `Adv[O, salted bodies] <= P / |Salt| + eps`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SaltFresh

variable {Salt E R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R]

/-- Salt-fresh `BF-ROM` search bound: every `P`-bit-fixing oracle with no fixed coordinate at salt
`a` gives `body a` success probability at most `eps`. -/
@[expose] public def SaltFreshSearchBound (P : ℕ)
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) (ε : ℝ) : Prop :=
  ∀ (O : BitFixingOracle (Salt × E) R P) (a : Salt), (∀ d ∈ O.fixed, d.1 ≠ a) →
    Pr[evalAgainstOracle O.toPMF (body a)] ≤ ε

/-- Salt-fresh `BF-ROM` distinguishing bound: every `P`-bit-fixing oracle with no fixed coordinate
at salt `a` gives `body0 a` and `body1 a` distinguishing advantage at most `eps`. -/
@[expose] public def SaltFreshDistBound (P : ℕ)
    (body₀ body₁ : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) (ε : ℝ) : Prop :=
  ∀ (O : BitFixingOracle (Salt × E) R P) (a : Salt), (∀ d ∈ O.fixed, d.1 ≠ a) →
    |Pr[evalAgainstOracle O.toPMF (body₀ a)] - Pr[evalAgainstOracle O.toPMF (body₁ a)]| ≤ ε

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
/-- A uniform salt draw commutes with the oracle draw. -/
private theorem evalAgainstOracle_sample_bind (μ : PMF (Salt × E → R))
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) :
    evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ Salt) >>= body) =
      (PMF.uniformOfFintype Salt).bind fun a => evalAgainstOracle μ (body a) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm _ _ _

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
private theorem prob_sample_bind (μ : PMF (Salt × E → R))
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) :
    Pr[evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ Salt) >>= body)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle μ (body a)] := by
  rw [evalAgainstOracle_sample_bind, Probability.PMF.bind_apply_toReal,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

/-- Drop the fixed coordinates at salt `a`. -/
private def dropSalt {P : ℕ} (O : BitFixingOracle (Salt × E) R P) (a : Salt) :
    BitFixingOracle (Salt × E) R P :=
  ⟨O.fixed.filter fun d => d.1 ≠ a, (Finset.card_filter_le _ _).trans O.card_le, O.vals⟩

omit [Fintype Salt] [Nonempty Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
private theorem dropSalt_fresh {P : ℕ} (O : BitFixingOracle (Salt × E) R P) (a : Salt) :
    ∀ d ∈ (dropSalt O a).fixed, d.1 ≠ a := fun _ hd => (Finset.mem_filter.mp hd).2

omit [Fintype Salt] [Nonempty Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
private theorem dropSalt_eq {P : ℕ} (O : BitFixingOracle (Salt × E) R P) {a : Salt}
    (ha : a ∉ O.fixed.image Prod.fst) : dropSalt O a = O := by
  have hf : O.fixed.filter (fun d => d.1 ≠ a) = O.fixed :=
    Finset.filter_true_of_mem fun d hd hda => ha (Finset.mem_image.mpr ⟨d, hd, hda⟩)
  cases O
  simp only [dropSalt, BitFixingOracle.mk.injEq, and_true]
  exact hf

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
/-- Averaging core: salts outside a `P`-element bad set contribute at most `eps`, the others at most
`1`. -/
private theorem avg_le_of_bad {P : ℕ} (bad : Finset Salt) (hbad : bad.card ≤ P) (f : Salt → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hf1 : ∀ a, f a ≤ 1) (hf : ∀ a, a ∉ bad → f a ≤ ε) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, f a ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  classical
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hpt (a : Salt) : f a ≤ (if a ∈ bad then (1 : ℝ) else 0) + ε := by
    by_cases ha : a ∈ bad
    · simpa [ha] using (hf1 a).trans (le_add_of_nonneg_right hε)
    · simpa [ha] using hf a ha
  have hsum : ∑ a : Salt, f a ≤ (bad.card : ℝ) + (Fintype.card Salt : ℝ) * ε := by
    refine (Finset.sum_le_sum fun a _ => hpt a).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hP : (bad.card : ℝ) ≤ P := by exact_mod_cast hbad
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, f a
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ((bad.card : ℝ) + (Fintype.card Salt : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (bad.card : ℝ) / (Fintype.card Salt : ℝ) + ε := by field_simp
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by gcongr

omit [Fintype Salt] [Nonempty Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
private theorem card_image_fst_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P) :
    (O.fixed.image Prod.fst).card ≤ P :=
  Finset.card_image_le.trans O.card_le

/-- **Salted `BF-ROM` search reduction.** If every salt-fresh `P`-bit-fixing oracle gives success
probability at most `eps`, then every `P`-bit-fixing oracle gives the salted experiment success
probability at most `P / |Salt| + eps`. -/
public theorem bfrom_salted_search_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) {ε : ℝ}
    (hfresh : SaltFreshSearchBound P body ε) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  obtain ⟨a₀⟩ := ‹Nonempty Salt›
  let O₀ : BitFixingOracle (Salt × E) R P := ⟨∅, Nat.zero_le P, O.vals⟩
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans (hfresh O₀ a₀ fun d hd => absurd hd (by simp [O₀]))
  rw [prob_sample_bind]
  refine avg_le_of_bad _ (card_image_fst_le O) _ hε
    (fun a => Probability.PMF.toReal_apply_le_one _ _) fun a ha => ?_
  have h := hfresh (dropSalt O a) a (dropSalt_fresh O a)
  rwa [dropSalt_eq O ha] at h

/-- **Salted `BF-ROM` distinguishing reduction.** If every salt-fresh `P`-bit-fixing oracle gives
distinguishing advantage at most `eps`, then every `P`-bit-fixing oracle gives the salted
experiments distinguishing advantage at most `P / |Salt| + eps`. -/
public theorem bfrom_salted_dist_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body₀ body₁ : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) {ε : ℝ}
    (hfresh : SaltFreshDistBound P body₀ body₁ ε) :
    (Game.advantage (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₀))
      (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₁)) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  obtain ⟨a₀⟩ := ‹Nonempty Salt›
  let O₀ : BitFixingOracle (Salt × E) R P := ⟨∅, Nat.zero_le P, O.vals⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hfresh O₀ a₀ fun d hd => absurd hd (by simp [O₀]))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, prob_sample_bind,
    prob_sample_bind, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Salt)))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine avg_le_of_bad _ (card_image_fst_le O) _ hε (fun a => ?_) fun a ha => ?_
  · have h0 := Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF (body₀ a)) true
    have h1 := Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF (body₁ a)) true
    have n0 : 0 ≤ Pr[evalAgainstOracle O.toPMF (body₀ a)] := ENNReal.toReal_nonneg
    have n1 : 0 ≤ Pr[evalAgainstOracle O.toPMF (body₁ a)] := ENNReal.toReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have h := hfresh (dropSalt O a) a (dropSalt_fresh O a)
    rwa [dropSalt_eq O ha] at h

end SaltFresh

end Cslib.Crypto.AIROM
