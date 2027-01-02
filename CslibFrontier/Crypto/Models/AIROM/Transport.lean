/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Domain-Equivalence Transport and Pointwise Helpers for `BitFixingOracle`

This module provides generic infrastructure for transporting `BitFixingOracle` distributions and
`ProbOracleComp` oracle programs across a domain equivalence `e : D₁ ≃ D₂`, together with
pointwise mass and empty-oracle lemmas for `BitFixingOracle.toPMF`.

## Main definitions

* `Cslib.Crypto.AIROM.mapBitFixingOracle`: transport a `P`-bit-fixing oracle across `e : D₁ ≃ D₂`.
* `Cslib.Crypto.AIROM.reindexProg`: reindex external oracle queries of a `ProbOracleComp` along
  `e : D₁ ≃ D₂`.

## Main results

* `Cslib.Crypto.AIROM.toPMF_apply_eq`: pointwise real mass of `O.toPMF H` (no `[DecidableEq R]`).
* `Cslib.Crypto.AIROM.toPMF_emptyOracle`: any `BitFixingOracle` with `O.fixed = ∅` equals
  `uniformOracle`.
* `Cslib.Crypto.AIROM.toPMF_map_comp_equiv`: pulling back `(mapBitFixingOracle e O).toPMF` along
  `(· ∘ e)` recovers `O.toPMF`.
* `Cslib.Crypto.AIROM.isQueryBounded_reindexProg`, `Cslib.Crypto.AIROM.run_reindexProg`,
  `Cslib.Crypto.AIROM.evalAgainstOracle_reindex`: query-bound, execution, and `BF-ROM` evaluation
  transport for `reindexProg`.
* `Cslib.Crypto.AIROM.evalAgainstOracle_sample_bind`,
  `Cslib.Crypto.AIROM.evalAgainstOracle_sample_pair`: commute `evalAgainstOracle` past uniform
  samples.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Transport a `P`-bit-fixing oracle specification across a domain equivalence `e : D₁ ≃ D₂`. -/
@[expose] public def mapBitFixingOracle {D₁ D₂ R : Type} {P : ℕ} (e : D₁ ≃ D₂)
    (O : BitFixingOracle D₁ R P) : BitFixingOracle D₂ R P where
  fixed := O.fixed.map e.toEmbedding
  card_le := by simpa using O.card_le
  vals := O.vals ∘ e.symm

/-- Explicit pointwise probability mass of a `BitFixingOracle` distribution, derived from the
public `BitFixingOracle.mem_support_toPMF_iff` and `toPMF_cylinder_toReal` interface. -/
public theorem toPMF_apply_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    open scoped Classical in
    (O.toPMF H).toReal =
      if ∀ x ∈ O.fixed, H x = O.vals x then
        1 / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card)
      else 0 := by
  classical
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · rw [ite_eq_left hH]
    let J : Finset D := Finset.univ \ O.fixed
    have hdisj : Disjoint J O.fixed := disjoint_sdiff_self_left
    have hset : {H' : D → R | ∀ x ∈ J, H' x = H x} ∩ O.toPMF.support = {H} := by
      ext H'
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, O.mem_support_toPMF_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hJ, hF⟩ => funext fun x => ?_, fun h => by
        subst h
        exact ⟨fun _ _ => rfl, hH⟩⟩
      by_cases hx : x ∈ O.fixed
      · exact (hF x hx).trans (hH x hx).symm
      · exact hJ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hcyl := O.toPMF_cylinder_toReal hdisj H
    have hprob : Pr[O.toPMF, {H' | ∀ x ∈ J, H' x = H x}] = (O.toPMF H).toReal := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single H]
      · simp [J]
      · intro H' _ hne
        by_cases hmem : H' ∈ {H' : D → R | ∀ x ∈ J, H' x = H x}
        · have hnot : H' ∉ O.toPMF.support := fun hs =>
            hne (Set.mem_singleton_iff.mp (hset ▸ ⟨hmem, hs⟩))
          rw [ite_eq_left hmem, (O.toPMF.apply_eq_zero_iff H').mpr hnot, ENNReal.toReal_zero]
        · exact ite_eq_right hmem
      · intro h
        exact absurd (Finset.mem_univ H) h
    have hcard : J.card = Fintype.card D - O.fixed.card := by simp [J, Finset.card_sdiff]
    rw [← hprob, hcyl, hcard]
  · rw [ite_eq_right hH]
    have hnot : H ∉ O.toPMF.support := fun hs => hH ((O.mem_support_toPMF_iff H).mp hs)
    rw [(O.toPMF.apply_eq_zero_iff H).mpr hnot, ENNReal.toReal_zero]

/-- Any `BitFixingOracle` with no fixed coordinates coincides with `uniformOracle`. -/
public theorem toPMF_emptyOracle {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (h : O.fixed = ∅) :
    O.toPMF = uniformOracle D R := by
  ext H
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toPMF_apply_eq, h]
  simp [uniformOracle]

/-- Pulling back the transported bit-fixing oracle distribution along `(· ∘ e)` recovers
`O.toPMF`. -/
public theorem toPMF_map_comp_equiv {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P) :
    (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) = O.toPMF := by
  classical
  ext H
  refine ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mp ?_
  let pe : (D₂ → R) ≃ (D₁ → R) := Equiv.arrowCongr e.symm (Equiv.refl R)
  rw [show (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) =
      (mapBitFixingOracle e O).toPMF.map pe from rfl, PMF.map_apply, tsum_eq_single (pe.symm H)]
  · rw [ite_eq_left (pe.apply_symm_apply H).symm, toPMF_apply_eq, toPMF_apply_eq]
    have hiff : (∀ x ∈ (mapBitFixingOracle e O).fixed, pe.symm H x =
        (mapBitFixingOracle e O).vals x) ↔ ∀ x ∈ O.fixed, H x = O.vals x := by
      simp only [mapBitFixingOracle, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply, pe, Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.arrowCongr_apply, Equiv.refl_apply]
      exact ⟨fun h x hx => by simpa using h (e x) ⟨x, hx, rfl⟩,
        fun h _ ⟨x, hx, heq⟩ => by simpa [← heq] using h x hx⟩
    have hcard : Fintype.card D₂ - (mapBitFixingOracle e O).fixed.card =
        Fintype.card D₁ - O.fixed.card := by
      simp [mapBitFixingOracle, Fintype.card_congr e]
    simp only [hiff, hcard]
  · intro H' hne
    exact ite_eq_right fun h => hne (pe.injective (h.symm.trans (pe.apply_symm_apply H).symm))

/-- Reindex external oracle queries of a `ProbOracleComp` along a domain equivalence `e`. -/
@[expose] public def reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    (p : ProbOracleComp (fun _ : D₁ => R) α) : ProbOracleComp (fun _ : D₂ => R) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (e q)) p

/-- Reindexing external oracle queries along a domain equivalence preserves query bounds. -/
public theorem isQueryBounded_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    {p : ProbOracleComp (fun _ : D₁ => R) α} {n : ℕ} (hp : p.IsQueryBounded n) :
    (reindexProg e p).IsQueryBounded n :=
  hp.simulate fun q => IsQueryBounded.query (e q)

/-- Running a reindexed program against an oracle `O` agrees with running the original against
`O ∘ e`. -/
public theorem run_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    (O : D₂ → ProbComp R) (p : ProbOracleComp (fun _ : D₁ => R) α) :
    (reindexProg e p).run O = p.run (fun q => O (e q)) := by
  simp [reindexProg]

/-- Evaluating a program against `O.toPMF` equals evaluating the reindexed program against the
transported bit-fixing oracle. -/
public theorem evalAgainstOracle_reindex {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P)
    (p : ProbOracleComp (fun _ : D₁ => R) Bool) :
    evalAgainstOracle O.toPMF p =
      evalAgainstOracle (mapBitFixingOracle e O).toPMF (reindexProg e p) := by
  rw [evalAgainstOracle, ← toPMF_map_comp_equiv e O, PMF.bind_map]
  exact congrArg ((mapBitFixingOracle e O).toPMF.bind ·)
    (funext fun H' => congrArg ProbComp.eval (run_reindexProg e (fun x => pure (H' x)) p).symm)

/-- Evaluating a `ProbOracleComp.sample` followed by `f` against an oracle distribution `μ`
commutes with sampling from `PMF.uniformOfFintype`. -/
public theorem evalAgainstOracle_sample_bind {D R α : Type} [Fintype α] [Nonempty α]
    (μ : PMF (D → R)) (f : α → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ α) >>= f) =
      (PMF.uniformOfFintype α).bind fun a => evalAgainstOracle μ (f a) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm ..

/-- Evaluating two independent `ProbOracleComp.sample` calls followed by `f` against `μ` collapses
to a single uniform draw from `α × β`. -/
public theorem evalAgainstOracle_sample_pair {D R α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (μ : PMF (D → R))
    (f : α → β → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle μ
        (ProbOracleComp.sample ($ᵗ α) >>= fun a => ProbOracleComp.sample ($ᵗ β) >>= f a) =
      (PMF.uniformOfFintype (α × β)).bind fun (a, b) => evalAgainstOracle μ (f a b) := by
  simp only [evalAgainstOracle_sample_bind]
  exact Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _)
    fun (a, b) => evalAgainstOracle μ (f a b)

end Cslib.Crypto.AIROM
