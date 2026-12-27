/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Topology.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Simplex

/-!
# Maximum entropy under marginal constraints is stable

Let `P` have the largest entropy among the distributions supported on a set `S` with the three
marginals of `P` along maps `f₁`, `f₂`, `f₃`. For every `δ > 0` there is `θ > 0` such that every
distribution supported on `S` whose marginals are `θ`-close to those of `P` at every point has
entropy at most `H(P) + δ`
(`Cslib.Probability.PMF.exists_entropy_le_of_marginals_close`). This is upper semicontinuity of
the maximum entropy under linear constraints; the proof uses compactness of the standard simplex
(`Convexity.StdSimplex.compactSpace`) and continuity of the entropy and of the marginals.

The same continuity gives the convergence of the marginals and of their entropies along a
pointwise convergent sequence of distributions (`Cslib.Probability.PMF.tendsto_map_apply_toReal`,
`Cslib.Probability.PMF.tendsto_entropy_map`).

In the laser method ([Le Gall][LeGall2014], arXiv:1401.7714v1, end of §3, where
`Γ_S(P) = max_Q H(Q) − H(P)` over the `Q` compatible with `P`), the hypothesis is `Γ_S(P) = 0`,
and this file shows that it survives the approximation of `P` by types.

## Main results

* `Cslib.Probability.PMF.exists_entropy_le_of_marginals_close`
* `Cslib.Probability.PMF.tendsto_map_apply_toReal`
* `Cslib.Probability.PMF.tendsto_entropy_map`

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Definition 3.3 and the definition of `Γ_S(P)` after it
-/

public section

namespace Cslib.Probability.PMF

open Convexity Filter

section Aux

variable {Ω : Type*} [Fintype Ω]

/-- The entropy of a real weight vector, in bits. -/
private noncomputable def vecEntropy (q : Ω → ℝ) : ℝ := (∑ ω, Real.negMulLog (q ω)) / Real.log 2

/-- The marginal of a real weight vector along `f`. -/
private def vecMarg {Ω' : Type*} [DecidableEq Ω'] (f : Ω → Ω') (q : Ω → ℝ) (a : Ω') : ℝ :=
  ∑ ω, if a = f ω then q ω else 0

private theorem continuous_vecEntropy : Continuous (vecEntropy (Ω := Ω)) :=
  (continuous_finsetSum _ fun ω _ =>
    Real.continuous_negMulLog.comp (continuous_apply ω)).div_const _

private theorem continuous_vecMarg {Ω' : Type*} [DecidableEq Ω'] (f : Ω → Ω') :
    Continuous (vecMarg f) :=
  continuous_pi fun _ => continuous_finsetSum _ fun ω _ => by
    split_ifs
    · exact continuous_apply ω
    · exact continuous_const

/-- The weights of a distribution, as a real vector. -/
private noncomputable def toVec (Q : PMF Ω) : Ω → ℝ := fun ω => (Q ω).toReal

private theorem vecEntropy_toVec (Q : PMF Ω) : vecEntropy (toVec Q) = entropy Q := by
  rw [entropy_eq_sum]
  rfl

private theorem vecMarg_toVec {Ω' : Type*} [DecidableEq Ω'] (f : Ω → Ω') (Q : PMF Ω) (a : Ω') :
    vecMarg f (toVec Q) a = ((Q.map f) a).toReal := by
  rw [map_apply_toReal]
  rfl

private theorem map_eq_of_vecMarg_eq {Ω' : Type*} [DecidableEq Ω'] (f : Ω → Ω') {Q P : PMF Ω}
    {q : Ω → ℝ} (hQ : toVec Q = q) (hf : vecMarg f q = vecMarg f (toVec P)) :
    Q.map f = P.map f := by
  ext a
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (P.map f) a), ← vecMarg_toVec, ← vecMarg_toVec,
    hQ, hf]

/-- The weight vectors of distributions supported on `S` with entropy at least `h`. -/
private def highSet (S : Set Ω) (h : ℝ) : Set (Ω → ℝ) :=
  Set.range (fun t => t.weights : StdSimplex ℝ Ω → Ω → ℝ) ∩
    {q | (∀ ω, ω ∉ S → q ω = 0) ∧ h ≤ vecEntropy q}

private theorem isCompact_highSet (S : Set Ω) (h : ℝ) : IsCompact (highSet S h) := by
  refine (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ Ω).continuous).inter_right
    ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun ω => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply ω) continuous_const).inter
    (isClosed_le continuous_const continuous_vecEntropy)

private theorem toVec_mem_highSet {S : Set Ω} {h : ℝ} {Q : PMF Ω} (hQ : ∀ ω, Q ω ≠ 0 → ω ∈ S)
    (hH : h ≤ entropy Q) : toVec Q ∈ highSet S h := by
  refine ⟨⟨toStdSimplex Q, funext fun ω => weights_toStdSimplex Q ω⟩, fun ω hω => ?_, ?_⟩
  · by_contra h
    exact hω (hQ ω fun h' => h (by simp [toVec, h']))
  · rwa [vecEntropy_toVec]

private theorem exists_pmf_of_mem_highSet {S : Set Ω} {h : ℝ} {q : Ω → ℝ}
    (hq : q ∈ highSet S h) :
    ∃ Q : PMF Ω, toVec Q = q ∧ (∀ ω, Q ω ≠ 0 → ω ∈ S) ∧ h ≤ entropy Q := by
  obtain ⟨⟨t, rfl⟩, hS, hH⟩ := hq
  dsimp only at hS hH
  have hQ : toVec (ofStdSimplex t) = fun ω => t.weights ω :=
    funext fun ω => toReal_ofStdSimplex t ω
  refine ⟨ofStdSimplex t, hQ, fun ω hω => ?_, hH.trans_eq (by rw [← vecEntropy_toVec, hQ])⟩
  by_contra h
  exact hω (by rw [ofStdSimplex_apply, hS ω h, ENNReal.ofReal_zero])

end Aux

/-- `exists_entropy_le_of_marginals_close` for finite types of marginal values. -/
private theorem exists_entropy_le_of_marginals_close_of_finite {Ω Ω₁ Ω₂ Ω₃ : Type*} [Finite Ω]
    [Finite Ω₁] [Finite Ω₂] [Finite Ω₃] (f₁ : Ω → Ω₁) (f₂ : Ω → Ω₂) (f₃ : Ω → Ω₃) (S : Set Ω)
    (P : PMF Ω)
    (hΓ : ∀ Q : PMF Ω, (∀ ω, Q ω ≠ 0 → ω ∈ S) → Q.map f₁ = P.map f₁ → Q.map f₂ = P.map f₂ →
      Q.map f₃ = P.map f₃ → entropy Q ≤ entropy P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ Q : PMF Ω, (∀ ω, Q ω ≠ 0 → ω ∈ S) →
      (∀ a, |((Q.map f₁) a).toReal - ((P.map f₁) a).toReal| < θ) →
      (∀ a, |((Q.map f₂) a).toReal - ((P.map f₂) a).toReal| < θ) →
      (∀ a, |((Q.map f₃) a).toReal - ((P.map f₃) a).toReal| < θ) →
      entropy Q ≤ entropy P + δ := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω₁
  have := Fintype.ofFinite Ω₂
  have := Fintype.ofFinite Ω₃
  let m : (Ω → ℝ) → (Ω₁ → ℝ) × (Ω₂ → ℝ) × (Ω₃ → ℝ) := fun q =>
    (vecMarg f₁ q, vecMarg f₂ q, vecMarg f₃ q)
  have hm : Continuous m :=
    (continuous_vecMarg f₁).prodMk ((continuous_vecMarg f₂).prodMk (continuous_vecMarg f₃))
  let g : (Ω → ℝ) → ℝ := fun q => dist (m q) (m (toVec P))
  have hg : Continuous g := hm.dist continuous_const
  rcases (highSet S (entropy P + δ)).eq_empty_or_nonempty with hK | hK
  · refine ⟨1, one_pos, fun Q hQ _ _ _ => ?_⟩
    by_contra hH
    have := toVec_mem_highSet hQ (lt_of_not_ge hH).le
    rw [hK] at this
    exact this
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_highSet S _).exists_isMinOn hK hg.continuousOn
  -- The minimum distance is positive, by the zero-penalty hypothesis.
  have hpos : 0 < g q₀ := by
    refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
    have hmq : m q₀ = m (toVec P) := dist_eq_zero.mp h0.symm
    obtain ⟨Q₀, hQ₀, hS, hH⟩ := exists_pmf_of_mem_highSet hq₀
    have hle := hΓ Q₀ hS (map_eq_of_vecMarg_eq f₁ hQ₀ (congrArg Prod.fst hmq))
      (map_eq_of_vecMarg_eq f₂ hQ₀ (congrArg (Prod.fst ∘ Prod.snd) hmq))
      (map_eq_of_vecMarg_eq f₃ hQ₀ (congrArg (Prod.snd ∘ Prod.snd) hmq))
    linarith
  refine ⟨g q₀, hpos, fun Q hQ h₁ h₂ h₃ => ?_⟩
  by_contra hH
  have hge : g q₀ ≤ g (toVec Q) := hmin (toVec_mem_highSet hQ (lt_of_not_ge hH).le)
  have hlt : g (toVec Q) < g q₀ := by
    simp only [g, m, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩ <;> refine (dist_pi_lt_iff hpos).mpr fun a => ?_ <;>
      rw [Real.dist_eq, vecMarg_toVec, vecMarg_toVec]
    · exact h₁ a
    · exact h₂ a
    · exact h₃ a
  linarith

private theorem map_rangeFactorization {Ω β : Type*} (f : Ω → β) (Q : PMF Ω) :
    Q.map f = (Q.map (Set.rangeFactorization f)).map Subtype.val := by
  rw [PMF.map_comp]
  rfl

private theorem map_rangeFactorization_apply {Ω β : Type*} (f : Ω → β) (Q : PMF Ω)
    (a : Set.range f) : (Q.map (Set.rangeFactorization f)) a = (Q.map f) a := by
  rw [map_rangeFactorization f Q, map_apply_of_injective _ Subtype.val_injective]

/-- **Stability of the zero-penalty condition**: if `P` has the largest entropy among the
distributions supported on `S` with the three marginals of `P` along `f₁`, `f₂`, `f₃`, then for
every `δ > 0` there is `θ > 0` such that every distribution `Q` supported on `S` whose marginals
are within `θ` of those of `P` at every point has `H(Q) ≤ H(P) + δ`. -/
theorem exists_entropy_le_of_marginals_close {Ω Ω₁ Ω₂ Ω₃ : Type*} [Finite Ω] (f₁ : Ω → Ω₁)
    (f₂ : Ω → Ω₂) (f₃ : Ω → Ω₃) (S : Set Ω) (P : PMF Ω)
    (hΓ : ∀ Q : PMF Ω, (∀ ω, Q ω ≠ 0 → ω ∈ S) → Q.map f₁ = P.map f₁ → Q.map f₂ = P.map f₂ →
      Q.map f₃ = P.map f₃ → entropy Q ≤ entropy P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ Q : PMF Ω, (∀ ω, Q ω ≠ 0 → ω ∈ S) →
      (∀ a, |((Q.map f₁) a).toReal - ((P.map f₁) a).toReal| < θ) →
      (∀ a, |((Q.map f₂) a).toReal - ((P.map f₂) a).toReal| < θ) →
      (∀ a, |((Q.map f₃) a).toReal - ((P.map f₃) a).toReal| < θ) →
      entropy Q ≤ entropy P + δ := by
  -- Pass to the finite ranges of `f₁`, `f₂`, `f₃`.
  obtain ⟨θ, hθ, h⟩ := exists_entropy_le_of_marginals_close_of_finite
    (Set.rangeFactorization f₁) (Set.rangeFactorization f₂) (Set.rangeFactorization f₃) S P
    (fun Q hQ e₁ e₂ e₃ => hΓ Q hQ
      (by rw [map_rangeFactorization f₁ Q, map_rangeFactorization f₁ P, e₁])
      (by rw [map_rangeFactorization f₂ Q, map_rangeFactorization f₂ P, e₂])
      (by rw [map_rangeFactorization f₃ Q, map_rangeFactorization f₃ P, e₃])) hδ
  refine ⟨θ, hθ, fun Q hQ h₁ h₂ h₃ => h Q hQ (fun a => ?_) (fun a => ?_) (fun a => ?_)⟩
  · simpa only [map_rangeFactorization_apply] using h₁ a
  · simpa only [map_rangeFactorization_apply] using h₂ a
  · simpa only [map_rangeFactorization_apply] using h₃ a

section Limits

variable {Ω Ω' : Type*} {Q : ℕ → PMF Ω} {P : PMF Ω}

private theorem tendsto_vecMarg_toVec [Fintype Ω] [DecidableEq Ω']
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) atTop (nhds (P ω).toReal)) (f : Ω → Ω') :
    Tendsto (fun k => vecMarg f (toVec (Q k))) atTop (nhds (vecMarg f (toVec P))) :=
  ((continuous_vecMarg f).tendsto _).comp (tendsto_pi_nhds.mpr hQ)

/-- The marginals of a pointwise convergent sequence of distributions converge pointwise. -/
theorem tendsto_map_apply_toReal [Finite Ω]
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) atTop (nhds (P ω).toReal)) (f : Ω → Ω')
    (a : Ω') :
    Tendsto (fun k => (((Q k).map f) a).toReal) atTop (nhds (((P.map f) a).toReal)) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [← vecMarg_toVec]
  exact tendsto_pi_nhds.mp (tendsto_vecMarg_toVec hQ f) a

/-- The entropies of the marginals of a pointwise convergent sequence of distributions
converge. -/
theorem tendsto_entropy_map [Finite Ω] [Finite Ω']
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) atTop (nhds (P ω).toReal)) (f : Ω → Ω') :
    Tendsto (fun k => entropy ((Q k).map f)) atTop (nhds (entropy (P.map f))) := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω'
  have hv : ∀ R : PMF Ω, toVec (R.map f) = vecMarg f (toVec R) :=
    fun R => funext fun a => (vecMarg_toVec f R a).symm
  simp only [← vecEntropy_toVec, hv]
  exact (continuous_vecEntropy.tendsto _).comp (tendsto_vecMarg_toVec hQ f)

end Limits

end Cslib.Probability.PMF
