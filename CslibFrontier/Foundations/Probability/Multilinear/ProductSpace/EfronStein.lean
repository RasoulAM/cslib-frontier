/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Domain Product-Space Fourier Analysis and Efron-Stein Decomposition

Finite-domain product-space Fourier analysis, Gram-Schmidt orthonormal basis ensembles, basis-free
Efron-Stein orthogonal decomposition, the Bonami-Beckner noise operator, and scalar/vector
coordinate influences, following [EfronStein1981], [MosselODonnellOleszkiewicz2010] (Section 3),
[ODonnell2014] (Chapter 8), Mossel (2010, arXiv:math/0703683v6, Sections 2-3), and Raghavendra
(2009 PhD Thesis, Chapter 3).

## Main definitions

* `Cslib.Probability.ProductSpace.FiniteProbSpace`: full-support finite probability space with
  exact minimum atom mass `FiniteProbSpace.minAtom`, plus `uniform` and `bernoulli`.
* `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble`: orthonormal basis `{χ_0 = 1, ...}`
  of `L²(Ω, P)` and canonical Gram-Schmidt construction `OrthonormalBasisEnsemble.ofGramSchmidt`.
* `Cslib.Probability.ProductSpace.prodDist`, `prodBasis`, `fourierCoeff`, `evalPoly`,
  `evalVecPoly`: full-support product distribution, tensor basis, Fourier coefficients, and
  multilinear polynomial evaluation.
* `Cslib.Probability.ProductSpace.condExpect`, `efronStein`, `noiseOp`: basis-free conditional
  expectation, Efron-Stein decomposition, and Bonami-Beckner noise operator over arbitrary
  coordinate distributions `D : ∀ i, FinDist ℝ (Ω i)` via `FinDist.pi D`.
* `Cslib.Probability.ProductSpace.influence`, `lowDegInfluence`, `vecVariance`, `vecInfluence`,
  `vecLowDegInfluence`, `vecNoiseOp`: scalar and vector coordinate/low-degree influences and noise
  smoothing over arbitrary `D : ∀ i, FinDist ℝ (Ω i)`.

## Main results

* `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble.ofGramSchmidt`: existence of a
  Gram-Schmidt orthonormal basis ensemble for every `FiniteProbSpace`.
* `Cslib.Probability.ProductSpace.expect_prodBasis_mul`, `sum_fourierCoeff_mul_prodBasis`,
  `plancherel`, `parseval`, `variance_eq_sum_fourierCoeff_sq`: orthonormality, Fourier inversion,
  Plancherel, Parseval, and variance decomposition.
* `Cslib.Probability.ProductSpace.condExpect_condExpect`, `condExpect_eq_sum_efronStein`,
  `sum_efronStein`, `condExpect_efronStein_of_not_subset`, `efronStein_unique`,
  `efronStein_eq_sum_fourierCoeff`, `expect_efronStein_mul_of_ne`, `variance_eq_sum_efronStein`:
  basis-free Efron-Stein decomposition and its Fourier-basis bridge.
* `Cslib.Probability.ProductSpace.noiseOp_eq_resampling`, `noiseOp_noiseOp`,
  `expect_mul_noiseOp_comm`: resampling Markov equivalence, semigroup law, and self-adjointness.
* `Cslib.Probability.ProductSpace.influence_eq_sum_efronStein`, `influence_eq_sum_fourierCoeff`,
  `sum_lowDegInfluence_le`, `sum_influence_noiseOp_le_exp`, `influence_expect_le`,
  `sum_vecInfluence_vecNoiseOp_le_exp`, `vecInfluence_expect_le`,
  `vecVariance_le_one_of_mem_simplex`: influence formulas, sharp smoothed influence bounds,
  convexity, and sub-probability-simplex variance bound.

## References

* [B. Efron and C. Stein, *The Jackknife Estimate of Variance*][EfronStein1981]
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: Invariance and optimality*][MosselODonnellOleszkiewicz2010], Section 3
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 8
* E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*, GAFA 19:1713-1756 (2010),
  arXiv:math/0703683v6, Sections 2-3
* P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their Limits*,
  PhD Thesis, Univ. of Washington (2009), Chapter 3 (Lemma 3.0.2, Proposition 3.0.13)
-/

public section

open Finset InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Cslib.Probability.ProductSpace

/-! ### 1. Full-support finite probability spaces -/

/-- A full-support finite probability space `(Ω, dist)` whose every atom carries strictly positive
probability mass [MosselODonnellOleszkiewicz2010, Section 3.3]; [ODonnell2014, Chapter 8]. -/
@[ext]
structure FiniteProbSpace (Ω : Type*) [Fintype Ω] where
  /-- Underlying finite probability distribution on `Ω`. -/
  dist : FinDist ℝ Ω
  /-- Every atom has strictly positive probability mass. -/
  pmf_pos : ∀ ω, 0 < dist.pmf ω

namespace FiniteProbSpace

variable {Ω : Type*} [Fintype Ω]

/-- The underlying finite type of a `FiniteProbSpace` is nonempty. -/
theorem nonempty (P : FiniteProbSpace Ω) : Nonempty Ω := P.dist.nonempty

/-- Exact minimum atom mass `min_ω P.dist.pmf ω` of a full-support finite probability space. -/
@[expose] noncomputable def minAtom (P : FiniteProbSpace Ω) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr P.nonempty) P.dist.pmf

/-- The minimum atom mass is strictly positive. -/
theorem minAtom_pos (P : FiniteProbSpace Ω) : 0 < P.minAtom :=
  (Finset.lt_inf'_iff _).mpr fun ω _ => P.pmf_pos ω

/-- Every atom has probability mass at least `P.minAtom`. -/
theorem minAtom_le (P : FiniteProbSpace Ω) (ω : Ω) : P.minAtom ≤ P.dist.pmf ω :=
  Finset.inf'_le P.dist.pmf (Finset.mem_univ ω)

scoped grind_pattern pmf_pos => self.dist.pmf ω
scoped grind_pattern minAtom_pos => P.minAtom
scoped grind_pattern minAtom_le => P.dist.pmf ω

/-- The minimum atom mass is at most `1`. -/
theorem minAtom_le_one (P : FiniteProbSpace Ω) : P.minAtom ≤ 1 := by
  obtain ⟨ω⟩ := P.nonempty
  exact (P.minAtom_le ω).trans (P.dist.pmf_le_one ω)

/-- On a space with at least two outcomes, `minAtom ≤ 1 / 2`. -/
theorem minAtom_le_half (P : FiniteProbSpace Ω) (h : 2 ≤ Fintype.card Ω) :
    P.minAtom ≤ 1 / 2 := by
  have hsum : (Fintype.card Ω : ℝ) * P.minAtom ≤ 1 := by
    calc (Fintype.card Ω : ℝ) * P.minAtom
        = ∑ _ : Ω, P.minAtom := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ ω : Ω, P.dist.pmf ω := sum_le_sum fun ω _ => P.minAtom_le ω
      _ = 1 := P.dist.sum_eq_one
  have h2 : (2 : ℝ) ≤ Fintype.card Ω := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  nlinarith [P.minAtom_pos]

/-- The uniform `FiniteProbSpace` on any nonempty finite type `Ω`. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteProbSpace Ω where
  dist := FinDist.uniform ℝ Ω
  pmf_pos _ := by
    rw [FinDist.uniform_pmf]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

@[simp, scoped grind =]
theorem uniform_dist (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniform Ω).dist = FinDist.uniform ℝ Ω := by rw [uniform]

@[simp, scoped grind =]
theorem uniform_minAtom (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniform Ω).minAtom = (Fintype.card Ω : ℝ)⁻¹ := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ => by simp [uniform])
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simpa only [uniform_dist, FinDist.uniform_pmf] using minAtom_le (uniform Ω) ω

/-- The `p`-biased two-point `FiniteProbSpace` on `Bool` (`true` has mass `p`) for `0 < p < 1`. -/
noncomputable def bernoulli (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FiniteProbSpace Bool where
  dist :=
    { pmf := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_eq_one := by simp }
  pmf_pos b := by cases b <;> simp <;> linarith

@[simp, scoped grind =]
theorem bernoulli_pmf_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).dist.pmf true = p := by simp [bernoulli]

@[simp, scoped grind =]
theorem bernoulli_pmf_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).dist.pmf false = 1 - p := by simp [bernoulli]

@[simp, scoped grind =]
theorem bernoulli_minAtom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).minAtom = min p (1 - p) := by
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' _ _ fun b _ => ?_)
  · simpa only [bernoulli_pmf_true] using minAtom_le (bernoulli p hp0 hp1) true
  · simpa only [bernoulli_pmf_false] using minAtom_le (bernoulli p hp0 hp1) false
  · cases b
    · simpa only [bernoulli_pmf_false] using min_le_right p (1 - p)
    · simpa only [bernoulli_pmf_true] using min_le_left p (1 - p)

end FiniteProbSpace

/-! ### 2. Orthonormal basis ensembles and Gram-Schmidt existence -/

/-- An orthonormal basis ensemble `{χ_0 = 1, χ_1, ..., χ_dim}` of `L²(Ω, P)`
[MosselODonnellOleszkiewicz2010, Definition 3.1]; [ODonnell2014, Definition 8.7]. -/
structure OrthonormalBasisEnsemble {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω) where
  /-- Number of non-constant basis functions (`dim + 1 = Fintype.card Ω`). -/
  dim : ℕ
  /-- The basis size matches the cardinality of `Ω`. -/
  card_eq : Fintype.card Ω = dim + 1
  /-- The orthonormal basis functions `χ_0, ..., χ_dim : Ω → ℝ`. -/
  basis : Fin (dim + 1) → Ω → ℝ
  /-- The zeroth basis function is identically `1`. -/
  basis_zero : ∀ ω, basis 0 ω = 1
  /-- Orthonormality under `P`: `E_P[χ_j * χ_k] = δ_{j, k}`. -/
  orthonormal : ∀ j k, P.dist.expect (fun ω => basis j ω * basis k ω) = if j = k then 1 else 0

namespace OrthonormalBasisEnsemble

variable {Ω : Type*} [Fintype Ω] {P : FiniteProbSpace Ω}

@[simp]
theorem expect_basis_sq (E : OrthonormalBasisEnsemble P) (j : Fin (E.dim + 1)) :
    P.dist.expect (fun ω => E.basis j ω ^ 2) = 1 := by
  simpa [sq] using E.orthonormal j j

@[simp, scoped grind =]
theorem expect_basis_of_ne_zero (E : OrthonormalBasisEnsemble P) {j : Fin (E.dim + 1)}
    (hj : j ≠ 0) : P.dist.expect (E.basis j) = 0 := by
  simpa [E.basis_zero, hj] using E.orthonormal j 0

/-- Isometric embedding of `L²(Ω, P)` into `EuclideanSpace ℝ Ω` via `f ↦ (√(P ω) * f ω)`. -/
private noncomputable def toWeightedVec (P : FiniteProbSpace Ω) (f : Ω → ℝ) :
    EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 fun ω => √(P.dist.pmf ω) * f ω

private theorem inner_toWeightedVec (P : FiniteProbSpace Ω) (f g : Ω → ℝ) :
    ⟪toWeightedVec P f, toWeightedVec P g⟫ = P.dist.expect (fun ω => f ω * g ω) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, FinDist.expect]
  refine sum_congr rfl fun ω _ => ?_
  simp only [toWeightedVec, star_trivial, WithLp.ofLp_toLp]
  have hsq : √(P.dist.pmf ω) * √(P.dist.pmf ω) = P.dist.pmf ω :=
    Real.mul_self_sqrt (P.dist.nonneg ω)
  calc √(P.dist.pmf ω) * g ω * (√(P.dist.pmf ω) * f ω)
      = (√(P.dist.pmf ω) * √(P.dist.pmf ω)) * (f ω * g ω) := by ring
    _ = P.dist.pmf ω * (f ω * g ω) := by rw [hsq]

/-- Point-indicator identity for an `OrthonormalBasisEnsemble`:
`∑ j, χ_j(x) * χ_j(y) = 1_{x = y} / P(y)`. -/
theorem sum_basis_mul_basis [DecidableEq Ω] (E : OrthonormalBasisEnsemble P) (x y : Ω) :
    ∑ j : Fin (E.dim + 1), E.basis j x * E.basis j y =
      if x = y then (P.dist.pmf y)⁻¹ else 0 := by
  let v : Fin (E.dim + 1) → EuclideanSpace ℝ Ω := fun j => toWeightedVec P (E.basis j)
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun j k => by
    rw [inner_toWeightedVec, E.orthonormal]
  let b := basisOfOrthonormalOfCardEqFinrank hv
    (by rw [Fintype.card_fin, finrank_euclideanSpace, E.card_eq])
  have hb : ∀ j, b j = v j := fun j => congrFun (coe_basisOfOrthonormalOfCardEqFinrank hv _) j
  let u : EuclideanSpace ℝ Ω := EuclideanSpace.single y 1
  have hsum := b.sum_repr u
  have hcoeff (k : Fin (E.dim + 1)) : b.repr u k = ⟪v k, u⟫ := by
    have h1 : ⟪v k, u⟫ = ⟪v k, ∑ j, b.repr u j • v j⟫ := by
      simpa [hb] using congrArg (inner ℝ (v k)) hsum.symm
    rw [h1, inner_sum, sum_eq_single k]
    · rw [real_inner_smul_right, orthonormal_iff_ite.mp hv k k, ite_eq_left rfl, mul_one]
    · exact fun j _ hjk => by
        rw [real_inner_smul_right, orthonormal_iff_ite.mp hv k j, ite_eq_right (Ne.symm hjk),
          mul_zero]
    · exact fun h => absurd (mem_univ k) h
  have hpt : (∑ j, ⟪v j, u⟫ • v j).ofLp x = u.ofLp x := by
    simpa [hcoeff, hb] using congrFun (congrArg WithLp.ofLp hsum) x
  have hfactor :
      √(P.dist.pmf x) * √(P.dist.pmf y) * (∑ j, E.basis j x * E.basis j y) =
        if x = y then 1 else 0 := by
    rw [mul_sum]
    calc ∑ j, √(P.dist.pmf x) * √(P.dist.pmf y) * (E.basis j x * E.basis j y)
        = ∑ j, ⟪v j, u⟫ * (√(P.dist.pmf x) * E.basis j x) :=
          sum_congr rfl fun j _ => by
            simp only [v, u, toWeightedVec, EuclideanSpace.inner_single_right, starRingEnd_apply,
              star_trivial]
            ring
      _ = u.ofLp x := by
          simpa [v, toWeightedVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
            smul_eq_mul] using hpt
      _ = if x = y then 1 else 0 := by simp [u, EuclideanSpace.single, PiLp.single_apply]
  have hpx := Real.sqrt_pos.mpr (P.pmf_pos x)
  have hpy := Real.sqrt_pos.mpr (P.pmf_pos y)
  split_ifs with hxy
  · subst hxy
    simp only [↓reduceIte, Real.mul_self_sqrt (P.dist.nonneg x)] at hfactor
    exact eq_inv_of_mul_eq_one_right hfactor
  · simp only [hxy, ↓reduceIte] at hfactor
    exact (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero hpx.ne' hpy.ne')

/-- Seed family for Gram-Schmidt orthogonalization in `EuclideanSpace ℝ Ω`. -/
private noncomputable def gsSeed [DecidableEq Ω] (P : FiniteProbSpace Ω) {m : ℕ}
    (e : Fin (m + 1) ≃ Ω) : Fin (m + 1) → EuclideanSpace ℝ Ω := fun j =>
  if j = 0 then toWeightedVec P (fun _ => 1)
  else WithLp.toLp 2 fun ω => if ω = e j then √(P.dist.pmf ω) else 0

private theorem linearIndependent_gsSeed [DecidableEq Ω] (P : FiniteProbSpace Ω) {m : ℕ}
    (e : Fin (m + 1) ≃ Ω) : LinearIndependent ℝ (gsSeed P e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord (ω : Ω) : ∑ j : Fin (m + 1), c j * gsSeed P e j ω = 0 := by
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul] using
      congrFun (congrArg WithLp.ofLp hc) ω
  have hc0 : c 0 = 0 := by
    have h0 := hcoord (e 0)
    rw [sum_eq_single 0] at h0
    · simp only [gsSeed, ↓reduceIte, toWeightedVec, WithLp.ofLp_toLp, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Real.sqrt_pos.mpr (P.pmf_pos (e 0))).ne'
    · exact fun j _ hj => by simp [gsSeed, hj, hj.symm]
    · exact fun h => absurd (mem_univ 0) h
  intro k
  by_cases hk : k = 0
  · exact hk ▸ hc0
  · have hk_eq := hcoord (e k)
    rw [sum_eq_single k] at hk_eq
    · simp only [gsSeed, hk, ↓reduceIte, WithLp.ofLp_toLp] at hk_eq
      exact (mul_eq_zero.mp hk_eq).resolve_right (Real.sqrt_pos.mpr (P.pmf_pos (e k))).ne'
    · intro j _ hj
      by_cases hj0 : j = 0
      · simp [hj0, hc0]
      · simp [gsSeed, hj0, hj.symm]
    · exact fun h => absurd (mem_univ k) h

/-- Canonical Gram-Schmidt orthonormal basis ensemble `{χ_0 = 1, χ_1, ..., χ_{q-1}}` of
`L²(Ω, P)` for every `FiniteProbSpace Ω` [MosselODonnellOleszkiewicz2010, Section 3.1]. -/
noncomputable def ofGramSchmidt (P : FiniteProbSpace Ω) : OrthonormalBasisEnsemble P :=
  letI := Classical.decEq Ω
  let m : ℕ := Fintype.card Ω - 1
  have hcard : Fintype.card Ω = m + 1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr P.nonempty))).symm
  let e : Fin (m + 1) ≃ Ω := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin (m + 1) → EuclideanSpace ℝ Ω := gramSchmidtNormed ℝ (gsSeed P e)
  { dim := m
    card_eq := hcard
    basis := fun j ω => g j ω / √(P.dist.pmf ω)
    basis_zero := fun ω => by
      have hnorm : ‖gsSeed P e 0‖ = 1 := by
        rw [norm_eq_sqrt_real_inner]
        have h1 : ⟪gsSeed P e 0, gsSeed P e 0⟫ = 1 := by
          simp only [gsSeed, ↓reduceIte, inner_toWeightedVec, mul_one, P.dist.expect_const]
        rw [h1, Real.sqrt_one]
      have hgs0 : gramSchmidt ℝ (gsSeed P e) 0 = gsSeed P e 0 := gramSchmidt_bot ℝ (gsSeed P e)
      have hg0 : g 0 = gsSeed P e 0 := by simp [g, gramSchmidtNormed, hgs0, hnorm]
      rw [hg0]
      simp only [gsSeed, ↓reduceIte, toWeightedVec, WithLp.ofLp_toLp, mul_one]
      exact div_self (Real.sqrt_pos.mpr (P.pmf_pos ω)).ne'
    orthonormal := fun j k => by
      have horth := orthonormal_iff_ite.mp
        (gramSchmidtNormed_orthonormal (𝕜 := ℝ) (linearIndependent_gsSeed P e)) j k
      rw [← horth, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, FinDist.expect]
      refine sum_congr rfl fun ω _ => ?_
      have hpos : √(P.dist.pmf ω) ≠ 0 := (Real.sqrt_pos.mpr (P.pmf_pos ω)).ne'
      have hsq : √(P.dist.pmf ω) ^ 2 = P.dist.pmf ω := Real.sq_sqrt (P.dist.nonneg ω)
      simp only [star_trivial]
      field_simp [hpos]
      rw [hsq]
      ring }

@[simp, scoped grind =]
theorem ofGramSchmidt_dim (P : FiniteProbSpace Ω) :
    (ofGramSchmidt P).dim = Fintype.card Ω - 1 := by rw [ofGramSchmidt]

end OrthonormalBasisEnsemble

/-! ### 3. Powerset combinatorial helpers -/

section PowersetHelpers

private theorem sum_powerset_pow_card {α : Type*} (A : Finset α) (w : ℝ) :
    ∑ U ∈ A.powerset, w ^ U.card = (1 + w) ^ A.card := by
  rw [Finset.sum_powerset_apply_card (f := fun k => w ^ k), add_comm 1 w, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, one_pow, mul_one, mul_comm]

private theorem sum_powerset_ite_subset_neg_one {α : Type*} [DecidableEq α]
    {A S : Finset α} (hAS : A ⊆ S) :
    (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) =
      if A = S then 1 else 0 := by
  have hbij : (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) =
      ∑ U ∈ (S \ A).powerset, (-1 : ℝ) ^ U.card := by
    rw [← sum_filter]
    refine sum_nbij' (fun T => S \ T) (fun U => S \ U)
      (fun _ hT => mem_powerset.mpr (sdiff_subset_sdiff Subset.rfl (mem_filter.mp hT).2))
      (fun U hU => mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, fun i hi =>
        mem_sdiff.mpr ⟨hAS hi, fun hiU => (mem_sdiff.mp (mem_powerset.mp hU hiU)).2 hi⟩⟩)
      (fun _ hT => _root_.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hT).1))
      (fun _ hU => _root_.sdiff_sdiff_eq_self ((mem_powerset.mp hU).trans sdiff_subset))
      fun _ _ => rfl
  rw [hbij, sum_powerset_pow_card, add_neg_cancel]
  by_cases heq : A = S
  · simp [heq]
  · have hne : (S \ A).card ≠ 0 := by
      rw [card_ne_zero, ← ne_empty_iff_nonempty]
      intro hemp
      exact heq (subset_antisymm hAS (sdiff_eq_empty_iff_subset.mp hemp))
    simp [heq, zero_pow hne]

private theorem sum_powerset_ite_subset_neg_one_left {α : Type*} [DecidableEq α]
    {A U : Finset α} (hAU : A ⊆ U) :
    (∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ (S \ A).card else 0) =
      if A = U then 1 else 0 := by
  have hmul : (∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ (S \ A).card else 0) =
      (-1 : ℝ) ^ (U \ A).card *
        ∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ (U \ S).card else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    split_ifs with hAS
    · have hSU : S ⊆ U := mem_powerset.mp hS
      have hdisj : Disjoint (S \ A) (U \ S) := disjoint_sdiff_self_right.mono_left sdiff_subset
      have hunion : (S \ A) ∪ (U \ S) = U \ A := by
        ext x
        simp only [mem_union, mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨hxS, hxA⟩ => ⟨hSU hxS, hxA⟩)
            (fun ⟨hxU, hxS⟩ => ⟨hxU, fun hxA => hxS (hAS hxA)⟩),
          fun ⟨hxU, hxA⟩ => by by_cases hxS : x ∈ S <;> simp [hxS, hxU, hxA]⟩
      have hcard : (S \ A).card + (U \ S).card = (U \ A).card := by
        rw [← card_union_of_disjoint hdisj, hunion]
      rw [← hcard, pow_add, mul_assoc, ← mul_pow]
      norm_num
    · rw [mul_zero]
  rw [hmul, sum_powerset_ite_subset_neg_one hAU]
  split_ifs with heq <;> simp [heq]

end PowersetHelpers

/-! ### 4. Product spaces, multi-indices, and multilinear polynomials -/

section ProductBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Independent product distribution `∏ i, (P i).dist` on `∀ i, Ω i`. -/
@[expose] noncomputable def prodDist (P : ∀ i, FiniteProbSpace (Ω i)) : FinDist ℝ (∀ i, Ω i) :=
  FinDist.pi fun i => (P i).dist

@[simp, scoped grind =]
theorem prodDist_pmf (P : ∀ i, FiniteProbSpace (Ω i)) (x : ∀ i, Ω i) :
    (prodDist P).pmf x = ∏ i, (P i).dist.pmf (x i) := by
  rw [prodDist, FinDist.pi_pmf]

/-- Every outcome in the product space has strictly positive probability mass. -/
theorem prodDist_pmf_pos (P : ∀ i, FiniteProbSpace (Ω i)) (x : ∀ i, Ω i) :
    0 < (prodDist P).pmf x := by
  rw [prodDist_pmf]
  exact prod_pos fun i _ => (P i).pmf_pos (x i)

omit [DecidableEq ι] in
/-- The support `{i | σ i ≠ 0}` of a multi-index `σ : ∀ i, Fin (m i + 1)`. -/
@[expose] def multiSupport {m : ι → ℕ} (σ : ∀ i, Fin (m i + 1)) : Finset ι :=
  univ.filter fun i => σ i ≠ 0

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem mem_multiSupport {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} {i : ι} :
    i ∈ multiSupport σ ↔ σ i ≠ 0 := by simp [multiSupport]

omit [DecidableEq ι] in
/-- The degree `|σ| = #{i | σ i ≠ 0}` of a multi-index [MosselODonnellOleszkiewicz2010,
Definition 3.4]. -/
@[expose] def multiDeg {m : ι → ℕ} (σ : ∀ i, Fin (m i + 1)) : ℕ :=
  (multiSupport σ).card

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiSupport_zero {m : ι → ℕ} : multiSupport (0 : ∀ i, Fin (m i + 1)) = ∅ := by
  ext i
  simp

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiDeg_zero {m : ι → ℕ} : multiDeg (0 : ∀ i, Fin (m i + 1)) = 0 := by simp [multiDeg]

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiSupport_eq_empty_iff {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} :
    multiSupport σ = ∅ ↔ σ = 0 := by simp [Finset.ext_iff, funext_iff]

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiDeg_eq_zero_iff {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} :
    multiDeg σ = 0 ↔ σ = 0 := by
  rw [multiDeg, card_eq_zero, multiSupport_eq_empty_iff]

omit [DecidableEq ι] in
/-- Product orthonormal basis character `χ_σ(x) = ∏ i, (E i).basis (σ i) (x i)`. -/
@[expose] noncomputable def prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ : ∀ i, Fin ((E i).dim + 1))
    (x : ∀ i, Ω i) : ℝ :=
  ∏ i, (E i).basis (σ i) (x i)

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem prodBasis_zero {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (x : ∀ i, Ω i) : prodBasis E 0 x = 1 := by
  simp [prodBasis, fun i => (E i).basis_zero (x i)]

/-- Orthonormality of the product basis `prodBasis E` under `prodDist P`. -/
theorem expect_prodBasis_mul {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ τ : ∀ i, Fin ((E i).dim + 1)) :
    (prodDist P).expect (fun x => prodBasis E σ x * prodBasis E τ x) =
      if σ = τ then 1 else 0 := by
  have hmul : (fun x : ∀ i, Ω i => prodBasis E σ x * prodBasis E τ x) =
      fun x => ∏ i, ((E i).basis (σ i) (x i) * (E i).basis (τ i) (x i)) :=
    funext fun _ => prod_mul_distrib.symm
  rw [hmul, prodDist, FinDist.expect_pi_prod (fun i => (P i).dist)
    (fun i a => (E i).basis (σ i) a * (E i).basis (τ i) a)]
  simp_rw [fun i => (E i).orthonormal (σ i) (τ i)]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    have ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)

/-- Fourier coefficient `f̂(σ) = E_P[f * χ_σ]` with respect to the product orthonormal basis `E`. -/
@[expose] noncomputable def fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) : ℝ :=
  (prodDist P).expect fun x => f x * prodBasis E σ x

@[simp, scoped grind =]
theorem fourierCoeff_zero {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    fourierCoeff E f 0 = (prodDist P).expect f := by simp [fourierCoeff]

@[simp]
theorem fourierCoeff_add {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f g : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => f x + g x) σ = fourierCoeff E f σ + fourierCoeff E g σ := by
  simp [fourierCoeff, add_mul, FinDist.expect_add]

@[simp]
theorem fourierCoeff_const_mul {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (c : ℝ) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => c * f x) σ = c * fourierCoeff E f σ := by
  simp [fourierCoeff, mul_assoc, FinDist.expect_const_mul]

theorem fourierCoeff_sum {κ : Type*} {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => ∑ k ∈ s, f k x) σ = ∑ k ∈ s, fourierCoeff E (f k) σ := by
  simp only [fourierCoeff, sum_mul, FinDist.expect_sum]

@[simp, scoped grind =]
theorem fourierCoeff_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ τ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (prodBasis E σ) τ = if σ = τ then 1 else 0 :=
  expect_prodBasis_mul E σ τ

/-- Fourier inversion on a finite product space: `∑ σ, f̂(σ) * χ_σ(x) = f x`. -/
theorem sum_fourierCoeff_mul_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ σ, fourierCoeff E f σ * prodBasis E σ x = f x := by
  classical
  have hpoint (y : ∀ i, Ω i) :
      ∑ σ : ∀ i, Fin ((E i).dim + 1), prodBasis E σ x * prodBasis E σ y =
        if x = y then ((prodDist P).pmf y)⁻¹ else 0 := by
    have hprod :
        ∑ σ : ∀ i, Fin ((E i).dim + 1), prodBasis E σ x * prodBasis E σ y =
          ∏ i, ∑ j : Fin ((E i).dim + 1), (E i).basis j (x i) * (E i).basis j (y i) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => by rw [prodBasis, prodBasis, ← prod_mul_distrib]
    rw [hprod]
    simp_rw [fun i => (E i).sum_basis_mul_basis (x i) (y i)]
    by_cases hxy : x = y
    · subst hxy
      simp [prodDist_pmf, prod_inv_distrib]
    · rw [ite_eq_right hxy]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
      exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
  simp only [fourierCoeff, FinDist.expect, sum_mul]
  rw [sum_comm]
  have hrew : ∀ y, ∑ σ, (prodDist P).pmf y * (f y * prodBasis E σ y) * prodBasis E σ x =
      (prodDist P).pmf y * f y * (if x = y then ((prodDist P).pmf y)⁻¹ else 0) := fun y => by
    rw [← hpoint y, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl fun y _ => hrew y, sum_eq_single x]
  · simp only [↓reduceIte]
    rw [mul_comm ((prodDist P).pmf x) (f x), mul_assoc,
      mul_inv_cancel₀ (prodDist_pmf_pos P x).ne', mul_one]
  · exact fun y _ hyx => by simp [Ne.symm hyx]
  · exact fun h => absurd (mem_univ x) h

/-- Plancherel's identity on a finite product space: `E[f * g] = ∑ σ, f̂(σ) * ĝ(σ)`. -/
theorem plancherel {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f g : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x * g x) =
      ∑ σ, fourierCoeff E f σ * fourierCoeff E g σ := by
  have hfg : (prodDist P).expect (fun x => f x * g x) =
      (prodDist P).expect (fun x => ∑ σ, fourierCoeff E f σ * (prodBasis E σ x * g x)) :=
    (prodDist P).expect_congr fun x => by
      rw [← sum_fourierCoeff_mul_prodBasis E f x, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
  rw [hfg, FinDist.expect_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [FinDist.expect_const_mul, fourierCoeff]
  exact congrArg _ ((prodDist P).expect_congr fun _ => mul_comm _ _)

/-- Parseval's identity on a finite product space: `E[f²] = ∑ σ, f̂(σ)²`. -/
theorem parseval {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x ^ 2) = ∑ σ, fourierCoeff E f σ ^ 2 := by
  simpa [sq] using plancherel E f f

/-- Variance decomposition in a product orthonormal basis: `Var[f] = ∑_{σ ≠ 0} f̂(σ)²`. -/
theorem variance_eq_sum_fourierCoeff_sq {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).variance f = ∑ σ with σ ≠ 0, fourierCoeff E f σ ^ 2 := by
  rw [FinDist.variance_eq_expect_sq_sub_sq, parseval E f, ← fourierCoeff_zero E f]
  have hsplit := Finset.add_sum_erase (univ : Finset (∀ i, Fin ((E i).dim + 1)))
    (fun σ => fourierCoeff E f σ ^ 2) (mem_univ 0)
  have hfilt : (univ.filter fun σ : ∀ i, Fin ((E i).dim + 1) => σ ≠ 0) = univ.erase 0 :=
    Finset.ext fun _ => by simp
  rw [hfilt]
  linarith

/-- Evaluation of a formal multilinear polynomial `coeff` on an ensemble realization
`z : ∀ i, Fin (m i + 1) → ℝ` [MosselODonnellOleszkiewicz2010, Definition 3.4]. -/
@[expose] def evalPoly {m : ι → ℕ} (coeff : (∀ i, Fin (m i + 1)) → ℝ)
    (z : ∀ i, Fin (m i + 1) → ℝ) : ℝ :=
  ∑ σ, coeff σ * ∏ i, z i (σ i)

/-- Evaluation of a `d`-dimensional vector-valued multilinear polynomial on an ensemble
realization `z` (Mossel 2010, Definition 3.9). -/
@[expose] def evalVecPoly {m : ι → ℕ} {d : ℕ} (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)
    (z : ∀ i, Fin (m i + 1) → ℝ) (r : Fin d) : ℝ :=
  evalPoly (fun σ => coeff σ r) z

@[simp]
theorem evalPoly_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    evalPoly (fourierCoeff E f) (fun i j => (E i).basis j (x i)) = f x :=
  sum_fourierCoeff_mul_prodBasis E f x

@[simp]
theorem evalVecPoly_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) {d : ℕ} (F : (∀ i, Ω i) → Fin d → ℝ)
    (x : ∀ i, Ω i) (r : Fin d) :
    evalVecPoly (fun σ r' => fourierCoeff E (fun y => F y r') σ)
      (fun i j => (E i).basis j (x i)) r = F x r :=
  sum_fourierCoeff_mul_prodBasis E (fun y => F y r) x

/-! ### 5. Conditional expectation and the Efron-Stein decomposition -/

/-- Conditional expectation `E[f(X) | X_S = x_S]` on a finite product space, obtained by
resampling all coordinates outside `S` independently from `D`. -/
@[expose] noncomputable def condExpect (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  (FinDist.pi D).expect fun y => f fun i => if i ∈ S then x i else y i

@[simp, scoped grind =]
theorem condExpect_univ (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D univ f x = f x := by simp [condExpect, FinDist.expect_const]

@[simp, scoped grind =]
theorem condExpect_empty (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D ∅ f x = (FinDist.pi D).expect f := by simp [condExpect]

/-- `condExpect D S f` depends only on the coordinates in `S`. -/
theorem condExpect_eq_of_eq_on (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) {x x' : ∀ i, Ω i} (h : ∀ i ∈ S, x i = x' i) :
    condExpect D S f x = condExpect D S f x' :=
  (FinDist.pi D).expect_congr fun _ => congrArg f (funext fun i => by
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi])

@[simp]
theorem condExpect_add (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D S (fun y => f y + g y) x = condExpect D S f x + condExpect D S g x :=
  (FinDist.pi D).expect_add _ _

@[simp]
theorem condExpect_const_mul (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (c : ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D S (fun y => c * f y) x = c * condExpect D S f x :=
  (FinDist.pi D).expect_const_mul c _

theorem condExpect_sum {κ : Type*} (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D S (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, condExpect D S (f k) x :=
  (FinDist.pi D).expect_sum s _

/-- Conditional expectation of a product basis character projects onto characters
supported on `S`. -/
@[simp, scoped grind =]
theorem condExpect_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι)
    (σ : ∀ i, Fin ((E i).dim + 1)) (x : ∀ i, Ω i) :
    condExpect (fun i => (P i).dist) S (prodBasis E σ) x =
      if multiSupport σ ⊆ S then prodBasis E σ x else 0 := by
  have hpi : (fun y : ∀ i, Ω i => prodBasis E σ fun i => if i ∈ S then x i else y i) =
      fun y => ∏ i, (if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) (y i)) :=
    funext fun _ => prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
  rw [condExpect, hpi, FinDist.expect_pi_prod (fun i => (P i).dist)
    (fun i a => if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) a)]
  have hfac (i : ι) :
      (P i).dist.expect (fun a => if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) a) =
        if i ∈ S then (E i).basis (σ i) (x i) else if σ i = 0 then 1 else 0 := by
    by_cases hi : i ∈ S
    · simp [hi, FinDist.expect_const]
    · by_cases hσ : σ i = 0
      · simp [hi, hσ, (E i).basis_zero, FinDist.expect_const]
      · simp [hi, hσ, (E i).expect_basis_of_ne_zero hσ]
  simp_rw [hfac]
  by_cases hsub : multiSupport σ ⊆ S
  · rw [ite_eq_left hsub, prodBasis]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · have hσ0 : σ i = 0 := by
        by_contra hne
        exact hi (hsub (mem_multiSupport.mpr hne))
      simp [hi, hσ0, (E i).basis_zero]
  · rw [ite_eq_right hsub]
    rw [subset_iff] at hsub
    push Not at hsub
    obtain ⟨i₀, hi₀, hi₀S⟩ := hsub
    exact prod_eq_zero (mem_univ i₀) (by simp [hi₀S, mem_multiSupport.mp hi₀])

/-- Tower property for conditional expectations on product spaces:
`E[E[f | X_T] | X_S] = E[f | X_{S ∩ T}]`. -/
@[simp, scoped grind =]
theorem condExpect_condExpect (D : ∀ i, FinDist ℝ (Ω i)) (S T : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D S (condExpect D T f) x = condExpect D (S ∩ T) f x := by
  let swap : ((∀ i, Ω i) × (∀ i, Ω i)) ≃ ((∀ i, Ω i) × (∀ i, Ω i)) :=
    { toFun := fun p => (fun i => if i ∈ T then p.1 i else p.2 i,
        fun i => if i ∈ T then p.2 i else p.1 i)
      invFun := fun p => (fun i => if i ∈ T then p.1 i else p.2 i,
        fun i => if i ∈ T then p.2 i else p.1 i)
      left_inv := fun ⟨y, z⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ T <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ T <;> simp [hi])
      right_inv := fun ⟨y, z⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ T <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ T <;> simp [hi]) }
  have hprod : condExpect D S (condExpect D T f) x =
      ((FinDist.pi D).prod (FinDist.pi D)).expect fun p =>
        f fun i => if i ∈ T then (if i ∈ S then x i else p.1 i) else p.2 i := by
    rw [FinDist.expect_prod]
    rfl
  have hswap : ((FinDist.pi D).prod (FinDist.pi D)).expect (fun p =>
        f fun i => if i ∈ T then (if i ∈ S then x i else p.1 i) else p.2 i) =
      ((FinDist.pi D).prod (FinDist.pi D)).expect (fun p =>
        f fun i => if i ∈ S ∩ T then x i else p.1 i) := by
    unfold FinDist.expect
    refine (Fintype.sum_equiv swap _ _ fun ⟨w, u⟩ => ?_).symm
    have hpmf : ((FinDist.pi D).prod (FinDist.pi D)).pmf (swap (w, u)) =
        ((FinDist.pi D).prod (FinDist.pi D)).pmf (w, u) := by
      simp only [FinDist.prod_pmf, FinDist.pi_pmf, ← prod_mul_distrib, swap, Equiv.coe_fn_mk]
      exact prod_congr rfl fun i _ => by by_cases hi : i ∈ T <;> simp [hi, mul_comm]
    have harg : (fun i => if i ∈ T then (if i ∈ S then x i else (swap (w, u)).1 i)
        else (swap (w, u)).2 i) = fun i => if i ∈ S ∩ T then x i else w i :=
      funext fun i => by by_cases hT : i ∈ T <;> by_cases hS : i ∈ S <;> simp [swap, hT, hS]
    dsimp only
    rw [hpmf, harg]
  rw [hprod, hswap]
  exact FinDist.expect_prod_fst (FinDist.pi D) (FinDist.pi D)
    (fun w => f fun i => if i ∈ S ∩ T then x i else w i)

/-- Law of total expectation for conditional expectations on product spaces. -/
@[simp, scoped grind =]
theorem expect_condExpect (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (condExpect D S f) = (FinDist.pi D).expect f := by
  obtain ⟨x₀⟩ := (FinDist.pi D).nonempty
  simpa only [condExpect_empty, empty_inter] using condExpect_condExpect D ∅ S f x₀

/-- Conditioning on all coordinates except `i` averages over coordinate `i` alone. -/
theorem condExpect_erase (D : ∀ i, FinDist ℝ (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    condExpect D (univ.erase i) f x =
      (D i).expect fun a => f (Function.update x i a) := by
  have hfun : (fun y : ∀ j, Ω j => f fun j => if j ∈ univ.erase i then x j else y j) =
      fun y => (fun a => f (Function.update x i a)) (y i) :=
    funext fun y => congrArg f (funext fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj])
  rw [condExpect, hfun, FinDist.expect_pi_eval D i (fun a => f (Function.update x i a))]

/-- The **Efron-Stein component** `f^{=S}` of `f` on a finite product space
[EfronStein1981]; [ODonnell2014, Section 8.3]; Mossel (2010, Definition 2.10). -/
@[expose] noncomputable def efronStein (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * condExpect D T f x

@[simp, scoped grind =]
theorem efronStein_empty (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein D ∅ f x = (FinDist.pi D).expect f := by simp [efronStein]

@[simp]
theorem efronStein_add (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein D S (fun y => f y + g y) x = efronStein D S f x + efronStein D S g x := by
  simp only [efronStein, condExpect_add, mul_add, sum_add_distrib]

@[simp]
theorem efronStein_const_mul (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (c : ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein D S (fun y => c * f y) x = c * efronStein D S f x := by
  simp only [efronStein, condExpect_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem efronStein_sum {κ : Type*} (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein D S (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, efronStein D S (f k) x := by
  simp only [efronStein, condExpect_sum, mul_sum]
  exact sum_comm

/-- Efron-Stein projection of a product basis character isolates characters of exact support `S`. -/
@[simp, scoped grind =]
theorem efronStein_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι)
    (σ : ∀ i, Fin ((E i).dim + 1)) (x : ∀ i, Ω i) :
    efronStein (fun i => (P i).dist) S (prodBasis E σ) x =
      if multiSupport σ = S then prodBasis E σ x else 0 := by
  rw [efronStein]
  simp_rw [condExpect_prodBasis E]
  by_cases hsub : multiSupport σ ⊆ S
  · have hrew : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card *
        (if multiSupport σ ⊆ T then prodBasis E σ x else 0) =
        prodBasis E σ x * ∑ T ∈ S.powerset,
          (if multiSupport σ ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew, sum_powerset_ite_subset_neg_one hsub]
    split_ifs <;> ring
  · rw [ite_eq_right (fun h => hsub h.le)]
    refine sum_eq_zero fun T hT => ?_
    have hnot : ¬ multiSupport σ ⊆ T := fun h => hsub (h.trans (mem_powerset.mp hT))
    simp [hnot]

/-- Basis expansion of Efron-Stein components: `f^{=S}` is the sum of Fourier terms whose
multi-index support equals `S`. -/
theorem efronStein_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι) (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) :
    efronStein (fun i => (P i).dist) S f x =
      ∑ σ with multiSupport σ = S, fourierCoeff E f σ * prodBasis E σ x := by
  have hf : f = fun y => ∑ σ, fourierCoeff E f σ * prodBasis E σ y :=
    funext fun y => (sum_fourierCoeff_mul_prodBasis E f y).symm
  conv_lhs => rw [hf]
  simp_rw [efronStein_sum, efronStein_const_mul, efronStein_prodBasis, mul_ite, mul_zero,
    sum_filter]

/-- Conditional expectation `E[f | X_U]` sums the Efron-Stein components supported inside `U`. -/
theorem condExpect_eq_sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (U : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D U f x = ∑ S ∈ U.powerset, efronStein D S f x := by
  symm
  simp only [efronStein]
  have h1 (S : Finset ι) (hS : S ∈ U.powerset) :
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * condExpect D T f x =
        ∑ T ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * condExpect D T f x else 0 := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl
    simp only [mem_powerset, mem_filter]
    exact ⟨fun hTS => ⟨hTS.trans (mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 (T : Finset ι) (hT : T ∈ U.powerset) :
      (∑ S ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * condExpect D T f x else 0) =
        if T = U then condExpect D U f x else 0 := by
    have hpull : (∑ S ∈ U.powerset,
          if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * condExpect D T f x else 0) =
        condExpect D T f x * ∑ S ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull, sum_powerset_ite_subset_neg_one_left (mem_powerset.mp hT)]
    split_ifs with hTU <;> simp [hTU]
  rw [sum_congr rfl h2, sum_eq_single U (fun _ _ hTU => by simp [hTU])
    (fun h => absurd (mem_powerset.mpr Subset.rfl) h)]
  simp

/-- The Efron-Stein components sum back to `f` (Mossel 2010, Definition 2.10). -/
theorem sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ S : Finset ι, efronStein D S f x = f x := by
  simpa only [powerset_univ, condExpect_univ] using (condExpect_eq_sum_efronStein D univ f x).symm

/-- The Efron-Stein component `efronStein D S f` depends only on coordinates in `S`. -/
theorem efronStein_eq_of_eq_on (D : ∀ i, FinDist ℝ (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) {x x' : ∀ i, Ω i} (h : ∀ i ∈ S, x i = x' i) :
    efronStein D S f x = efronStein D S f x' :=
  sum_congr rfl fun T hT => by
    rw [condExpect_eq_of_eq_on D T f fun i hi => h i (mem_powerset.mp hT hi)]

/-- Zero conditional expectation property of Efron-Stein components:
`E[f^{=S} | X_T] = 0` whenever `¬ S ⊆ T` (Mossel 2010, Definition 2.10). -/
theorem condExpect_efronStein_of_not_subset (D : ∀ i, FinDist ℝ (Ω i))
    {S T : Finset ι} (hST : ¬ S ⊆ T) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect D T (efronStein D S f) x = 0 := by
  obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.not_subset.mp hST
  have hce : condExpect D T (efronStein D S f) x =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S \ A).card * condExpect D (T ∩ A) f x := by
    have hfun : efronStein D S f =
        fun y => ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S \ A).card * condExpect D A f y := rfl
    rw [hfun, condExpect_sum]
    exact sum_congr rfl fun A _ => by rw [condExpect_const_mul, condExpect_condExpect]
  rw [hce, ← insert_erase hi₀S, powerset_insert]
  have hdisj : Disjoint (S.erase i₀).powerset ((S.erase i₀).powerset.image (insert i₀)) :=
    disjoint_left.mpr fun A hA hAim => by
      obtain ⟨B, _, rfl⟩ := mem_image.mp hAim
      exact (mem_erase.mp (mem_powerset.mp hA (mem_insert_self i₀ B))).1 rfl
  have hinj : Set.InjOn (insert i₀) ((S.erase i₀).powerset : Set (Finset ι)) := by
    intro A hA B hB hAB
    have hA' : i₀ ∉ A := fun h => (mem_erase.mp (mem_powerset.mp (mem_coe.mp hA) h)).1 rfl
    have hB' : i₀ ∉ B := fun h => (mem_erase.mp (mem_powerset.mp (mem_coe.mp hB) h)).1 rfl
    simpa only [erase_insert hA', erase_insert hB'] using congrArg (fun U => U.erase i₀) hAB
  rw [sum_union hdisj, sum_image hinj, ← sum_add_distrib, insert_erase hi₀S]
  refine sum_eq_zero fun A hA => ?_
  have hi₀A : i₀ ∉ A := fun h => (mem_erase.mp (mem_powerset.mp hA h)).1 rfl
  have hinter : T ∩ insert i₀ A = T ∩ A := by
    ext j
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hjT, hj⟩ => ⟨hjT, hj.resolve_left fun heq => hi₀T (heq ▸ hjT)⟩,
      fun ⟨hjT, hjA⟩ => ⟨hjT, Or.inr hjA⟩⟩
  have hsdiff : S \ A = insert i₀ (S \ insert i₀ A) := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp [hi₀S, hi₀A]
    · simp [hj]
  have hi₀sdiff : i₀ ∉ S \ insert i₀ A := by simp
  rw [hinter, hsdiff, card_insert_of_notMem hi₀sdiff, pow_succ]
  ring

private theorem condExpect_eq_sum_of_dep_cond (D : ∀ i, FinDist ℝ (Ω i))
    {f : (∀ i, Ω i) → ℝ} {g : Finset ι → (∀ i, Ω i) → ℝ}
    (hsum : ∀ x, ∑ S : Finset ι, g S x = f x)
    (hdep : ∀ S x x', (∀ i ∈ S, x i = x' i) → g S x = g S x')
    (hcond : ∀ S, ∀ i ∈ S, ∀ x, condExpect D (univ.erase i) (g S) x = 0)
    (T : Finset ι) (x : ∀ i, Ω i) :
    condExpect D T f x = ∑ A ∈ T.powerset, g A x := by
  have hf : f = fun y => ∑ A, g A y := funext fun y => (hsum y).symm
  rw [hf, condExpect_sum]
  have hfilt : T.powerset = univ.filter (fun A : Finset ι => A ⊆ T) := Finset.ext fun _ => by simp
  rw [hfilt, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases hAT : A ⊆ T
  · rw [ite_eq_left hAT, condExpect]
    have hc : (fun y : ∀ i, Ω i => g A fun i => if i ∈ T then x i else y i) = fun _ => g A x :=
      funext fun _ => hdep A _ x fun i hi => by simp [hAT hi]
    rw [hc, FinDist.expect_const]
  · rw [ite_eq_right hAT]
    obtain ⟨i, hiA, hiT⟩ := Finset.not_subset.mp hAT
    have hinter : T ∩ univ.erase i = T :=
      Finset.inter_eq_left.mpr (Finset.subset_erase.mpr ⟨subset_univ T, hiT⟩)
    rw [← hinter, ← condExpect_condExpect,
      show condExpect D (univ.erase i) (g A) = fun _ => 0 from funext (hcond A i hiA),
      condExpect, FinDist.expect_const]

/-- Uniqueness of the Efron-Stein decomposition (Mossel 2010, Definition 2.10;
[ODonnell2014, Theorem 8.35]). -/
theorem efronStein_unique (D : ∀ i, FinDist ℝ (Ω i))
    {f : (∀ i, Ω i) → ℝ} {g : Finset ι → (∀ i, Ω i) → ℝ}
    (hsum : ∀ x, ∑ S : Finset ι, g S x = f x)
    (hdep : ∀ S x x', (∀ i ∈ S, x i = x' i) → g S x = g S x')
    (hcond : ∀ S, ∀ i ∈ S, ∀ x, condExpect D (univ.erase i) (g S) x = 0) :
    ∀ S x, g S x = efronStein D S f x := fun S x => by
  rw [efronStein]
  simp_rw [condExpect_eq_sum_of_dep_cond D hsum hdep hcond, mul_sum]
  have h1 (T : Finset ι) (hT : T ∈ S.powerset) :
      ∑ A ∈ T.powerset, (-1 : ℝ) ^ (S \ T).card * g A x =
        ∑ A ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0 := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun A => ?_) fun _ _ => rfl
    simp only [mem_powerset, mem_filter]
    exact ⟨fun hAT => ⟨hAT.trans (mem_powerset.mp hT), hAT⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 (A : Finset ι) (hA : A ∈ S.powerset) :
      (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0) =
        if A = S then g S x else 0 := by
    have hpull : (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0) =
        g A x * ∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull, sum_powerset_ite_subset_neg_one (mem_powerset.mp hA)]
    split_ifs with hAS <;> simp [hAS]
  rw [sum_congr rfl h2, sum_eq_single S (fun _ _ hAS => by simp [hAS])
    (fun h => absurd (mem_powerset.mpr Subset.rfl) h)]
  simp

private theorem expect_efronStein_mul_of_not_subset (D : ∀ i, FinDist ℝ (Ω i))
    {S T : Finset ι} (hST : ¬ S ⊆ T) (f g : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (fun x => efronStein D S f x * efronStein D T g x) = 0 := by
  obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.not_subset.mp hST
  rw [← expect_condExpect D (univ.erase i₀)]
  have hzero (x : ∀ i, Ω i) :
      condExpect D (univ.erase i₀) (fun y => efronStein D S f y * efronStein D T g y) x = 0 := by
    have hpull : condExpect D (univ.erase i₀) (fun y => efronStein D S f y * efronStein D T g y) x =
        condExpect D (univ.erase i₀) (efronStein D S f) x * efronStein D T g x := by
      simp only [condExpect]
      rw [← FinDist.expect_mul_const]
      refine (FinDist.pi D).expect_congr fun y => congrArg (efronStein D S f _ * ·) ?_
      exact efronStein_eq_of_eq_on D T g fun i hi => by
        have hne : i ≠ i₀ := fun heq => hi₀T (heq ▸ hi)
        simp [hne]
    rw [hpull,
      condExpect_efronStein_of_not_subset D (fun hsub => (mem_erase.mp (hsub hi₀S)).1 rfl) f x,
      zero_mul]
  rw [(FinDist.pi D).expect_congr hzero, FinDist.expect_const]

/-- Orthogonality of distinct Efron-Stein components. -/
theorem expect_efronStein_mul_of_ne (D : ∀ i, FinDist ℝ (Ω i))
    {S T : Finset ι} (hST : S ≠ T) (f g : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (fun x => efronStein D S f x * efronStein D T g x) = 0 := by
  by_cases hsub : S ⊆ T
  · have hnot : ¬ T ⊆ S := fun hTS => hST (subset_antisymm hsub hTS)
    simpa only [mul_comm] using expect_efronStein_mul_of_not_subset D hnot g f
  · exact expect_efronStein_mul_of_not_subset D hsub f g

/-- Squared `L²` norm of an Efron-Stein component in any orthonormal basis ensemble. -/
theorem expect_efronStein_sq_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :
    (FinDist.pi fun i => (P i).dist).expect (fun x => efronStein (fun i => (P i).dist) S f x ^ 2) =
      ∑ σ with multiSupport σ = S, fourierCoeff E f σ ^ 2 := by
  have hcoeff (τ : ∀ i, Fin ((E i).dim + 1)) :
      fourierCoeff E (efronStein (fun i => (P i).dist) S f) τ =
        if multiSupport τ = S then fourierCoeff E f τ else 0 := by
    have h1 : efronStein (fun i => (P i).dist) S f = fun y =>
        ∑ σ with multiSupport σ = S, fourierCoeff E f σ * prodBasis E σ y :=
      funext fun y => efronStein_eq_sum_fourierCoeff E S f y
    rw [h1, fourierCoeff_sum]
    simp_rw [fourierCoeff_const_mul, fourierCoeff_prodBasis, mul_ite, mul_one, mul_zero]
    by_cases hτ : multiSupport τ = S
    · rw [ite_eq_left hτ, sum_eq_single τ]
      · simp
      · exact fun σ _ hστ => by simp [hστ]
      · exact fun hnot => absurd (mem_filter.mpr ⟨mem_univ τ, hτ⟩) hnot
    · rw [ite_eq_right hτ]
      refine sum_eq_zero fun σ hσ => ?_
      have hne : σ ≠ τ := fun heq => hτ (heq ▸ (mem_filter.mp hσ).2)
      simp [hne]
  rw [← prodDist, parseval E (efronStein (fun i => (P i).dist) S f), sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  rw [hcoeff]
  split_ifs <;> simp

/-- Plancherel identity in Efron-Stein form: `E[f * g] = ∑ S, E[f^{=S} * g^{=S}]`. -/
theorem expect_mul_eq_sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (f g : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (fun x => f x * g x) =
      ∑ S : Finset ι, (FinDist.pi D).expect (fun x => efronStein D S f x * efronStein D S g x) := by
  have hfg : (FinDist.pi D).expect (fun x => f x * g x) =
      (FinDist.pi D).expect (fun x => ∑ S, ∑ T, efronStein D S f x * efronStein D T g x) :=
    (FinDist.pi D).expect_congr fun x => by
      rw [← sum_efronStein D f x, ← sum_efronStein D g x, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [hfg, FinDist.expect_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [FinDist.expect_sum, sum_eq_single S]
  · exact fun T _ hTS => expect_efronStein_mul_of_ne D hTS.symm f g
  · exact fun h => absurd (mem_univ S) h

/-- Parseval identity in Efron-Stein form: `E[f²] = ∑ S, E[(f^{=S})²]`. -/
theorem expect_sq_eq_sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (fun x => f x ^ 2) =
      ∑ S : Finset ι, (FinDist.pi D).expect (fun x => efronStein D S f x ^ 2) := by
  simpa [sq] using expect_mul_eq_sum_efronStein D f f

/-- Variance decomposition in Efron-Stein form: `Var[f] = ∑_{S ≠ ∅} E[(f^{=S})²]`. -/
theorem variance_eq_sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).variance f =
      ∑ S with S ≠ ∅, (FinDist.pi D).expect (fun x => efronStein D S f x ^ 2) := by
  rw [FinDist.variance_eq_expect_sq_sub_sq, expect_sq_eq_sum_efronStein]
  have h0 : (FinDist.pi D).expect (fun x => efronStein D ∅ f x ^ 2) =
      (FinDist.pi D).expect f ^ 2 := by
    simp [FinDist.expect_const]
  have hsplit := Finset.add_sum_erase (univ : Finset (Finset ι))
    (fun S => (FinDist.pi D).expect (fun x => efronStein D S f x ^ 2)) (mem_univ ∅)
  rw [show (univ.filter fun S : Finset ι => S ≠ ∅) = univ.erase ∅ from Finset.ext fun _ => by simp]
  linarith

/-! ### 6. Bonami-Beckner noise operator on finite product spaces -/

/-- The **Bonami-Beckner noise operator** `T_ρ f = ∑ S, ρ ^ |S| * f^{=S}` on a finite product
space [MosselODonnellOleszkiewicz2010, Section 3.1]; [ODonnell2014, Definition 8.27];
Mossel (2010, Example 2.5). -/
@[expose] noncomputable def noiseOp (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ S : Finset ι, ρ ^ S.card * efronStein D S f x

@[simp, scoped grind =]
theorem noiseOp_one (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D 1 f x = f x := by simp [noiseOp, sum_efronStein]

@[simp, scoped grind =]
theorem noiseOp_zero (D : ∀ i, FinDist ℝ (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D 0 f x = (FinDist.pi D).expect f := by
  rw [noiseOp, sum_eq_single ∅
    (fun _ _ hS => by simp [zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hS))])
    (fun h => absurd (mem_univ ∅) h)]
  simp

@[simp]
theorem noiseOp_add (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D ρ (fun y => f y + g y) x = noiseOp D ρ f x + noiseOp D ρ g x := by
  simp only [noiseOp, efronStein_add, mul_add, sum_add_distrib]

@[simp]
theorem noiseOp_const_mul (D : ∀ i, FinDist ℝ (Ω i)) (ρ c : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D ρ (fun y => c * f y) x = c * noiseOp D ρ f x := by
  simp only [noiseOp, efronStein_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `T_ρ` scales each Efron-Stein component `f^{=S}` by `ρ ^ |S|`. -/
@[simp, scoped grind =]
theorem efronStein_noiseOp (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein D S (noiseOp D ρ f) x = ρ ^ S.card * efronStein D S f x :=
  (efronStein_unique D (g := fun T y => ρ ^ T.card * efronStein D T f y)
    (fun _ => rfl)
    (fun T _ _ h => by rw [efronStein_eq_of_eq_on D T f h])
    (fun _ _ hi _ => by
      rw [condExpect_const_mul,
        condExpect_efronStein_of_not_subset D (fun h => (mem_erase.mp (h hi)).1 rfl), mul_zero])
    S x).symm

/-- `T_ρ` scales each Fourier coefficient `f̂(σ)` by `ρ ^ |σ|`. -/
@[simp, scoped grind =]
theorem fourierCoeff_noiseOp {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (ρ : ℝ) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (noiseOp (fun i => (P i).dist) ρ f) σ =
      ρ ^ multiDeg σ * fourierCoeff E f σ := by
  have hexp : noiseOp (fun i => (P i).dist) ρ f = fun x =>
      ∑ τ, (ρ ^ multiDeg τ * fourierCoeff E f τ) * prodBasis E τ x := funext fun x => by
    simp_rw [noiseOp, efronStein_eq_sum_fourierCoeff E, mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := multiSupport) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun S _ => sum_congr rfl fun τ hτ => ?_
    rw [multiDeg, (mem_filter.mp hτ).2]
    ring
  rw [hexp, fourierCoeff_sum]
  simp_rw [fourierCoeff_const_mul, fourierCoeff_prodBasis, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single σ (fun _ _ hτσ => by simp [hτσ]) (fun h => absurd (mem_univ σ) h)]
  simp

/-- Semigroup property of `noiseOp`: `T_ρ (T_σ f) = T_{ρ * σ} f`. -/
@[simp, scoped grind =]
theorem noiseOp_noiseOp (D : ∀ i, FinDist ℝ (Ω i)) (ρ σ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D ρ (noiseOp D σ f) x = noiseOp D (ρ * σ) f x := by
  simp only [noiseOp, efronStein_noiseOp, mul_pow]
  exact sum_congr rfl fun _ _ => by ring

@[simp]
theorem noiseOp_const (D : ∀ i, FinDist ℝ (Ω i)) (ρ c : ℝ) (x : ∀ i, Ω i) :
    noiseOp D ρ (fun _ => c) x = c := by
  rw [show (fun _ : ∀ i, Ω i => c) = noiseOp D 0 (fun _ => c) from
    funext fun _ => by simp [FinDist.expect_const],
    noiseOp_noiseOp, mul_zero, noiseOp_zero, FinDist.expect_const]

@[simp, scoped grind =]
theorem expect_noiseOp (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ) (f : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (noiseOp D ρ f) = (FinDist.pi D).expect f := by
  obtain ⟨x₀⟩ := (FinDist.pi D).nonempty
  have h := efronStein_noiseOp D ρ ∅ f x₀
  simpa only [efronStein_empty, card_empty, pow_zero, one_mul] using h

/-- Self-adjointness of `noiseOp`: `E[f * T_ρ g] = E[T_ρ f * g]`. -/
theorem expect_mul_noiseOp_comm (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ)
    (f g : (∀ i, Ω i) → ℝ) :
    (FinDist.pi D).expect (fun x => f x * noiseOp D ρ g x) =
      (FinDist.pi D).expect (fun x => noiseOp D ρ f x * g x) := by
  rw [expect_mul_eq_sum_efronStein, expect_mul_eq_sum_efronStein]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [efronStein_noiseOp]
  exact (FinDist.pi D).expect_congr fun _ => by ring

/-- Equivalence between the spectral noise operator and the coordinate-resampling Markov operator
(Mossel 2010, Examples 2.2 and 2.5; Raghavendra 2009 Thesis, Definition 3.4.3):
`T_ρ f(x) = ∑_T ρ^|T| (1 - ρ)^|Tᶜ| E[f | X_T = x_T]`. -/
theorem noiseOp_eq_resampling (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp D ρ f x =
      ∑ T : Finset ι, ρ ^ T.card * (1 - ρ) ^ (univ \ T).card * condExpect D T f x := by
  simp only [noiseOp, efronStein, mul_sum]
  rw [sum_congr rfl fun S _ => by
    rw [show S.powerset = univ.filter (· ⊆ S) from Finset.ext fun _ => by simp, sum_filter],
    sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have hinner :
      (∑ S : Finset ι, if T ⊆ S then
          ρ ^ S.card * ((-1 : ℝ) ^ (S \ T).card * condExpect D T f x) else 0) =
        ρ ^ T.card * (∑ U ∈ (univ \ T).powerset, (-ρ) ^ U.card) * condExpect D T f x := by
    rw [mul_sum, sum_mul, ← sum_filter]
    refine sum_nbij' (fun S => S \ T) (fun U => T ∪ U)
      (fun S _ => mem_powerset.mpr (sdiff_subset_sdiff (subset_univ S) Subset.rfl))
      (fun U _ => mem_filter.mpr ⟨mem_univ _, subset_union_left⟩)
      (fun S hS => union_sdiff_of_subset (mem_filter.mp hS).2)
      (fun U hU =>
        union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp hU)))
      fun S hS => ?_
    have hcard : S.card = T.card + (S \ T).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right,
        union_sdiff_of_subset (mem_filter.mp hS).2]
    rw [hcard, pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hinner, sum_powerset_pow_card, show (1 : ℝ) + -ρ = 1 - ρ by ring]

/-- Positivity of `noiseOp` for `0 ≤ ρ ≤ 1`. -/
theorem noiseOp_nonneg (D : ∀ i, FinDist ℝ (Ω i)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (∀ i, Ω i) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ∀ i, Ω i) :
    0 ≤ noiseOp D ρ f x := by
  rw [noiseOp_eq_resampling]
  exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hρ0 _)
    (pow_nonneg (by linarith) _)) ((FinDist.pi D).expect_nonneg fun _ => hf _)

/-- Pointwise triangle inequality `|T_ρ f(x)| ≤ T_ρ |f|(x)` for `0 ≤ ρ ≤ 1`. -/
theorem abs_noiseOp_le (D : ∀ i, FinDist ℝ (Ω i)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    |noiseOp D ρ f x| ≤ noiseOp D ρ (fun y => |f y|) x := by
  have hpos : 0 ≤ noiseOp D ρ (fun y => |f y| + (-1) * f y) x :=
    noiseOp_nonneg D hρ0 hρ1 (fun y => by linarith [le_abs_self (f y)]) x
  have hneg : 0 ≤ noiseOp D ρ (fun y => |f y| + f y) x :=
    noiseOp_nonneg D hρ0 hρ1 (fun y => by linarith [neg_le_abs (f y)]) x
  rw [noiseOp_add, noiseOp_const_mul] at hpos
  rw [noiseOp_add] at hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 7. Coordinate influences, low-degree influences, and convexity -/

/-- The **influence** `Inf_i(f) = E_{x_{-i}}[Var_{x_i}[f(x)]]` of coordinate `i` on `f`
[MosselODonnellOleszkiewicz2010, Section 3.1]; [ODonnell2014, Definition 8.22, Proposition 8.24];
Mossel (2010, Eq. (1)); Raghavendra (2009 Thesis, Definition 3.4.4). -/
@[expose] noncomputable def influence (D : ∀ i, FinDist ℝ (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : ℝ :=
  (FinDist.pi D).expect fun x => (D i).variance fun a => f (Function.update x i a)

theorem influence_nonneg (D : ∀ i, FinDist ℝ (Ω i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    0 ≤ influence D i f :=
  (FinDist.pi D).expect_nonneg fun _ => FinDist.variance_nonneg _ _

scoped grind_pattern influence_nonneg => influence D i f

/-- Efron-Stein formula for coordinate influence: `Inf_i(f) = ∑_{S ∋ i} E[(f^{=S})²]`
[ODonnell2014, Proposition 8.23, Proposition 8.36]. -/
theorem influence_eq_sum_efronStein (D : ∀ i, FinDist ℝ (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) :
    influence D i f =
      ∑ S with i ∈ S, (FinDist.pi D).expect fun x => efronStein D S f x ^ 2 := by
  have hvar : influence D i f = (FinDist.pi D).expect (fun x => f x ^ 2) -
      (FinDist.pi D).expect (fun x => condExpect D (univ.erase i) f x ^ 2) := by
    rw [← expect_condExpect D (univ.erase i) (fun y => f y ^ 2), ← FinDist.expect_sub, influence]
    exact (FinDist.pi D).expect_congr fun _ => by
      rw [FinDist.variance_eq_expect_sq_sub_sq, condExpect_erase, condExpect_erase]
  have hpow : (univ.erase i).powerset = univ.filter (fun S : Finset ι => i ∉ S) :=
    Finset.ext fun _ => by simp [subset_iff]
  have hsq_ce : (FinDist.pi D).expect (fun x => condExpect D (univ.erase i) f x ^ 2) =
      ∑ S with i ∉ S, (FinDist.pi D).expect fun x => efronStein D S f x ^ 2 := by
    simp_rw [condExpect_eq_sum_efronStein, hpow, sq, sum_mul, mul_sum, FinDist.expect_sum]
    exact sum_congr rfl fun S hS =>
      sum_eq_single S (fun _ _ hTS => expect_efronStein_mul_of_ne D hTS.symm f f) (absurd hS)
  rw [hvar, expect_sq_eq_sum_efronStein, hsq_ce,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i ∈ S)]
  ring

/-- Fourier formula for coordinate influence: `Inf_i(f) = ∑_{σ_i ≠ 0} f̂(σ)²`
[MosselODonnellOleszkiewicz2010, Proposition 3.5]. -/
theorem influence_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence (fun j => (P j).dist) i f = ∑ σ with σ i ≠ 0, fourierCoeff E f σ ^ 2 := by
  rw [influence_eq_sum_efronStein]
  simp_rw [expect_efronStein_sq_eq_sum_fourierCoeff E]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun σ : ∀ j, Fin ((E j).dim + 1) => σ i ≠ 0)
    (t := univ.filter fun S : Finset ι => i ∈ S) (g := multiSupport)
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, mem_multiSupport.mpr (mem_filter.mp hσ).2⟩)]
  refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨mem_multiSupport.mp (h ▸ (mem_filter.mp hS).2), h⟩, fun h => h.2⟩

/-- Coordinate influence is bounded above by total variance. -/
theorem influence_le_variance (D : ∀ i, FinDist ℝ (Ω i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence D i f ≤ (FinDist.pi D).variance f := by
  rw [influence_eq_sum_efronStein, variance_eq_sum_efronStein]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, ne_empty_iff_nonempty.mpr ⟨i, (mem_filter.mp hS).2⟩⟩)
    fun _ _ _ => (FinDist.pi D).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern influence_le_variance => influence D i f

/-- The **degree-`k` low-degree influence** `Inf_i^{≤ k}(f) = ∑_{i ∈ S, |S| ≤ k} E[(f^{=S})²]`
[MosselODonnellOleszkiewicz2010, Definition 3.7]. -/
@[expose] noncomputable def lowDegInfluence (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : ℝ :=
  ∑ S with i ∈ S ∧ S.card ≤ k, (FinDist.pi D).expect fun x => efronStein D S f x ^ 2

theorem lowDegInfluence_nonneg (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : 0 ≤ lowDegInfluence D k i f :=
  sum_nonneg fun _ _ => (FinDist.pi D).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern lowDegInfluence_nonneg => lowDegInfluence D k i f

/-- Fourier formula for low-degree influence: `Inf_i^{≤ k}(f) = ∑_{σ_i ≠ 0, |σ| ≤ k} f̂(σ)²`. -/
theorem lowDegInfluence_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (k : ℕ) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    lowDegInfluence (fun j => (P j).dist) k i f =
      ∑ σ with σ i ≠ 0 ∧ multiDeg σ ≤ k, fourierCoeff E f σ ^ 2 := by
  rw [lowDegInfluence]
  simp_rw [expect_efronStein_sq_eq_sum_fourierCoeff E]
  rw [← sum_fiberwise_of_maps_to
    (s := univ.filter fun σ : ∀ j, Fin ((E j).dim + 1) => σ i ≠ 0 ∧ multiDeg σ ≤ k)
    (t := univ.filter fun S : Finset ι => i ∈ S ∧ S.card ≤ k) (g := multiSupport)
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, mem_multiSupport.mpr (mem_filter.mp hσ).2.1,
      (mem_filter.mp hσ).2.2⟩)]
  refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  have hS' := (mem_filter.mp hS).2
  exact ⟨fun h => ⟨⟨mem_multiSupport.mp (h ▸ hS'.1),
    show (multiSupport σ).card ≤ k from h ▸ hS'.2⟩, h⟩, fun h => h.2⟩

/-- Monotonicity of low-degree influence in the degree cutoff `k`. -/
theorem lowDegInfluence_mono (D : ∀ i, FinDist ℝ (Ω i)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (i : ι) (f : (∀ j, Ω j) → ℝ) :
    lowDegInfluence D k₁ i f ≤ lowDegInfluence D k₂ i f :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1,
      (mem_filter.mp hS).2.2.trans hk⟩)
    fun _ _ _ => (FinDist.pi D).expect_nonneg fun _ => sq_nonneg _

/-- Low-degree influence is at most full coordinate influence. -/
theorem lowDegInfluence_le_influence (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : lowDegInfluence D k i f ≤ influence D i f := by
  rw [lowDegInfluence, influence_eq_sum_efronStein]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩)
    fun _ _ _ => (FinDist.pi D).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern lowDegInfluence_le_influence => lowDegInfluence D k i f

/-- Noise smoothing shrinks coordinate influences whenever `|ρ| ≤ 1`. -/
theorem influence_noiseOp_le (D : ∀ i, FinDist ℝ (Ω i)) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence D i (noiseOp D ρ f) ≤ influence D i f := by
  rw [influence_eq_sum_efronStein, influence_eq_sum_efronStein]
  refine sum_le_sum fun S _ => ?_
  simp_rw [efronStein_noiseOp, mul_pow, FinDist.expect_const_mul]
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
  have hpow : (ρ ^ S.card) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_one₀ (sq_nonneg ρ) hsq
  exact mul_le_of_le_one_left ((FinDist.pi D).expect_nonneg fun _ => sq_nonneg _) hpow

/-- Sum of low-degree influences is at most `k * Var[f]`
[MosselODonnellOleszkiewicz2010, Proposition 3.8]. -/
theorem sum_lowDegInfluence_le (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) (f : (∀ j, Ω j) → ℝ) :
    ∑ i, lowDegInfluence D k i f ≤ (k : ℝ) * (FinDist.pi D).variance f := by
  simp only [lowDegInfluence, sum_filter]
  rw [sum_comm, variance_eq_sum_efronStein, mul_sum, sum_filter]
  refine sum_le_sum fun S _ => ?_
  have hnn := (FinDist.pi D).expect_nonneg fun x => sq_nonneg (efronStein D S f x)
  by_cases hSk : S.card ≤ k
  · simp only [hSk, and_true, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul]
    split_ifs with hS0
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSk) hnn
    · simp [not_not.mp hS0]
  · simp only [hSk, and_false, ↓reduceIte, sum_const_zero]
    split_ifs <;> positivity

/-- Elementary calculus bound `m * (1 - ε)^(2m) ≤ 1 / (2 * e * ε)` for `0 < ε ≤ 1`. -/
private theorem nat_mul_one_sub_pow_two_mul_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    (m : ℝ) * (1 - ε) ^ (2 * m) ≤ 1 / (2 * Real.exp 1 * ε) := by
  have hle1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hpow : (1 - ε) ^ (2 * m) ≤ Real.exp (-(2 * (m : ℝ) * ε)) := by
    have h1 := pow_le_pow_left₀ (by linarith) hle1 (2 * m)
    rw [← Real.exp_natCast_mul] at h1
    have heq : ((2 * m : ℕ) : ℝ) * (-ε) = -(2 * (m : ℝ) * ε) := by
      push_cast
      ring
    simpa [heq] using h1
  have hle2 : 2 * (m : ℝ) * ε ≤ Real.exp (2 * (m : ℝ) * ε - 1) := by
    linarith [Real.add_one_le_exp (2 * (m : ℝ) * ε - 1)]
  have hprod : 2 * (m : ℝ) * ε * Real.exp (-(2 * (m : ℝ) * ε)) ≤ (Real.exp 1)⁻¹ := by
    have h2 := mul_le_mul_of_nonneg_right hle2 (Real.exp_pos (-(2 * (m : ℝ) * ε))).le
    rwa [← Real.exp_add, show 2 * (m : ℝ) * ε - 1 + -(2 * (m : ℝ) * ε) = -1 by ring,
      Real.exp_neg 1] at h2
  have hbound := (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * m * ε)).trans hprod
  rw [le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le
  rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h3
  linarith

/-- Sum of smoothed influences with the `1 / (2 * e * ε)` bound
(Raghavendra 2009 Thesis, Lemma 3.0.2). -/
theorem sum_influence_noiseOp_le_exp (D : ∀ i, FinDist ℝ (Ω i)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (f : (∀ j, Ω j) → ℝ) :
    ∑ i, influence D i (noiseOp D (1 - ε) f) ≤
      (FinDist.pi D).variance f / (2 * Real.exp 1 * ε) := by
  simp only [influence_eq_sum_efronStein, efronStein_noiseOp, mul_pow, FinDist.expect_const_mul,
    sum_filter]
  rw [sum_comm, variance_eq_sum_efronStein, sum_div, sum_filter]
  refine sum_le_sum fun S _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← pow_mul,
    mul_comm S.card 2, ← mul_assoc]
  by_cases hS : S = ∅
  · simp [hS]
  · rw [ite_eq_left hS, div_eq_mul_inv]
    have hnn := (FinDist.pi D).expect_nonneg fun x => sq_nonneg (efronStein D S f x)
    have hc := nat_mul_one_sub_pow_two_mul_le hε0 hε1 S.card
    rw [one_div] at hc
    exact (mul_le_mul_of_nonneg_right hc hnn).trans_eq (mul_comm _ _)

/-- **Convexity of influences** (Raghavendra 2009 Thesis, Proposition 3.0.13): for any finite
distribution `μ` over functions `F : κ → (∀ j, Ω j) → ℝ`, the influence of the expectation is
at most the expected influence. -/
theorem influence_expect_le {κ : Type*} [Fintype κ] (D : ∀ i, FinDist ℝ (Ω i))
    (μ : FinDist ℝ κ) (i : ι) (F : κ → (∀ j, Ω j) → ℝ) :
    influence D i (fun x => μ.expect fun t => F t x) ≤
      μ.expect fun t => influence D i (F t) := by
  simp only [influence_eq_sum_efronStein]
  rw [FinDist.expect_sum]
  refine sum_le_sum fun S _ => ?_
  have hefron (x : ∀ j, Ω j) :
      efronStein D S (fun y => μ.expect fun t => F t y) x =
        μ.expect fun t => efronStein D S (F t) x := by
    simp only [FinDist.expect, efronStein_sum, efronStein_const_mul]
  have hcomm : μ.expect (fun t => (FinDist.pi D).expect fun x => efronStein D S (F t) x ^ 2) =
      (FinDist.pi D).expect fun x => μ.expect fun t => efronStein D S (F t) x ^ 2 := by
    simp only [FinDist.expect, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hefron, hcomm]
  exact (FinDist.pi D).expect_mono fun x =>
    μ.sq_expect_le_expect_sq (fun t => efronStein D S (F t) x)

/-! ### 8. Vector-valued variance, influences, and noise smoothing -/

/-- Total variance `∑ r, Var[F_r]` of a vector-valued function `F : (∀ i, Ω i) → Fin d → ℝ`
(Mossel 2010, Definition 3.10; Raghavendra 2009 Thesis, Section 3.4.5). -/
@[expose] noncomputable def vecVariance (D : ∀ i, FinDist ℝ (Ω i)) {d : ℕ}
    (F : (∀ i, Ω i) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, (FinDist.pi D).variance fun x => F x r

/-- Coordinate influence `Inf_i(F) = ∑ r, Inf_i(F_r)` of a vector-valued function
(Mossel 2010, Definition 3.1; Raghavendra 2009 Thesis, Section 3.4.5). -/
@[expose] noncomputable def vecInfluence (D : ∀ i, FinDist ℝ (Ω i)) (i : ι) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, influence D i fun x => F x r

/-- Low-degree coordinate influence `Inf_i^{≤ k}(F) = ∑ r, Inf_i^{≤ k}(F_r)`. -/
@[expose] noncomputable def vecLowDegInfluence (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) (i : ι)
    {d : ℕ} (F : (∀ j, Ω j) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, lowDegInfluence D k i fun x => F x r

/-- Coordinatewise Bonami-Beckner noise operator on vector-valued functions. -/
@[expose] noncomputable def vecNoiseOp (D : ∀ i, FinDist ℝ (Ω i)) (ρ : ℝ) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) (x : ∀ j, Ω j) (r : Fin d) : ℝ :=
  noiseOp D ρ (fun y => F y r) x

theorem vecVariance_nonneg (D : ∀ i, FinDist ℝ (Ω i)) {d : ℕ}
    (F : (∀ i, Ω i) → Fin d → ℝ) : 0 ≤ vecVariance D F :=
  sum_nonneg fun _ _ => FinDist.variance_nonneg _ _

scoped grind_pattern vecVariance_nonneg => vecVariance D F

theorem vecInfluence_nonneg (D : ∀ i, FinDist ℝ (Ω i)) (i : ι) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) : 0 ≤ vecInfluence D i F :=
  sum_nonneg fun _ _ => influence_nonneg _ _ _

scoped grind_pattern vecInfluence_nonneg => vecInfluence D i F

/-- Sum of low-degree vector influences is at most `k * vecVariance D F`. -/
theorem sum_vecLowDegInfluence_le (D : ∀ i, FinDist ℝ (Ω i)) (k : ℕ) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) :
    ∑ i, vecLowDegInfluence D k i F ≤ (k : ℝ) * vecVariance D F := by
  simp only [vecLowDegInfluence, vecVariance, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun r _ => sum_lowDegInfluence_le D k fun x => F x r

/-- Sum of smoothed vector influences with the `1 / (2 * e * ε)` bound
(Raghavendra 2009 Thesis, Lemma 3.0.2). -/
theorem sum_vecInfluence_vecNoiseOp_le_exp (D : ∀ i, FinDist ℝ (Ω i)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {d : ℕ} (F : (∀ j, Ω j) → Fin d → ℝ) :
    ∑ i, vecInfluence D i (vecNoiseOp D (1 - ε) F) ≤
      vecVariance D F / (2 * Real.exp 1 * ε) := by
  simp only [vecInfluence, vecNoiseOp, vecVariance, sum_div]
  rw [sum_comm]
  exact sum_le_sum fun r _ => sum_influence_noiseOp_le_exp D hε0 hε1 fun x => F x r

/-- Convexity of vector-valued influences (Raghavendra 2009 Thesis, Proposition 3.0.13). -/
theorem vecInfluence_expect_le {κ : Type*} [Fintype κ] (D : ∀ i, FinDist ℝ (Ω i))
    (μ : FinDist ℝ κ) (i : ι) {d : ℕ} (F : κ → (∀ j, Ω j) → Fin d → ℝ) :
    vecInfluence D i (fun x r => μ.expect fun t => F t x r) ≤
      μ.expect fun t => vecInfluence D i (F t) := by
  simp only [vecInfluence]
  rw [FinDist.expect_sum]
  exact sum_le_sum fun r _ => influence_expect_le D μ i fun t x => F t x r

/-- A nonnegative vector-valued function with coordinate sum at most `1` (in particular, taking
values in the probability simplex `Δ_d`) has total vector variance at most `1`
(sharpening Raghavendra 2009 Thesis, Proposition 3.0.14). -/
theorem vecVariance_le_one_of_mem_simplex (D : ∀ i, FinDist ℝ (Ω i)) {d : ℕ}
    {F : (∀ j, Ω j) → Fin d → ℝ}
    (hnn : ∀ x r, 0 ≤ F x r) (hsum : ∀ x, ∑ r : Fin d, F x r ≤ 1) :
    vecVariance D F ≤ 1 := by
  have hle (x : ∀ j, Ω j) (r : Fin d) : F x r ≤ 1 :=
    (single_le_sum (fun s _ => hnn x s) (mem_univ r)).trans (hsum x)
  calc vecVariance D F
      ≤ ∑ r : Fin d, (FinDist.pi D).expect fun x => F x r ^ 2 :=
        sum_le_sum fun r _ => by
          rw [FinDist.variance_eq_expect_sq_sub_sq]
          linarith [sq_nonneg ((FinDist.pi D).expect fun x => F x r)]
    _ ≤ ∑ r : Fin d, (FinDist.pi D).expect fun x => F x r :=
        sum_le_sum fun r _ => (FinDist.pi D).expect_mono fun x => by
          nlinarith [hnn x r, hle x r]
    _ = (FinDist.pi D).expect (fun x => ∑ r : Fin d, F x r) := (FinDist.expect_sum _ _ _).symm
    _ ≤ (FinDist.pi D).expect (fun _ => (1 : ℝ)) := (FinDist.pi D).expect_mono hsum
    _ = 1 := (FinDist.pi D).expect_const 1

end ProductBasis

end Cslib.Probability.ProductSpace
