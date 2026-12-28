/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
public import CslibFrontier.Languages.Probabilistic.Iteration

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Exact-Rational Gram-Schmidt and Certified Strict-PPT `SampleD` Coordinate Engine

This module provides a polymorphic strict-PPT lattice discrete Gaussian sampler over any real
inner product space `E` equipped with an exact-rational Gram matrix `G_{i, j} = ⟪B_i, B_j⟫` and
center inner products `h_i = ⟪B_i, c⟫`:

1. **Non-recursive exact-rational Gram-Schmidt via `ratSolve` (`gramSchmidtCoeffsViaSolve`):**
   Solves each leading principal Gram system `G_{<k, <k} * alpha = G_{<k, k}` independently via
   `Cslib.LinearAlgebra.ratSolve` (`BareissElimination` / `RationalElimination`) to produce
   squared Gram-Schmidt norms `d_k = ‖b*_k‖²`, upper-triangular coefficients
   `mu_{k, j} = ⟪b*_k, B_j⟫ / d_k`, and initial center projections `beta_k = ⟪b*_k, c⟫ / d_k` in
   deterministic polynomial time (`computableInPolyTime_gramSchmidtCoeffsViaSolve`).
2. **Certified strict-PPT descending Klein-GPV coordinate loop (`pptSampleDCoords`):**
   Iterates `sampleZ` (`DiscreteGaussian1D`) from `k = m - 1` down to `0` updating
   `c_k = beta_k - ∑_{j > k} mu_{k, j} * a_j`. Proves unconditional strict-PPT realization
   (`@[program_certificate] isPPTOn_pptSampleDCoords`), exact `CloseTo` closeness to
   `ZLattice.discreteGaussian` (`closeTo_pptSampleDCoords_discreteGaussian`) reusing
   `Cslib.Crypto.sampleDOneDimErr`, and an unconditional Pythagorean Euclidean norm bound
   (`mem_support_pptSampleDCoords_norm_sq_le`).

## Relationship to `SampleDPolyTime`

`CslibFrontier/Crypto/Computational/Lattice/SampleDPolyTime.lean` provides certified strict-PPT
Klein-GPV `SampleD` specialized to integer-column bases in standard Euclidean space
`EuclideanSpace ℝ (Fin m)` and defines the canonical 1D `sampleZ` error expression
`Cslib.Crypto.sampleDOneDimErr`, which this module reuses directly. In contrast, MP12 perturbation
sampling ([MicciancioPeikert2012]; numbering below follows the customary IACR ePrint 2011/501
Section 5.4, whose full text was not inspected locally per `manual/sources.md`) requires sampling
on `ℤ^m` under the rational ellipsoidal metric `⟪x, y⟫ = xᵀ Σ_p⁻¹ y`
(`Cslib.ForMathlib.Matrix.MetricVec hM`) without computing irrational square roots `√Σ_p⁻¹`, and
requires an unconditional zero-truncation Pythagorean support norm bound
(`mem_support_pptSampleDCoords_norm_sq_le`). This module supplies that polymorphic rational-Gram
engine for both `pptSamplePerturbation` and `pptSampleGadgetCoset`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.encIntList`, `Cslib.Crypto.LWE.Trapdoor.encRatList`,
  `Cslib.Crypto.LWE.Trapdoor.encNatList`: named framed list encodings.
* `Cslib.Crypto.LWE.Trapdoor.GramSchmidtData`, `Cslib.Crypto.LWE.Trapdoor.gsSolveAlpha`,
  `Cslib.Crypto.LWE.Trapdoor.gramSchmidtCoeffsViaSolve`: rational Gram-Schmidt via `ratSolve`.
* `Cslib.Crypto.LWE.Trapdoor.SampleDCoordsInput`, `Cslib.Crypto.LWE.Trapdoor.sampleDCoordsStep`,
  `Cslib.Crypto.LWE.Trapdoor.pptSampleDCoords`: descending strict-PPT Klein-GPV coordinate sampler.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_gramSchmidtCoeffsViaSolve`,
  `Cslib.Crypto.LWE.Trapdoor.gramSchmidtCoeffsViaSolve_spec`: polynomial-time certification and
  exact correctness of `gramSchmidtCoeffsViaSolve`.
* `Cslib.Crypto.LWE.Trapdoor.isPPTOn_pptSampleDCoords`: unconditional uniform strict-PPT
  certificate for `pptSampleDCoords`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_pptSampleDCoords_discreteGaussian`: statistical closeness of
  `pptSampleDCoords` to `ZLattice.discreteGaussian`.
* `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSampleDCoords_norm_sq_le`: unconditional Pythagorean
  norm bound on every supported output.

## References

* [P. N. Klein, *Finding the closest lattice vector when it's unusually close*][Klein2000].
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008] (customarily Section 4.1).
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Section 5.4).
* Reuses `Cslib.Crypto.sampleDOneDimErr`, `Cslib.Crypto.sampleDOneDimErr_nonneg`, and
  `Cslib.Crypto.one_le_sampleDOneDimErr_zero` from
  `CslibFrontier/Crypto/Computational/Lattice/SampleDPolyTime.lean` (authored by Samuel Schlesinger
  and Phillipp Schoppmann), `CslibFrontier/Algorithms/LatticeReduction/SampleD.lean` (Abdulrahman
  Diaa), `CslibFrontier/Computability/Probabilistic/DiscreteGaussian1D.lean` (Mayank Rathee), and
  `CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto Cslib.Algorithms.LatticeReduction
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix
open scoped Cslib.LinearAlgebra.RatTable

/-! ### Reusable named list encodings -/

/-- Framed list encoding of signed binary integers (`encList encIntBin`). -/
abbrev encIntList : List ℤ ↪ List Bool :=
  encList encIntBin

/-- Framed list encoding of binary rationals (`encList encRat`). -/
abbrev encRatList : List ℚ ↪ List Bool :=
  encList encRat

/-- Framed list encoding of binary naturals (`encList encNat`). -/
abbrev encNatList : List ℕ ↪ List Bool :=
  encList encNat

/-! ### 1. Exact-rational Gram-Schmidt via `ratSolve` -/

/-- Precomputed exact-rational Gram-Schmidt data for an `m`-dimensional inner product space:
squared norms `d_k = ‖b*_k‖²`, upper-triangular projection matrix `mu_{k, j} = ⟪b*_k, B_j⟫ / d_k`,
and initial center projections `beta_k = ⟪b*_k, c_0⟫ / d_k`. -/
@[ext]
structure GramSchmidtData where
  /-- Dimension `m` of the lattice basis. -/
  dim : ℕ
  /-- Squared Gram-Schmidt norms `d_0, ..., d_{m - 1}`. -/
  sqNorms : List ℚ
  /-- `m × m` rational projection table with `(k, j)` entry `⟪b*_k, B_j⟫ / d_k`. -/
  mu : RatTable
  /-- Initial center projections `beta_k = ⟪b*_k, c_0⟫ / d_k`. -/
  initCenter : List ℚ
  deriving DecidableEq, Repr

namespace GramSchmidtData

/-- Framing encoding of `GramSchmidtData`: unary dimension, binary rational lists and table. -/
enc_structure enc : GramSchmidtData where
  dim : encUnary, sqNorms : encRatList, mu : RatTable.enc, initCenter : encRatList

end GramSchmidtData

open scoped GramSchmidtData

/-- Solve the `k × k` leading principal Gram system `G_{<k, <k} * alpha = G_{<k, k}` via
`Cslib.LinearAlgebra.ratSolve`. -/
@[expose] def gsSolveAlpha (G : RatTable) (k : ℕ) : List ℚ :=
  let subG : RatTable := RowTable.tabulate k k fun i j => G.entry i j
  let rhs : List ℚ := (List.range k).map fun i => G.entry i k
  (ratSolve ⟨subG, rhs⟩).solution.getD []

/-- Non-recursive exact-rational Gram-Schmidt data computed from a Gram matrix `G` and center
inner-product list `h` via `Cslib.LinearAlgebra.ratSolve`. -/
@[expose] def gramSchmidtCoeffsViaSolve (G : RatTable) (h : List ℚ) : GramSchmidtData :=
  let m := G.numRows
  let alphas : List (List ℚ) := (List.range m).map (gsSolveAlpha G)
  let sqNorms : List ℚ := (List.range m).map fun k =>
    let alpha := alphas.getD k []
    G.entry k k - ((List.range k).map fun i => alpha.getD i 0 * G.entry i k).sum
  let mu : RatTable := RowTable.tabulate m m fun k j =>
    let alpha := alphas.getD k []
    let dk := sqNorms.getD k 0
    (G.entry k j - ((List.range k).map fun i => alpha.getD i 0 * G.entry i j).sum) / dk
  let initCenter : List ℚ := (List.range m).map fun k =>
    let alpha := alphas.getD k []
    let dk := sqNorms.getD k 0
    (h.getD k 0 - ((List.range k).map fun i => alpha.getD i 0 * h.getD i 0).sum) / dk
  ⟨m, sqNorms, mu, initCenter⟩

section GSPolyTime
attribute [local irreducible] encRat encIntBin encNat encUnary RatTable.enc
  GramSchmidtData.enc LinearSystemInput.enc LinearSolveResult.enc

@[local fun_prop]
private theorem computableInPolyTime_gsSolveAlpha :
    ComputableInPolyTime (fun p : RatTable × ℕ => gsSolveAlpha p.1 p.2)
      (encProd RatTable.enc encUnary) encRatList := by
  have hsub : ComputableInPolyTime
      (fun p : RatTable × ℕ => RowTable.tabulate p.2 p.2 fun i j => p.1.entry i j)
      (encProd RatTable.enc encUnary) RatTable.enc := by
    polytime [RowTable.tabulate]
  have hrhs : ComputableInPolyTime
      (fun p : RatTable × ℕ => (List.range p.2).map fun i => p.1.entry i p.2)
      (encProd RatTable.enc encUnary) encRatList := by
    polytime
  have hsys := LinearSystemInput.enc_mk_polyTime hsub hrhs
  have hsol := LinearSolveResult.enc_solution_polyTime (ratSolve_computableInPolyTime.comp hsys)
  exact ComputableInPolyTime.optionGetDWithInput hsol (ComputableInPolyTime.const [])

/-- `gramSchmidtCoeffsViaSolve` is uniformly computable in deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gramSchmidtCoeffsViaSolve :
    ComputableInPolyTime (fun p : RatTable × List ℚ => gramSchmidtCoeffsViaSolve p.1 p.2)
      (encProd RatTable.enc encRatList) GramSchmidtData.enc := by
  have hsq : ComputableInPolyTime
      (fun p : RatTable × List ℚ => (gramSchmidtCoeffsViaSolve p.1 p.2).sqNorms)
      (encProd RatTable.enc encRatList) encRatList := by
    unfold gramSchmidtCoeffsViaSolve
    polytime
  have hmu : ComputableInPolyTime
      (fun p : RatTable × List ℚ => (gramSchmidtCoeffsViaSolve p.1 p.2).mu)
      (encProd RatTable.enc encRatList) RatTable.enc := by
    unfold gramSchmidtCoeffsViaSolve
    polytime [RowTable.tabulate]
  have hinit : ComputableInPolyTime
      (fun p : RatTable × List ℚ => (gramSchmidtCoeffsViaSolve p.1 p.2).initCenter)
      (encProd RatTable.enc encRatList) encRatList := by
    unfold gramSchmidtCoeffsViaSolve
    polytime
  exact GramSchmidtData.enc_mk_polyTime (by polytime) hsq hmu hinit

end GSPolyTime

private theorem gsSolveAlpha_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (G : RatTable) (hG : ∀ i j : Fin m, (G.entry i.val j.val : ℝ) = ⟪B i, B j⟫) (k : Fin m) :
    let alpha := gsSolveAlpha G k.val
    B k - ∑ i : Fin k.val, (alpha.getD i.val 0 : ℝ) • B ⟨i.val, i.isLt.trans k.isLt⟩ =
      gramSchmidt ℝ B k := by
  intro alpha
  let Mk : _root_.Matrix (Fin k.val) (Fin k.val) ℚ := fun i j => G.entry i.val j.val
  let Bk : Fin k.val → E := fun i => B ⟨i.val, i.isLt.trans k.isLt⟩
  have hBk_li : LinearIndependent ℝ Bk :=
    hB.comp (fun i : Fin k.val => ⟨i.val, i.isLt.trans k.isLt⟩)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hMk_map : Mk.map (Rat.cast : ℚ → ℝ) = _root_.Matrix.gram ℝ Bk := by
    ext i j
    exact hG ⟨i.val, i.isLt.trans k.isLt⟩ ⟨j.val, j.isLt.trans k.isLt⟩
  have hMk_det : Mk.det ≠ 0 := by
    intro h0
    have hR : (_root_.Matrix.gram ℝ Bk).det = 0 := by
      rw [← hMk_map, show Mk.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix Mk from rfl,
        ← RingHom.map_det, h0, map_zero]
    exact (_root_.Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hBk_li) hR
  have htab : RowTable.tabulate k.val k.val (fun i j => G.entry i j) = RowTable.ofMatrix Mk := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_ofMatrix _) rfl rfl fun i hi j hj => ?_
    simp only [RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hi hj
    rw [RowTable.entry_tabulate_of_lt _ hi hj]
    simp [RowTable.ofMatrix, RowTable.entry, List.getD_eq_getElem?_getD, hi, hj, Mk]
  have hsol := ratSolve_ofMatrix_eq_inv_mulVec Mk hMk_det
    ((List.range k.val).map fun i => G.entry i k.val)
  have hmul : ∀ i : Fin k.val,
      ∑ j : Fin k.val, G.entry i.val j.val * alpha.getD j.val 0 = G.entry i.val k.val := by
    intro i
    have hvec : (fun j : Fin k.val => alpha.getD j.val 0) =
        Mk⁻¹ *ᵥ fun r : Fin k.val =>
          ((List.range k.val).map fun t => G.entry t k.val).getD r.val 0 := by
      funext j
      simp [alpha, gsSolveAlpha, htab, hsol, List.getD_eq_getElem?_getD]
    have hmul' := congrFun (by
      rw [hvec, _root_.Matrix.mulVec_mulVec,
        _root_.Matrix.mul_nonsing_inv Mk (isUnit_iff_ne_zero.mpr hMk_det),
        _root_.Matrix.one_mulVec] :
      Mk *ᵥ (fun j : Fin k.val => alpha.getD j.val 0) = _) i
    simpa [_root_.Matrix.mulVec, dotProduct, Mk, List.getD_eq_getElem?_getD, i.isLt] using hmul'
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [sub_sub_cancel_left]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨⟨i.val, i.isLt.trans k.isLt⟩, Fin.lt_def.mpr i.isLt, rfl⟩
  · rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨i, hik, rfl⟩
    rw [real_inner_comm, inner_sub_right, inner_sum]
    have hcast := congrArg (Rat.cast (K := ℝ)) (hmul ⟨i.val, Fin.lt_def.mp hik⟩)
    push_cast at hcast
    simp_rw [inner_smul_right, ← hG _ _, mul_comm (alpha.getD _ 0 : ℝ)]
    rw [hcast, sub_self]

/-- Correctness of `gramSchmidtCoeffsViaSolve` for any linearly independent family `B` in any
real inner product space `E` whose Gram matrix and center inner products agree with `(G, h)`. -/
theorem gramSchmidtCoeffsViaSolve_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B) (c : E)
    (G : RatTable) (hG_rows : G.numRows = m) (h : List ℚ)
    (hG : ∀ i j : Fin m, (G.entry i.val j.val : ℝ) = ⟪B i, B j⟫)
    (hh : ∀ i : Fin m, (h.getD i.val 0 : ℝ) = ⟪B i, c⟫) :
    let gs := gramSchmidtCoeffsViaSolve G h
    gs.dim = m ∧
    (∀ k : Fin m, (gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2) ∧
    (∀ k j : Fin m, (gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2) ∧
    (∀ k : Fin m, (gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2) := by
  intro gs
  have hdk (k : Fin m) : (gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2 := by
    have hklt : k.val < G.numRows := hG_rows ▸ k.isLt
    simp only [gs, gramSchmidtCoeffsViaSolve, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hklt, Option.map_some, Option.getD_some, List.sum_map_range]
    push_cast
    have hinner : ⟪gramSchmidt ℝ B k, B k⟫ = ‖gramSchmidt ℝ B k‖ ^ 2 := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using inner_gramSchmidt_self_right (𝕜 := ℝ) B k
    rw [← hinner, ← gsSolveAlpha_spec B hB G hG k, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, ← hG _ _]
    rfl
  refine ⟨hG_rows, hdk, fun k j => ?_, fun k => ?_⟩
  · have hklt : k.val < G.numRows := hG_rows ▸ k.isLt
    have hjlt : j.val < G.numRows := hG_rows ▸ j.isLt
    rw [← hdk k]
    simp only [gs, gramSchmidtCoeffsViaSolve, RowTable.entry_tabulate_of_lt _ hklt hjlt,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt, Option.map_some,
      Option.getD_some, Rat.cast_div]
    congr 1
    rw [List.sum_map_range]
    push_cast
    rw [← gsSolveAlpha_spec B hB G hG k, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, ← hG _ _]
    rfl
  · have hklt : k.val < G.numRows := hG_rows ▸ k.isLt
    rw [← hdk k]
    simp only [gs, gramSchmidtCoeffsViaSolve, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hklt, Option.map_some, Option.getD_some, Rat.cast_div]
    congr 1
    rw [List.sum_map_range]
    push_cast
    rw [← gsSolveAlpha_spec B hB G hG k, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, ← hh _]
    rfl

/-! ### 2. Certified strict-PPT descending Klein-GPV coordinate engine -/

/-- Input specification for the certified strict-PPT Klein-GPV coordinate sampler
`pptSampleDCoords`. -/
@[ext]
structure SampleDCoordsInput where
  /-- Precomputed rational Gram-Schmidt data `(m, d, mu, beta)`. -/
  gs : GramSchmidtData
  /-- Rational squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier `t` for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision `prec` for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` for `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace SampleDCoordsInput

/-- Framing encoding of `SampleDCoordsInput`. -/
enc_structure enc : SampleDCoordsInput where
  gs : GramSchmidtData.enc, sSq : encRat, tail : encUnary, prec : encUnary, maxTrials : encUnary

end SampleDCoordsInput

open scoped SampleDCoordsInput

/-- Compute the rational center `c_k = beta_k - ∑_{t < r} mu_{k, k + 1 + t} * acc[t]` at
descending step `k = m - 1 - acc.length`. -/
@[expose] def sampleDCoordsStepCenter (gs : GramSchmidtData) (acc : List ℤ) : ℚ :=
  let k := gs.dim - 1 - acc.length
  gs.initCenter.getD k 0 -
    ((List.range acc.length).map fun t => gs.mu.entry k (k + 1 + t) * (acc.getD t 0 : ℚ)).sum

/-- Total guarded squared width `sSq / d_k` at step `k`, defaulting to `1` on non-positive inputs
so `0 < sSq_k` holds unconditionally for `IsPPTOn` state-size bounds. -/
@[expose] def sampleDCoordsStepSSq (inp : SampleDCoordsInput) (acc : List ℤ) : ℚ :=
  let k := inp.gs.dim - 1 - acc.length
  let dk := inp.gs.sqNorms.getD k 0
  if dk ≤ 0 then 1 else if inp.sSq ≤ 0 then 1 else inp.sSq / dk

/-- One descending coordinate step of `pptSampleDCoords`: sample `a_k` via `sampleZ` and prepend
it to `acc`. -/
@[expose] noncomputable def sampleDCoordsStep (inp : SampleDCoordsInput) (acc : List ℤ) :
    ProbComp (List ℤ) :=
  (· :: acc) <$> sampleZ ⟨sampleDCoordsStepSSq inp acc, sampleDCoordsStepCenter inp.gs acc,
    inp.tail, inp.prec, inp.maxTrials⟩

/-- Certified strict-PPT Klein-GPV descending coordinate sampler: iterates `sampleDCoordsStep`
`inp.gs.dim` times from `[]`, returning `[a_0, ..., a_{m - 1}]`. -/
@[expose] noncomputable def pptSampleDCoords (inp : SampleDCoordsInput) : ProbComp (List ℤ) :=
  OracleComp.iterate inp.gs.dim (sampleDCoordsStep inp) []

private theorem sampleDCoordsStepSSq_pos (inp : SampleDCoordsInput) (acc : List ℤ) :
    0 < sampleDCoordsStepSSq inp acc := by
  unfold sampleDCoordsStepSSq
  dsimp only
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exact div_pos (lt_of_not_ge h2) (lt_of_not_ge h1)

section SizeBounds
attribute [local irreducible] encRat encIntBin encNat encUnary RatTable.enc
  GramSchmidtData.enc SampleDCoordsInput.enc

private theorem le_of_encUnary_length_le {n k : ℕ} (h : (encUnary n).length ≤ k) : n ≤ k := by
  simpa only [encUnary_apply, List.length_replicate] using h

private theorem abs_rat_le_of_natAbs_le {q : ℚ} {n : ℕ} (h : q.num.natAbs ≤ n) :
    |q| ≤ (n : ℚ) := by
  rw [← Rat.num_div_den q, abs_div, abs_of_pos (by exact_mod_cast q.pos : (0 : ℚ) < q.den)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast q.pos)).trans ?_
  simpa only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using (by exact_mod_cast h)

private theorem sqrt_sampleDCoordsStepSSq_le_pow (inp : SampleDCoordsInput) (acc : List ℤ) :
    Real.sqrt (sampleDCoordsStepSSq inp acc : ℝ) ≤
      ((2 ^ (SampleDCoordsInput.enc inp).length : ℕ) : ℝ) := by
  set L := (SampleDCoordsInput.enc inp).length
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← Nat.cast_pow, ← pow_mul, mul_comm L 2]
  simp only [sampleDCoordsStepSSq]
  split_ifs with h1 <;> try exact_mod_cast (Nat.one_le_two_pow (n := 2 * L))
  set dk := inp.gs.sqNorms.getD (inp.gs.dim - 1 - acc.length) 0
  have hdk : (1 : ℚ) ≤ ((2 ^ L : ℕ) : ℚ) * dk := by
    rw [← Rat.num_div_den dk, mul_div_assoc', one_le_div (by exact_mod_cast dk.pos)]
    exact (by exact_mod_cast (list_getD_rat_bounds ((GramSchmidtData.enc_sqNorms_length_le
      inp.gs).trans (SampleDCoordsInput.enc_gs_length_le inp))).2 : (dk.den : ℚ) ≤ _).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Rat.num_pos.mpr (lt_of_not_ge h1)))
  exact_mod_cast (div_le_iff₀ (lt_of_not_ge h1)).mpr (((le_abs_self inp.sSq).trans
    (abs_rat_le_of_natAbs_le ((natAbs_num_lt_two_pow_length_encRat inp.sSq).le.trans
      (Nat.pow_le_pow_right (by decide) (SampleDCoordsInput.enc_sSq_length_le inp))))).trans (by
    rw [two_mul, pow_add, Nat.cast_mul, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hdk))

private theorem sampleDCoordsStepCenter_le_pow (inp : SampleDCoordsInput) {acc : List ℤ} {r : ℕ}
    (hr : acc.length = r) (hr_lt : r < inp.gs.dim)
    (hacc : ∀ x ∈ acc, x.natAbs < 2 ^ (r * (4 * (SampleDCoordsInput.enc inp).length + 8))) :
    |(sampleDCoordsStepCenter inp.gs acc : ℝ)| ≤
      ((2 ^ (r * (4 * (SampleDCoordsInput.enc inp).length + 8) +
        2 * (SampleDCoordsInput.enc inp).length + 1) : ℕ) : ℝ) := by
  set L := (SampleDCoordsInput.enc inp).length
  set Δ := 4 * L + 8
  set idx := inp.gs.dim - 1 - acc.length
  have hL_gs := SampleDCoordsInput.enc_gs_length_le inp
  have hL_dim : inp.gs.dim ≤ L :=
    le_of_encUnary_length_le ((GramSchmidtData.enc_dim_length_le inp.gs).trans hL_gs)
  have ha : 2 ^ L ≤ 2 ^ (r * Δ + 2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Rat.cast_abs]
  refine (Rat.cast_le (K := ℝ)).mpr ((abs_sub _ _).trans ((add_le_add
    (abs_rat_le_of_natAbs_le (list_getD_rat_bounds (idx := idx)
      ((GramSchmidtData.enc_initCenter_length_le inp.gs).trans hL_gs)).1)
    (?_ : _ ≤ ((2 ^ (r * Δ + 2 * L) : ℕ) : ℚ))).trans
    (by exact_mod_cast (by rw [pow_succ]; omega :
      2 ^ L + 2 ^ (r * Δ + 2 * L) ≤ 2 ^ (r * Δ + 2 * L + 1)))))
  rw [List.sum_map_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
    ((2 ^ (r * Δ + L) : ℕ) : ℚ) fun t _ => ?_).trans ?_)
  · rw [abs_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
    have hmu := (RatTable.natAbs_num_and_den_entry_lt_two_pow_enc inp.gs.mu idx
      (idx + 1 + t.val)).1.le.trans (Nat.pow_le_pow_right (by decide)
        ((GramSchmidtData.enc_mu_length_le inp.gs).trans hL_gs))
    refine (mul_le_mul (abs_rat_le_of_natAbs_le hmu)
      (show |(acc[t.val] : ℚ)| ≤ ((2 ^ (r * Δ) : ℕ) : ℚ) from by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast (hacc _ (List.getElem_mem t.isLt)).le)
      (abs_nonneg _) (by positivity)).trans_eq (by rw [← Nat.cast_mul, ← pow_add, add_comm L])
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (acc.length : ℚ) ≤ ((2 ^ L : ℕ) : ℚ) from by
        exact_mod_cast (show acc.length ≤ L by omega).trans (Nat.lt_two_pow_self (n := L)).le)
      (by positivity)).trans_eq
      (by rw [← Nat.cast_mul, ← pow_add, show L + (r * Δ + L) = r * Δ + 2 * L by omega])

private theorem sampleDCoordsStep_support_bound (inp : SampleDCoordsInput) {acc next : List ℤ}
    {r : ℕ} (hr : acc.length = r) (hr_lt : r < inp.gs.dim)
    (hacc : ∀ x ∈ acc, x.natAbs < 2 ^ (r * (4 * (SampleDCoordsInput.enc inp).length + 8)))
    (hnext : next ∈ (ProbComp.eval (sampleDCoordsStep inp acc)).support) :
    next.length = r + 1 ∧
    ∀ x ∈ next, x.natAbs < 2 ^ ((r + 1) * (4 * (SampleDCoordsInput.enc inp).length + 8)) := by
  set L := (SampleDCoordsInput.enc inp).length
  set Δ := 4 * L + 8
  simp only [sampleDCoordsStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
  obtain ⟨a, ha, rfl⟩ := hnext
  have hreal := mem_support_sampleZ_abs_sub_le _ (sampleDCoordsStepSSq_pos inp acc) ha
  have hcen := sampleDCoordsStepCenter_le_pow inp hr hr_lt hacc
  have htri := abs_sub_abs_le_abs_sub (a : ℝ) (sampleDCoordsStepCenter inp.gs acc : ℝ)
  have hmul : (inp.tail : ℝ) * Real.sqrt (sampleDCoordsStepSSq inp acc : ℝ) ≤
      ((2 ^ (2 * L) : ℕ) : ℝ) :=
    (mul_le_mul (by exact_mod_cast (le_of_encUnary_length_le
        (SampleDCoordsInput.enc_tail_length_le inp)).trans (Nat.lt_two_pow_self (n := L)).le)
      (sqrt_sampleDCoordsStepSSq_le_pow inp acc) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (by rw [← Nat.cast_mul, ← pow_add, two_mul])
  have ha_nat_le : a.natAbs ≤ 2 ^ (r * Δ + 2 * L + 1) + 2 ^ (2 * L) + 3 := by
    exact_mod_cast (show ((a.natAbs : ℕ) : ℝ) ≤
        ((2 ^ (r * Δ + 2 * L + 1) + 2 ^ (2 * L) + 3 : ℕ) : ℝ) by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      dsimp only at hreal
      cast_linarith)
  have h1 : 2 ^ (2 * L) ≤ 2 ^ (r * Δ + 2 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (r * Δ + 2 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (r * Δ + 2 * L + 1) * 4 ≤ 2 ^ ((r + 1) * Δ) :=
    pow_add 2 _ 2 ▸ Nat.pow_le_pow_right (by decide) (by dsimp only [Δ]; nlinarith)
  exact ⟨by simp [hr], fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ by omega)
    fun h => (hacc x h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [Δ]; nlinarith))⟩

end SizeBounds

section SampleDCoordsPPT
attribute [local irreducible] encRat encIntBin encNat encUnary RatTable.enc
  GramSchmidtData.enc SampleDCoordsInput.enc SampleZInput.enc

private theorem isPPTOn_sampleDCoordsStep :
    IsPPTOn (encProd SampleDCoordsInput.enc encIntList) encIntList
      (fun p => sampleDCoordsStep p.1 p.2) := by
  have hinp : ComputableInPolyTime (fun p : SampleDCoordsInput × List ℤ =>
      SampleZInput.mk (sampleDCoordsStepSSq p.1 p.2) (sampleDCoordsStepCenter p.1.gs p.2)
        p.1.tail p.1.prec p.1.maxTrials)
      (encProd SampleDCoordsInput.enc encIntList) SampleZInput.enc :=
    SampleZInput.enc_mk_polyTime
      (ComputableInPolyTime.ite_decide (by polytime) (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.ite_decide (by polytime) (ComputableInPolyTime.const 1)
          (by polytime)))
      (by polytime [sampleDCoordsStepCenter]) (by polytime) (by polytime) (by polytime)
  exact ((isPPTOn_sampleZ.preprocess hinp).map_with (f := fun p a => a :: p.2) (by polytime)).congr
    fun p => by simp [sampleDCoordsStep]

/-- Unconditional uniform strict-PPT certificate for `pptSampleDCoords`. -/
@[program_certificate]
theorem isPPTOn_pptSampleDCoords :
    IsPPTOn SampleDCoordsInput.enc encIntList pptSampleDCoords := by
  have hpoly : PolyBounded (fun inp : SampleDCoordsInput => (SampleDCoordsInput.enc inp).length)
      (fun inp => let L := (SampleDCoordsInput.enc inp).length
        L * (2 * (L * (4 * L + 8) + 1) + 1)) := by growth_poly
  refine (IsPPTOn.iterateWith_spec (count := fun inp => inp.gs.dim) (initial := fun _ => [])
    (step := sampleDCoordsStep) (by polytime) (by polytime) isPPTOn_sampleDCoordsStep
    (fun inp r acc => acc.length = r ∧
      ∀ x ∈ acc, x.natAbs < 2 ^ (r * (4 * (SampleDCoordsInput.enc inp).length + 8)))
    (fun _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩)
    (fun inp _ _ hr ⟨hlen, hbd⟩ _ hnext => sampleDCoordsStep_support_bound inp hlen hr hbd hnext)
    hpoly fun inp r acc hr ⟨hlen, hbd⟩ => ?_).1
  have hdim := le_of_encUnary_length_le
    ((GramSchmidtData.enc_dim_length_le inp.gs).trans (SampleDCoordsInput.enc_gs_length_le inp))
  refine length_encList_le_mul encIntBin (hlen.trans_le (hr.trans hdim)) fun x hx => ?_
  rw [length_encIntBin]
  exact Nat.add_le_add_right ((Nat.size_le.mpr (hbd x hx)).trans
    (Nat.mul_le_mul_right _ (hr.trans hdim))) 1

end SampleDCoordsPPT

/-! ### 3. Statistical closeness of `pptSampleDCoords` to `ZLattice.discreteGaussian` -/

private noncomputable def idealStepPMF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B) (s : ℝ) (hs : 0 < s) (c : E)
    (acc : List ℤ) : PMF (List ℤ) :=
  if hk : acc.length < m then
    let k : Fin m := ⟨m - 1 - acc.length, by omega⟩
    let sk := s / ‖gramSchmidt ℝ B k‖
    let hsk : 0 < sk := div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero k hB))
    let center := ⟪gramSchmidt ℝ B k, c -
      ∑ t : Fin acc.length, (acc.getD t.val 0) • B ⟨m - 1 - acc.length + 1 + t.val, by omega⟩⟫ /
        ‖gramSchmidt ℝ B k‖ ^ 2
    (ZLattice.discreteGaussianInt sk hsk center).map (· :: acc)
  else PMF.pure acc

private noncomputable def idealLoopPMF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B) (s : ℝ) (hs : 0 < s) (c : E) :
    ℕ → List ℤ → PMF (List ℤ)
  | 0, acc => PMF.pure acc
  | r + 1, acc => (idealStepPMF B hB s hs c acc).bind (idealLoopPMF B hB s hs c r)

private theorem sum_tail_eq_sum_gt {E : Type*} [AddCommMonoid E] {m r len : ℕ}
    (hr : r < m) (hlen : len = m - (r + 1)) (f : Fin len → E) (g : Fin m → E)
    (hfg : ∀ (t : Fin len), f t = g ⟨r + 1 + t.val, by omega⟩) :
    ∑ t : Fin len, f t = ∑ j : Fin m, if (⟨r, hr⟩ : Fin m) < j then g j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (i := fun t : Fin len => (⟨r + 1 + t.val, by omega⟩ : Fin m))
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj => by
      have hgt : r < j.val := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val - (r + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    fun t _ => hfg t

private theorem sampleDCoordsStepSSq_sqrt_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (inp : SampleDCoordsInput) (hdim : inp.gs.dim = m)
    (hsSq_eq : (inp.sSq : ℝ) = s ^ 2)
    (hsq : ∀ k : Fin m, (inp.gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2)
    {acc : List ℤ} (hacc : acc.length < m) :
    let k : Fin m := ⟨m - 1 - acc.length, by omega⟩
    Real.sqrt (sampleDCoordsStepSSq inp acc : ℝ) = s / ‖gramSchmidt ℝ B k‖ := by
  intro k
  have hsSq_pos : 0 < inp.sSq := by
    exact_mod_cast (by rw [hsSq_eq]; positivity : (0 : ℝ) < (inp.sSq : ℝ))
  have hgn_pos : 0 < ‖gramSchmidt ℝ B k‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero k hB)
  have hdk_pos : (0 : ℚ) < inp.gs.sqNorms.getD k.val 0 := by
    exact_mod_cast (by rw [hsq k]; positivity : (0 : ℝ) < (inp.gs.sqNorms.getD k.val 0 : ℝ))
  unfold sampleDCoordsStepSSq
  dsimp only
  rw [hdim]
  change Real.sqrt ((if inp.gs.sqNorms.getD k.val 0 ≤ 0 then _ else _ : ℚ) : ℝ) = _
  rw [ite_eq_right (not_le.mpr hdk_pos), ite_eq_right (not_le.mpr hsSq_pos), Rat.cast_div,
    hsSq_eq, hsq k, ← div_pow, Real.sqrt_sq (by positivity)]

private theorem sampleDCoordsStepCenter_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (c : E) (gs : GramSchmidtData)
    (hdim : gs.dim = m)
    (hmu : ∀ k j : Fin m, (gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    (hinit : ∀ k : Fin m, (gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    {acc : List ℤ} (hacc : acc.length < m) :
    let k : Fin m := ⟨m - 1 - acc.length, by omega⟩
    (sampleDCoordsStepCenter gs acc : ℝ) =
      ⟪gramSchmidt ℝ B k, c -
        ∑ t : Fin acc.length, acc.getD t.val 0 • B ⟨m - 1 - acc.length + 1 + t.val, by omega⟩⟫ /
          ‖gramSchmidt ℝ B k‖ ^ 2 := by
  intro k
  unfold sampleDCoordsStepCenter
  dsimp only
  rw [hdim, List.sum_map_range]
  push_cast
  change (gs.initCenter.getD k.val 0 : ℝ) - ∑ t : Fin acc.length,
    (gs.mu.entry k.val (m - 1 - acc.length + 1 + t.val) : ℝ) * (acc.getD t.val 0 : ℝ) = _
  rw [hinit k, inner_sub_right, inner_sum, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hmu k ⟨m - 1 - acc.length + 1 + t.val, by omega⟩, ← Int.cast_smul_eq_zsmul ℝ,
    inner_smul_right]
  ring

private theorem idealLoopPMF_support_drop_and_len {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) :
    ∀ (k : ℕ) (acc : List ℤ), acc.length + k ≤ m →
      ∀ y ∈ (idealLoopPMF B hB s hs c k acc).support,
        y.drop k = acc ∧ y.length = acc.length + k := by
  intro k
  induction k with
  | zero =>
    intro acc _ y hy
    simp only [idealLoopPMF, PMF.mem_support_pure_iff] at hy
    simp [hy]
  | succ k ih =>
    intro acc hle y hy
    simp only [idealLoopPMF, PMF.mem_support_bind_iff] at hy
    obtain ⟨mid, hmid, hy'⟩ := hy
    have hlt : acc.length < m := by omega
    simp only [idealStepPMF, dite_eq_left hlt, PMF.mem_support_map_iff] at hmid
    obtain ⟨b, _, rfl⟩ := hmid
    have ⟨hdrop, hlen⟩ := ih (b :: acc) (by simp; omega) y hy'
    exact ⟨by rw [← List.drop_drop, hdrop]; simp, by simp [hlen]; omega⟩

private theorem idealLoopPMF_apply_ofFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B) (s : ℝ) (hs : 0 < s) (c : E)
    (z : Fin m → ℤ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      let tailList := List.ofFn fun t : Fin (m - r) => z ⟨r + t.val, by omega⟩
      idealLoopPMF B hB s hs c r tailList (List.ofFn z) =
        ∏ i : Fin r,
          ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ B ⟨i.val, i.isLt.trans_le hr⟩‖)
            (div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero ⟨i.val, i.isLt.trans_le hr⟩ hB)))
            (⟪gramSchmidt ℝ B ⟨i.val, i.isLt.trans_le hr⟩,
              c - ∑ j : Fin m, if (⟨i.val, i.isLt.trans_le hr⟩ : Fin m) < j then z j • B j else 0⟫ /
                ‖gramSchmidt ℝ B ⟨i.val, i.isLt.trans_le hr⟩‖ ^ 2)
            (z ⟨i.val, i.isLt.trans_le hr⟩) := by
  intro r
  induction r with
  | zero =>
    intro _ tailList
    rw [show tailList = List.ofFn z from
      List.ext_getElem (by simp [tailList]) fun _ _ _ => by simp [tailList]]
    simp [idealLoopPMF]
  | succ r ih =>
    intro hr tailList
    classical
    have hlen : tailList.length = m - (r + 1) := by simp [tailList]
    have hlt : tailList.length < m := by omega
    simp only [idealLoopPMF, idealStepPMF, hlt, ↓reduceDIte, PMF.bind_map, PMF.bind_apply,
      Function.comp_apply]
    rw [tsum_eq_single (z ⟨r, hr⟩) fun a ha => by
      by_contra hne
      have hhead := congrArg (·[0]?) (idealLoopPMF_support_drop_and_len B hB s hs c r
        (a :: tailList) (by simp [hlen]; omega) (List.ofFn z) (right_ne_zero_of_mul hne)).1
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn] at hhead
      exact ha (Option.some.inj hhead.symm)]
    have hnext_eq : z ⟨r, hr⟩ :: tailList =
        List.ofFn fun t : Fin (m - r) => z ⟨r + t.val, by omega⟩ :=
      List.ext_getElem (by simp [tailList]; omega) fun i _ _ => by
        match i with
        | 0 => simp
        | i + 1 => simpa [tailList] using congrArg z (Fin.ext (by dsimp; omega))
    rw [hnext_eq, ih (Nat.le_of_succ_le hr), Fin.prod_univ_castSucc, mul_comm]
    congr 1
    simp only [show (⟨m - 1 - tailList.length, by omega⟩ : Fin m) = ⟨r, hr⟩ from
        Fin.ext (by dsimp; omega),
      sum_tail_eq_sum_gt (m := m) (r := r) hr hlen
        (fun t : Fin tailList.length =>
          tailList.getD t.val 0 • B ⟨m - 1 - tailList.length + 1 + t.val, by omega⟩)
        (fun j => z j • B j) fun t => by
          simp only [tailList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            show t.val < m - (r + 1) by omega, ↓reduceDIte, Option.getD_some]
          exact congrArg (z _ • B ·) (Fin.ext (by simp only [List.length_ofFn]; omega))]
    congr 1

private theorem idealLoopPMF_map_eq_sampleD {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) :
    (idealLoopPMF B hB s hs c m []).map (fun l =>
      (⟨∑ i : Fin m, l.getD i.val 0 • B i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        Submodule.span ℤ (Set.range B))) =
      sampleD B hB s hs c := by
  classical
  ext v
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp v.property
  rw [show v = ⟨∑ i : Fin m, z i • B i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ from Subtype.ext hz.symm,
    sampleD_apply_sum, PMF.map_apply, tsum_eq_single (List.ofFn z)]
  · rw [ite_eq_left (Subtype.ext (Finset.sum_congr rfl fun i _ => by
      simp [List.getD_eq_getElem?_getD] : _ = ∑ i : Fin m, (List.ofFn z).getD i.val 0 • B i))]
    simpa using idealLoopPMF_apply_ofFn B hB s hs c z m le_rfl
  · intro l hl
    by_cases hsupp : l ∈ (idealLoopPMF B hB s hs c m []).support
    · have hl_len : l.length = m := by
        simpa using (idealLoopPMF_support_drop_and_len B hB s hs c m [] (by simp) l hsupp).2
      refine ite_eq_right fun hEq => hl (List.ext_getElem (by simp [hl_len]) fun i hi _ => ?_)
      have h0 := Fintype.linearIndependent_iff.mp hB (fun j => (l.getD j.val 0 : ℝ) - z j)
        (by simpa only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul ℝ] using
          sub_eq_zero.mpr (congrArg Subtype.val hEq).symm) ⟨i, hl_len ▸ hi⟩
      simpa [List.getD_eq_getElem?_getD, hi] using (by exact_mod_cast sub_eq_zero.mp h0 :
        l.getD i 0 = z ⟨i, hl_len ▸ hi⟩)
    · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hsupp)]

private theorem sampleDCoordsStep_closeTo_ideal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (inp : SampleDCoordsInput)
    (hdim : inp.gs.dim = m) (hsSq_eq : (inp.sSq : ℝ) = s ^ 2)
    (hsq : ∀ k : Fin m, (inp.gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2)
    (hmu : ∀ k j : Fin m, (inp.gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    (hinit : ∀ k : Fin m, (inp.gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs1 : ∀ k : Fin m, 1 ≤ s / ‖gramSchmidt ℝ B k‖)
    (hη : ∀ k : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B k‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    (acc : List ℤ) (hacc : acc.length < m) :
    CloseTo (ProbComp.eval (sampleDCoordsStep inp acc)) (idealStepPMF B hB s hs c acc)
      (Real.toNNReal (sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε)) := by
  by_cases ht : 1 ≤ inp.tail
  · have hsqrt_k := sampleDCoordsStepSSq_sqrt_eq B hB s hs inp hdim hsSq_eq hsq hacc
    have hcenter_k := sampleDCoordsStepCenter_cast B c inp.gs hdim hmu hinit hacc
    have hz := closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le
      ⟨sampleDCoordsStepSSq inp acc, sampleDCoordsStepCenter inp.gs acc,
        inp.tail, inp.prec, inp.maxTrials⟩ (sampleDCoordsStepSSq_pos inp acc)
      (hsqrt_k.symm ▸ hs1 _) ht hε0 hε_half (hsqrt_k.symm ▸ hη _) hprec
    simp only [hcenter_k, hsqrt_k] at hz
    simpa only [sampleDCoordsStep, idealStepPMF, hacc, ↓reduceDIte, ProbComp.eval_map,
      sampleDOneDimErr, ENNReal.ofReal] using hz.map (· :: acc)
  · exact CloseTo.of_one_sub_mul_le fun _ => by
      change (1 - ENNReal.ofReal _) * _ ≤ _
      rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr ((show inp.tail = 0 by omega) ▸
        one_le_sampleDOneDimErr_zero inp.prec inp.maxTrials hε0.le (by linarith))), zero_mul]
      exact zero_le

/-- Core `CloseTo` theorem: `pptSampleDCoords` mapped to `Submodule.span ℤ (Set.range B)` is
within `m * sampleDOneDimErr + (1 - ((1 - ε)/(1 + ε))^m)` of `ZLattice.discreteGaussian`. -/
theorem closeTo_pptSampleDCoords_discreteGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (c : E) (inp : SampleDCoordsInput)
    (hdim : inp.gs.dim = m) (hsSq_eq : (inp.sSq : ℝ) = s ^ 2)
    (hsq : ∀ k : Fin m, (inp.gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2)
    (hmu : ∀ k j : Fin m, (inp.gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    (hinit : ∀ k : Fin m, (inp.gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs1 : ∀ k : Fin m, 1 ≤ s / ‖gramSchmidt ℝ B k‖)
    (hη : ∀ k : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B k‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo
      ((ProbComp.eval (pptSampleDCoords inp)).map fun l =>
        (⟨∑ i : Fin m, l.getD i.val 0 • B i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range B)))
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c)
      (Real.toNNReal ((m : ℝ) * sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ m))) := by
  set err1 := sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε
  have herr1_nn := sampleDOneDimErr_nonneg inp.tail inp.prec inp.maxTrials hε0.le (by linarith)
  have hloop : ∀ (r : ℕ) (acc : List ℤ), acc.length + r = m →
      CloseTo (ProbComp.eval (OracleComp.iterate r (sampleDCoordsStep inp) acc))
        (idealLoopPMF B hB s hs c r acc) (ENNReal.ofReal ((r : ℝ) * err1)) := by
    intro r
    induction r with
    | zero => intro acc _; simp [OracleComp.iterate, idealLoopPMF]
    | succ r ih =>
      intro acc hacc
      have hlt : acc.length < m := by omega
      rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, idealLoopPMF]
      refine (CloseTo.bind (sampleDCoordsStep_closeTo_ideal B hB s hs c inp hdim hsSq_eq hsq hmu
          hinit hε0 hε_half hs1 hη hprec acc hlt) fun mid hmid => by
        simp only [idealStepPMF, dite_eq_left hlt, PMF.mem_support_map_iff] at hmid
        obtain ⟨_, _, rfl⟩ := hmid
        exact ih _ (by simp; omega)).mono ?_
      change ENNReal.ofReal err1 + ENNReal.ofReal ((r : ℝ) * err1) ≤ _
      rw [← ENNReal.ofReal_add herr1_nn (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by cast_linarith)
  rw [pptSampleDCoords, hdim]
  change CloseTo _ _ (ENNReal.ofReal _)
  rw [ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (pow_le_one₀
    (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))))]
  exact ((hloop m [] (by simp)).map _).trans (idealLoopPMF_map_eq_sampleD B hB s hs c ▸
    sampleD_closeTo_discreteGaussian B hB s hs ε hε0 (by linarith) hη c)

/-! ### 4. Unconditional Pythagorean norm bound on supported `pptSampleDCoords` outputs -/

/-- Every supported output of `pptSampleDCoords inp` has exact length `inp.gs.dim`. -/
theorem mem_support_pptSampleDCoords_length (inp : SampleDCoordsInput) {l : List ℤ}
    (hl : l ∈ (ProbComp.eval (pptSampleDCoords inp)).support) :
    l.length = inp.gs.dim := by
  exact ProbComp.iterate_invariant inp.gs.dim (sampleDCoordsStep inp) []
    (fun r acc => acc.length = r) rfl
    (fun r _ acc hlen next hnext => by
      simp only [sampleDCoordsStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      obtain ⟨_, _, rfl⟩ := hnext
      simp [hlen]) l hl

private theorem mem_support_pptSampleDCoords_coord_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (inp : SampleDCoordsInput) (hdim : inp.gs.dim = m)
    (hsSq_eq : (inp.sSq : ℝ) = s ^ 2)
    (hsq : ∀ k : Fin m, (inp.gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2)
    (hmu : ∀ k j : Fin m, (inp.gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    (hinit : ∀ k : Fin m, (inp.gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2) :
    ∀ (r : ℕ) (acc : List ℤ), acc.length = r → (hrm : r ≤ m) →
      acc ∈ (ProbComp.eval (OracleComp.iterate r (sampleDCoordsStep inp) [])).support →
      ∀ (t : Fin r),
        let k : Fin m := ⟨m - r + t.val, by omega⟩
        |(acc.getD t.val 0 : ℝ) -
          (⟪gramSchmidt ℝ B k, c -
            ∑ j : Fin m, if k < j then
              acc.getD (j.val - (m - r)) 0 • B j else 0⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)| ≤
          (inp.tail : ℝ) * (s / ‖gramSchmidt ℝ B k‖) + 3 := by
  intro r
  induction r with
  | zero => intro _ _ _ _ t; exact t.elim0
  | succ r ih =>
    intro acc hlen hrm hacc t
    rw [OracleComp.iterate_succ, ProbComp.eval_bind] at hacc
    obtain ⟨prev, hprev, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hacc
    simp only [sampleDCoordsStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    have hprev_len : prev.length = r := by simp only [List.length_cons] at hlen; omega
    refine Fin.cases ?_ (fun u => ?_) t
    · dsimp only
      simp only [Fin.val_zero, Nat.add_zero, List.getD_cons_zero]
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hidx : (⟨m - 1 - prev.length, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [k]; omega)
      have hsSq_k : Real.sqrt (sampleDCoordsStepSSq inp prev : ℝ) = s / ‖gramSchmidt ℝ B k‖ := by
        simpa only [hidx] using
          sampleDCoordsStepSSq_sqrt_eq B hB s hs inp hdim hsSq_eq hsq (acc := prev) (by omega)
      have hcen : (sampleDCoordsStepCenter inp.gs prev : ℝ) =
          ⟪gramSchmidt ℝ B k, c - ∑ j : Fin m,
            if k < j then (a :: prev).getD (j.val - (m - (r + 1))) 0 • B j else 0⟫ /
              ‖gramSchmidt ℝ B k‖ ^ 2 := by
        have hc0 := sampleDCoordsStepCenter_cast B c inp.gs hdim hmu hinit (acc := prev) (by omega)
        simp only [hidx] at hc0
        rw [hc0]
        congr 3
        refine sum_tail_eq_sum_gt (m := m) (r := k.val) k.isLt (by dsimp [k]; omega)
          (fun u : Fin prev.length =>
            prev.getD u.val 0 • B ⟨m - 1 - prev.length + 1 + u.val, by omega⟩)
          (fun j => (a :: prev).getD (j.val - (m - (r + 1))) 0 • B j) fun u => by
            have hsub : k.val + 1 + u.val - (m - (r + 1)) = u.val + 1 := by dsimp [k]; omega
            rw [hsub, List.getD_cons_succ]
            congr 2
            exact Fin.ext (by dsimp [k]; omega)
      have hreal := mem_support_sampleZ_abs_sub_le _ (sampleDCoordsStepSSq_pos inp prev) ha
      rwa [hsSq_k, hcen] at hreal
    · dsimp only
      have hprev_bd := ih prev hprev_len (Nat.le_of_succ_le hrm) hprev u
      dsimp only at hprev_bd
      have hk_eq : (⟨m - (r + 1) + (u.val + 1), by omega⟩ : Fin m) = ⟨m - r + u.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [Fin.val_succ, List.getD_cons_succ, hk_eq]
      have hsum_eq :
          (∑ j : Fin m, if (⟨m - r + u.val, by omega⟩ : Fin m) < j then
            (a :: prev).getD (j.val - (m - (r + 1))) 0 • B j else 0) =
          (∑ j : Fin m, if (⟨m - r + u.val, by omega⟩ : Fin m) < j then
            prev.getD (j.val - (m - r)) 0 • B j else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · have hjgt : m - r ≤ j.val := by have := Fin.lt_def.mp hj; dsimp at this; omega
          rw [show j.val - (m - (r + 1)) = (j.val - (m - r)) + 1 by omega, List.getD_cons_succ]
        · rfl
      simpa only [hsum_eq] using hprev_bd

private theorem gramSchmidt_coord_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B) (c : E) (l : List ℤ) (k : Fin m) :
    ⟪gramSchmidt ℝ B k, (∑ i : Fin m, l.getD i.val 0 • B i) - c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2 =
      (l.getD k.val 0 : ℝ) -
        ⟪gramSchmidt ℝ B k, c - ∑ j : Fin m, if k < j then l.getD j.val 0 • B j else 0⟫ /
          ‖gramSchmidt ℝ B k‖ ^ 2 := by
  have hgn_pos : 0 < ‖gramSchmidt ℝ B k‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero k hB)
  have hsplit : ⟪gramSchmidt ℝ B k, ∑ i : Fin m, l.getD i.val 0 • B i⟫ =
      (l.getD k.val 0 : ℝ) * ‖gramSchmidt ℝ B k‖ ^ 2 +
        ⟪gramSchmidt ℝ B k, ∑ j : Fin m, if k < j then l.getD j.val 0 • B j else 0⟫ := by
    rw [inner_sum, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [lt_irrefl, ↓reduceIte, inner_zero_right, zero_add, ← Int.cast_smul_eq_zsmul ℝ,
      inner_smul_right, inner_gramSchmidt_self_right]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), inner_zero_right,
        gramSchmidt_inv_triangular ℝ B hlt, mul_zero]
    · rw [ite_eq_left hgt, inner_smul_right]
  rw [inner_sub_right, inner_sub_right, hsplit]
  field_simp [hgn_pos.ne']
  ring

/-- Unconditional Pythagorean Euclidean norm bound on every supported output of
`pptSampleDCoords`: `‖∑ a_i • B_i - c‖² <= ∑_k (tail * s + 3 * ‖b*_k‖)²`. -/
theorem mem_support_pptSampleDCoords_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (B : Fin m → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (hc : c ∈ Submodule.span ℝ (Set.range B))
    (inp : SampleDCoordsInput) (hdim : inp.gs.dim = m)
    (hsSq_eq : (inp.sSq : ℝ) = s ^ 2)
    (hsq : ∀ k : Fin m, (inp.gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2)
    (hmu : ∀ k j : Fin m, (inp.gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    (hinit : ∀ k : Fin m, (inp.gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, c⟫ / ‖gramSchmidt ℝ B k‖ ^ 2)
    {l : List ℤ} (hl : l ∈ (ProbComp.eval (pptSampleDCoords inp)).support) :
    ‖(∑ i : Fin m, l.getD i.val 0 • B i) - c‖ ^ 2 ≤
      ∑ k : Fin m, ((inp.tail : ℝ) * s + 3 * ‖gramSchmidt ℝ B k‖) ^ 2 := by
  have hl_len : l.length = m := (mem_support_pptSampleDCoords_length inp hl).trans hdim
  have hbd := mem_support_pptSampleDCoords_coord_bound B hB s hs c inp hdim hsSq_eq hsq
    hmu hinit m l hl_len le_rfl (by simpa [pptSampleDCoords, hdim] using hl)
  have hmem : (∑ i : Fin m, l.getD i.val 0 • B i) - c ∈ Submodule.span ℝ (Set.range B) := by
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) hc
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← gramSchmidtProj_eq_self_of_mem_span hmem, norm_sq_gramSchmidtProj]
  refine Finset.sum_le_sum fun k _ => ?_
  have hgn_pos : 0 < ‖gramSchmidt ℝ B k‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero k hB)
  have hk_bd : |⟪gramSchmidt ℝ B k, (∑ i : Fin m, l.getD i.val 0 • B i) - c⟫| /
      ‖gramSchmidt ℝ B k‖ ≤ (inp.tail : ℝ) * s + 3 * ‖gramSchmidt ℝ B k‖ := by
    have h1 := hbd k
    simp only [Nat.sub_self, Nat.zero_add, Nat.sub_zero, Fin.eta] at h1
    rw [← gramSchmidt_coord_diff B hB c l k] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hgn_pos.le
    rw [abs_div, abs_of_pos (sq_pos_of_pos hgn_pos)] at hmul
    have hlhs : |⟪gramSchmidt ℝ B k, (∑ i : Fin m, l.getD i.val 0 • B i) - c⟫| /
        ‖gramSchmidt ℝ B k‖ ^ 2 * ‖gramSchmidt ℝ B k‖ =
        |⟪gramSchmidt ℝ B k, (∑ i : Fin m, l.getD i.val 0 • B i) - c⟫| / ‖gramSchmidt ℝ B k‖ := by
      field_simp [hgn_pos.ne']
    have hrhs : ((inp.tail : ℝ) * (s / ‖gramSchmidt ℝ B k‖) + 3) * ‖gramSchmidt ℝ B k‖ =
        (inp.tail : ℝ) * s + 3 * ‖gramSchmidt ℝ B k‖ := by
      field_simp [hgn_pos.ne']
    rwa [hlhs, hrhs] at hmul
  simpa only [Real.norm_eq_abs, div_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hk_bd 2

end Cslib.Crypto.LWE.Trapdoor
