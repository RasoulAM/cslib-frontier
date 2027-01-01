/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.QaryLattice
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation

import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Tactic.LinarithCast

/-!
# General-Modulus Coset Gaussians and the MP12 Section 5.4 Convolution Theorem

This module builds on the algebraic general-modulus trapdoor definitions in
`CslibFrontier/Crypto/Computational/LWE/Trapdoor/Perturbation/GadgetMod.lean`
(`taggedMatrixMod`, `IsHTagTrapdoorMod`, `flattenTrapdoor`, `mpToModMatrix`), the `q`-ary kernel
lattice `Cslib.Crypto.LWE.kernelLattice` in
`CslibFrontier/Crypto/Computational/LWE/QaryLattice.lean`, and the gadget and perturbation laws in
`CslibFrontier/Crypto/Computational/LWE/Trapdoor/Perturbation.lean` to define general-modulus coset
discrete Gaussians (`modCosetGaussian`) and prove the discrete Gaussian perturbation convolution
theorem of [MicciancioPeikert2012] (numbering below follows the customary IACR ePrint 2011/501
Section 5.4 / Theorem 5.4, whose full text was not inspected locally per `manual/sources.md`).

Given an `H`-tag `G`-trapdoor `R` for `A = [Abar | H G - Abar R]` modulo `q` with invertible tag
`H * Hinv = 1`, let `T = [R; I]` be the `(mbar + n * w) × (n * w)` lift matrix,
`P = s² I - s_G² T Tᵀ`, `Q = s² I - s_G² Tᵀ T`, and `M_z = (s² / s_G²) Q⁻¹`. Using the elementary
identities `P T = T Q` and `P⁻¹ T = T Q⁻¹`, the quadratic form in the convolution sum
`p ← D_{ℤ^m, √P}`, `z ← D_{Λ_q^{v}(G), s_G}` (with `v = Hinv (u - A p)`) completes the square
around the explicit center `c(x) = (s_G² / s²) Tᵀ x`:

`(x - T z)ᵀ P⁻¹ (x - T z) + s_G⁻² zᵀ z = s⁻² xᵀ x + (z - c(x))ᵀ M_z (z - c(x))`.

Applying `Cslib.ForMathlib.ZLattice.gaussianMass_mem_Icc_of_basis_gramSchmidt` to both the scalar
gadget kernel `Λ_q^⊥(gᵀ)` (Gram-Schmidt norm `<= √5`) and the metric lattice
`MetricVec.intLattice hMz` (Gram-Schmidt norm `<= s / (s_G * r_p)`, proved via
`inv_diag_le_of_dotProduct_ge`) bounds every coset probability between two `x`-independent multiples
of `ρ_s(x)`. Summing the upper bound over the coset cancels all covolumes and yields an explicit
`CloseTo` statistical distance bound via `CloseTo.of_le_apply`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.invertSyndromeMod`: deterministic syndrome preimage over `ZMod q`.
* `Cslib.Crypto.LWE.Trapdoor.modCosetGaussian`: general-modulus coset discrete Gaussian
  `D_{Λ_q^u(A), s}` on `t + Cslib.Crypto.LWE.kernelLattice A`.
* `Cslib.Crypto.LWE.Trapdoor.idealPerturbationSamplePre`, `Cslib.Crypto.LWE.Trapdoor.mp12ConvError`:
  idealized MP12 perturbation-convolution preimage law and its explicit TV-distance error bound.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm_flattenTrapdoor`: spectral-norm preservation
  under `Fin n × Fin w ≃ Fin (n * w)`.
* `Cslib.Crypto.LWE.Trapdoor.mpToModMatrix_mulVec_lift_eq`: exact lift identity
  `A * (p + [R; I] z) = A * p + H * G * z` modulo `q` for any tag `H`.
* `Cslib.Crypto.LWE.Trapdoor.modCosetGaussian_two_pow`: exact equality bridge to
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/SamplePre.lean` at `q = 2 ^ w`.
* `Cslib.Crypto.LWE.Trapdoor.idealPerturbationSamplePre_closeTo_modCosetGaussian`: MP12 Section 5.4
  convolution theorem (`CloseTo` bound between `idealPerturbationSamplePre` and `modCosetGaussian`).

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Section 5.4, Theorem 5.4, EUROCRYPT 2012 / IACR
  ePrint 2011/501).
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
* Builds natively on `CslibFrontier/Crypto/Computational/LWE/QaryLattice.lean` (Anthropic, PBC,
  Abdulrahman Diaa),
  `CslibFrontier/Foundations/Probability/Gaussian/SmoothingFiltrationClosure.lean`
  (Abdulrahman Diaa), `Trapdoor/{Basic,Gadget,SamplePre,MP12}` (Abdulrahman Diaa, Karn Seth,
  Samuel Schlesinger), `Matrix.PosDefMetric`, and `Perturbation/{GadgetMod,SampleDCore}` /
  `Perturbation.lean`.
-/

public section

open Cslib.ForMathlib.ZLattice

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.ForMathlib.Matrix Cslib.Probability InnerProductSpace ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix

/-! ### 1. General-modulus trapdoor lift, syndrome inversion, and coset Gaussians -/

section ModCoset

/-- Spectral norm is preserved by flattening columns `Fin n × Fin w ≃ Fin (n * w)`. -/
theorem trapdoorSpectralNorm_flattenTrapdoor {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    trapdoorSpectralNorm (flattenTrapdoor R) = trapdoorSpectralNorm R := by
  have hnorm_eq (x : EuclideanSpace ℝ (Fin (n * w))) :
      ‖WithLp.toLp 2 (fun p : Fin n × Fin w => x (finProdFinEquiv p))‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact finProdFinEquiv.sum_comp (fun k => ‖x k‖ ^ 2)
  have hmul_eq (x : EuclideanSpace ℝ (Fin (n * w))) :
      intMatrixCLM (flattenTrapdoor R) x =
        intMatrixCLM R (WithLp.toLp 2 fun p : Fin n × Fin w => x (finProdFinEquiv p)) := by
    ext j
    simp only [intMatrixCLM_apply, _root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
      flattenTrapdoor]
    rw [← finProdFinEquiv.sum_comp]
    exact Finset.sum_congr rfl fun p _ => by simp
  apply le_antisymm
  · refine trapdoorSpectralNorm_le_of_bound _ (trapdoorSpectralNorm_nonneg R) fun x => ?_
    rw [hmul_eq, ← hnorm_eq x]
    exact norm_intMatrixCLM_le R _
  · refine trapdoorSpectralNorm_le_of_bound _ (trapdoorSpectralNorm_nonneg _) fun y => ?_
    let x : EuclideanSpace ℝ (Fin (n * w)) :=
      WithLp.toLp 2 fun k => y (finProdFinEquiv.symm k)
    have hxy : WithLp.toLp 2 (fun p : Fin n × Fin w => x (finProdFinEquiv p)) = y := by
      ext p
      simp [x]
    have hx : ‖x‖ = ‖y‖ := by rw [← hnorm_eq x, hxy]
    have hle := norm_intMatrixCLM_le (flattenTrapdoor R) x
    rwa [hmul_eq x, hxy, hx] at hle

/-- Lift identity modulo `q`: if `A * [R; I] = H * G` over `ZMod q` (for any tag `H`, not
necessarily invertible), then for every perturbation `p` and gadget vector `z`,
`mpToModMatrix A *ᵥ (p + [R; I] z) = mpToModMatrix A *ᵥ p + H *ᵥ (G *ᵥ z)`. -/
theorem mpToModMatrix_mulVec_lift_eq {n mbar w q : ℕ}
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hA : A * _root_.Matrix.fromRows (R.map (Int.cast : ℤ → ZMod q))
      (1 : _root_.Matrix _ _ (ZMod q)) = H * gadgetMatrixMod q w)
    (p : Fin (mbar + n * w) → ℤ) (z : Fin n × Fin w → ℤ) :
    let zFlat : Fin (n * w) → ℤ := fun k => z (finProdFinEquiv.symm k)
    let x : Fin (mbar + n * w) → ℤ :=
      p + perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ zFlat
    mpToModMatrix A *ᵥ (Int.cast ∘ x) =
      mpToModMatrix A *ᵥ (Int.cast ∘ p) + H *ᵥ (gadgetMatrixMod q w *ᵥ (Int.cast ∘ z)) := by
  intro zFlat x
  have hcast : (Int.cast ∘ x : Fin (mbar + n * w) → ZMod q) =
      (Int.cast ∘ p) +
        perturbationLiftMatrix (K := ZMod q) (flattenTrapdoor R) *ᵥ (Int.cast ∘ zFlat) := by
    funext i
    simp only [x, Function.comp_apply, Pi.add_apply, Int.cast_add]
    have hmul := RingHom.map_mulVec (Int.castRingHom (ZMod q))
      (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R)) zFlat i
    have hmap : (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R)).map
        (Int.castRingHom (ZMod q)) =
        perturbationLiftMatrix (K := ZMod q) (flattenTrapdoor R) := by
      ext r c
      simp only [_root_.Matrix.map_apply, perturbationLiftMatrix]
      cases finSumFinEquiv.symm r <;> simp
    rw [hmap] at hmul
    exact congrArg (fun t => (p i : ZMod q) + t) hmul
  rw [hcast, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [_root_.Matrix.mulVec, dotProduct, Function.comp_apply, zFlat]
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun p' _ => ?_
  have hmat : (mpToModMatrix A * perturbationLiftMatrix (K := ZMod q) (flattenTrapdoor R)) i
      (finProdFinEquiv p') =
      (H * (gadgetMatrixMod q w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod q))) i p' := by
    rw [← hA]
    simp only [_root_.Matrix.mul_apply, Fintype.sum_sum_type, mpToModMatrix,
      perturbationLiftMatrix, flattenTrapdoor]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => by simp
    · rw [← finProdFinEquiv.sum_comp]
      exact Finset.sum_congr rfl fun q' _ => by simp [_root_.Matrix.one_apply, eq_comm]
  rw [hmat, Equiv.symm_apply_apply]

/-- Deterministic preimage `t = [R; I] * gadgetDecompMod (Hinv * u)` of syndrome `u` over
`ZMod q`. -/
@[expose] def invertSyndromeMod {n mbar w : ℕ} (q : ℕ)
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (u : Fin n → ZMod q) :
    Fin (mbar + n * w) → ℤ :=
  perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ
    fun k => gadgetDecompMod q w (Hinv *ᵥ u) (finProdFinEquiv.symm k)

/-- Exact syndrome equation `A * invertSyndromeMod q Hinv R u = u` modulo `q`. -/
theorem mpToModMatrix_mulVec_invertSyndromeMod {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1) (u : Fin n → ZMod q) :
    mpToModMatrix A *ᵥ (Int.cast ∘ invertSyndromeMod q Hinv R u) = u := by
  have h0 := mpToModMatrix_mulVec_lift_eq hTrap.1 0 (gadgetDecompMod q w (Hinv *ᵥ u))
  simp only [zero_add] at h0
  have hz0 : (Int.cast ∘ (0 : Fin (mbar + n * w) → ℤ) : Fin (mbar + n * w) → ZMod q) = 0 :=
    funext fun _ => by simp
  rw [hz0, _root_.Matrix.mulVec_zero, zero_add,
    gadgetMatrixMod_mulVec_gadgetDecompMod hq hqw (Hinv *ᵥ u),
    _root_.Matrix.mulVec_mulVec, hH, _root_.Matrix.one_mulVec] at h0
  exact h0

/-- Exact coset discrete Gaussian `D_{Λ_q^u(A), s}` on `t + Λ_q^⊥(A)` for general modulus `q`,
defined directly on `Cslib.Crypto.LWE.kernelLattice A`. -/
noncomputable def modCosetGaussian {n m q : ℕ} (A : _root_.Matrix (Fin n) (Fin m) (ZMod q))
    (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) : PMF (Fin m → ℤ) :=
  (ZLattice.discreteGaussian (kernelLattice A) s hs (-gpvIntToEuclid t)).map
    fun v i => t i + ⌊v.val i⌋

/-- Pointwise probability mass of `modCosetGaussian A s hs t`. -/
theorem modCosetGaussian_apply {n m q : ℕ} (A : _root_.Matrix (Fin n) (Fin m) (ZMod q))
    (s : ℝ) (hs : 0 < s) (t x : Fin m → ℤ) :
    modCosetGaussian A s hs t x =
      if A *ᵥ (Int.cast ∘ x) = A *ᵥ (Int.cast ∘ t) then
        (Real.toNNReal (gaussianWeight s (gpvIntToEuclid x) /
          ZLattice.gaussianMass (kernelLattice A) s (-gpvIntToEuclid t)) : ℝ≥0)
      else 0 := by
  classical
  split_ifs with hcos
  · have hmem : gpvIntToEuclid (x - t) ∈ kernelLattice A :=
      mem_kernelLattice.mpr ⟨x - t, by
        have hcast : (Int.cast ∘ (x - t) : Fin m → ZMod q) = (Int.cast ∘ x) - (Int.cast ∘ t) :=
          funext fun _ => by simp
        rw [InKernelLattice, hcast, _root_.Matrix.mulVec_sub, hcos, sub_self], rfl⟩
    let v₀ : kernelLattice A := ⟨gpvIntToEuclid (x - t), hmem⟩
    rw [modCosetGaussian, PMF.map_apply, tsum_eq_single v₀]
    · have hfn : (fun i => t i + ⌊v₀.val i⌋) = x := funext fun i => by
        simp [v₀, gpvIntToEuclid, Int.floor_intCast]
      rw [ite_eq_left hfn.symm, ZLattice.discreteGaussian_apply,
        show v₀.val - (-gpvIntToEuclid t) = gpvIntToEuclid x by
          ext i
          simp [v₀, gpvIntToEuclid],
        ← ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos _ s hs _)]
      rfl
    · intro v hv
      refine ite_eq_right fun hEq => hv (Subtype.ext ?_)
      obtain ⟨w, _, hw⟩ := mem_kernelLattice.mp v.property
      ext i
      have hcoord := congrFun hEq i
      simp only [hw, intVec_apply, Int.floor_intCast] at hcoord
      simp only [hw, intVec_apply, v₀, gpvIntToEuclid, Pi.sub_apply, Int.cast_sub]
      cast_linarith
  · rw [modCosetGaussian, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun hEq => hcos ?_
    obtain ⟨w, hw0, hw⟩ := mem_kernelLattice.mp v.property
    have hx : x = t + w := funext fun i => by
      have hcoord := congrFun hEq i
      simpa [hw, intVec_apply, Int.floor_intCast] using hcoord
    have hcast : (Int.cast ∘ (t + w) : Fin m → ZMod q) = (Int.cast ∘ t) + (Int.cast ∘ w) :=
      funext fun _ => by simp
    rw [hx, hcast, _root_.Matrix.mulVec_add, hw0, add_zero]

/-- `modCosetGaussian` agrees with `SamplePre.gpvCosetGaussian` at `q = 2 ^ w`. -/
theorem modCosetGaussian_two_pow {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (s : ℝ) (hs : 0 < s) (t : Fin (mbar + n * w) → ℤ) :
    modCosetGaussian (mpToModMatrix A) s hs t =
      gpvCosetGaussian (gpvMPToDualRegevMatrix A) s hs t := by
  have hvec (v : Fin (mbar + n * w) → ℤ) :
      mpToModMatrix A *ᵥ (Int.cast ∘ v) =
        DualRegev.castVector w v ᵥ* gpvMPToDualRegevMatrix A := by
    funext i
    simp only [_root_.Matrix.mulVec, _root_.Matrix.vecMul, dotProduct, mpToModMatrix,
      gpvMPToDualRegevMatrix, DualRegev.castVector, Function.comp_apply, mul_comm]
  have hlat : kernelLattice (mpToModMatrix A) = gpvKernelLattice (gpvMPToDualRegevMatrix A) := by
    ext x
    rw [mem_kernelLattice, mem_gpvKernelLattice_iff]
    exact exists_congr fun v => and_congr (by rw [InKernelLattice, hvec]) eq_comm
  ext x
  rw [modCosetGaussian_apply]
  by_cases hcos : mpToModMatrix A *ᵥ (Int.cast ∘ x) = mpToModMatrix A *ᵥ (Int.cast ∘ t)
  · rw [ite_eq_left hcos, hlat,
      gpvCosetGaussian_apply s hs t x (by rwa [← hvec x, ← hvec t]),
      ← ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos _ s hs _)]
    rfl
  · rw [ite_eq_right hcos, ENNReal.coe_zero]
    symm
    classical
    rw [gpvCosetGaussian_eq_map_discreteGaussian, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun hEq => hcos ?_
    obtain ⟨z, hz0, hz⟩ := (mem_gpvKernelLattice_iff _ v.val).mp v.property
    have hx : x = t + z := funext fun i => by
      simpa [← hz, gpvIntToEuclid, Int.floor_intCast] using congrFun hEq i
    rw [hvec, hvec, hx]
    have hadd : DualRegev.castVector w (t + z) =
        DualRegev.castVector w t + DualRegev.castVector w z :=
      funext fun _ => by simp [DualRegev.castVector]
    rw [hadd, _root_.Matrix.add_vecMul, hz0, add_zero]

end ModCoset

/-! ### 2. Woodbury algebra and `M_z` quadratic form -/

section Woodbury

private noncomputable def dualQuadMatrix {mbar k : ℕ} (sSq sGSq : ℝ)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ) : _root_.Matrix (Fin k) (Fin k) ℝ :=
  let T := perturbationLiftMatrix (K := ℝ) Rf
  sSq • (1 : _root_.Matrix (Fin k) (Fin k) ℝ) - sGSq • (Tᵀ * T)

private theorem dotProduct_dualQuadMatrix_ge {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ) (z : Fin k → ℝ) :
    (sSq - sGSq * (1 + trapdoorSpectralNorm Rf ^ 2)) * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (dualQuadMatrix sSq sGSq Rf *ᵥ z) := by
  let T := perturbationLiftMatrix (K := ℝ) Rf
  have hQ : z ⬝ᵥ (dualQuadMatrix sSq sGSq Rf *ᵥ z) =
      sSq * (z ⬝ᵥ z) - sGSq * ((T *ᵥ z) ⬝ᵥ (T *ᵥ z)) := by
    simp only [dualQuadMatrix, _root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec,
      _root_.Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, T]
    rw [← _root_.Matrix.mulVec_mulVec, _root_.Matrix.dotProduct_mulVec,
      _root_.Matrix.vecMul_transpose]
  have hTz : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) ≤ (1 + trapdoorSpectralNorm Rf ^ 2) * (z ⬝ᵥ z) := by
    let ez : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 z
    have hnorm_z : ‖ez‖ ^ 2 = z ⬝ᵥ z := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp [ez, Real.norm_eq_abs, sq]
    have htop : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = ‖intMatrixCLM Rf ez‖ ^ 2 + ‖ez‖ ^ 2 := by
      rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hrow : (T *ᵥ z) (finSumFinEquiv (Sum.inl r)) = intMatrixCLM Rf ez r := by
          simp only [T, _root_.Matrix.mulVec, dotProduct, perturbationLiftMatrix,
            Equiv.symm_apply_apply, intMatrixCLM_apply, _root_.Matrix.map_apply, ez]
        rw [hrow, Real.norm_eq_abs, sq_abs, sq]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hrow : (T *ᵥ z) (finSumFinEquiv (Sum.inr c)) = z c := by
          simp only [T, _root_.Matrix.mulVec, dotProduct, perturbationLiftMatrix,
            Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single c (fun j _ hne => by simp [hne.symm])
            (fun hm => (hm (Finset.mem_univ c)).elim)]
          simp
        rw [hrow, Real.norm_eq_abs, sq_abs, sq]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_intMatrixCLM_le Rf ez) 2
    rw [mul_pow] at hle
    rw [htop, ← hnorm_z]
    linarith
  rw [hQ]
  nlinarith

private theorem posDef_dualQuadMatrix {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm Rf ^ 2) < sSq) :
    (dualQuadMatrix sSq sGSq Rf).PosDef := by
  rw [_root_.Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [dualQuadMatrix, _root_.Matrix.IsHermitian,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial], fun {z} hz => ?_⟩
  rw [star_trivial]
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hzz : 0 < z ⬝ᵥ z := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j => z j * z j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i))
  have hge := dotProduct_dualQuadMatrix_ge (sSq := sSq) hsGSq Rf z
  have hr2 : 0 < sSq - sGSq * (1 + trapdoorSpectralNorm Rf ^ 2) := sub_pos.mpr hgap
  nlinarith

private noncomputable def condPrecMatrix {mbar k : ℕ} (sSq sGSq : ℝ)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ) : _root_.Matrix (Fin k) (Fin k) ℝ :=
  (sSq / sGSq) • (dualQuadMatrix sSq sGSq Rf)⁻¹

private theorem posDef_condPrecMatrix {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 < sGSq)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm Rf ^ 2) < sSq) :
    (condPrecMatrix sSq sGSq Rf).PosDef := by
  have hsSq : 0 < sSq := lt_of_le_of_lt (by positivity) hgap
  have hQinv := (posDef_dualQuadMatrix hsGSq.le Rf hgap).inv
  rw [_root_.Matrix.posDef_iff_dotProduct_mulVec] at hQinv ⊢
  refine ⟨?_, fun {z} hz => ?_⟩
  · ext i j
    simpa [condPrecMatrix, _root_.Matrix.IsHermitian] using
      congrArg (sSq / sGSq * ·) (congrFun (congrFun hQinv.1 i) j)
  · rw [condPrecMatrix, _root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (div_pos hsSq hsGSq) (hQinv.2 hz)

private theorem woodbury_complete_square {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 < sGSq)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm Rf ^ 2) < sSq)
    (x : Fin (mbar + k) → ℝ) (z : Fin k → ℝ) :
    let T := perturbationLiftMatrix (K := ℝ) Rf
    let P := perturbationCov sSq sGSq Rf
    let Mz := condPrecMatrix sSq sGSq Rf
    let c := (sGSq / sSq) • (Tᵀ *ᵥ x)
    (x - T *ᵥ z) ⬝ᵥ (P⁻¹ *ᵥ (x - T *ᵥ z)) + sGSq⁻¹ * (z ⬝ᵥ z) =
      sSq⁻¹ * (x ⬝ᵥ x) + (z - c) ⬝ᵥ (Mz *ᵥ (z - c)) := by
  intro T P Mz c
  set Q := dualQuadMatrix sSq sGSq Rf
  have hsSq : 0 < sSq := lt_of_le_of_lt (by positivity) hgap
  have hP := posDef_perturbationCov hsGSq.le Rf hgap
  have hQ := posDef_dualQuadMatrix hsGSq.le Rf hgap
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hPinvTQ : P⁻¹ * T * Q = T := by
    rw [_root_.Matrix.mul_assoc, ← (show P * T = T * Q by
      simp [P, Q, perturbationCov, dualQuadMatrix, _root_.Matrix.sub_mul,
        _root_.Matrix.mul_sub, _root_.Matrix.mul_assoc, T]),
      ← _root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul P hPu, _root_.Matrix.one_mul]
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := hP.inv.isHermitian.eq
  have hTtPinv : Tᵀ * P⁻¹ = Q⁻¹ * Tᵀ := by
    simpa [_root_.Matrix.transpose_mul, hPinv_sym,
      show (Q⁻¹)ᵀ = Q⁻¹ from hQ.inv.isHermitian.eq] using congrArg _root_.Matrix.transpose
        (by simpa [_root_.Matrix.mul_assoc, _root_.Matrix.mul_nonsing_inv Q hQu] using
          congrArg (· * Q⁻¹) hPinvTQ : P⁻¹ * T = T * Q⁻¹)
  have hMz_eq : Tᵀ * P⁻¹ * T + sGSq⁻¹ • (1 : _root_.Matrix (Fin k) (Fin k) ℝ) = Mz := by
    have hmulQ : (Tᵀ * P⁻¹ * T + sGSq⁻¹ • 1) * Q = (sSq / sGSq) • 1 := by
      rw [_root_.Matrix.add_mul, _root_.Matrix.mul_assoc Tᵀ, _root_.Matrix.mul_assoc Tᵀ, hPinvTQ]
      simp only [Q, dualQuadMatrix, _root_.Matrix.smul_mul, _root_.Matrix.one_mul, smul_sub,
        smul_smul, inv_mul_cancel₀ hsGSq.ne', one_smul, div_eq_inv_mul]
      abel
    simpa [_root_.Matrix.mul_assoc, _root_.Matrix.mul_nonsing_inv Q hQu,
      Mz, condPrecMatrix, Q] using congrArg (· * Q⁻¹) hmulQ
  have hMzc : Mz *ᵥ c = Tᵀ *ᵥ (P⁻¹ *ᵥ x) := by
    rw [show Mz *ᵥ c = ((sGSq / sSq) * (sSq / sGSq)) • (Q⁻¹ *ᵥ (Tᵀ *ᵥ x)) by
      simp only [Mz, condPrecMatrix, Q, c, _root_.Matrix.smul_mulVec, _root_.Matrix.mulVec_smul,
        smul_smul], show (sGSq / sSq) * (sSq / sGSq) = 1 by field_simp, one_smul,
      _root_.Matrix.mulVec_mulVec, ← hTtPinv, ← _root_.Matrix.mulVec_mulVec]
  have hsym {m : ℕ} {A : _root_.Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A) (u v : Fin m → ℝ) :
      u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose, hA, dotProduct_comm]
  have hTdot (u : Fin k → ℝ) (v : Fin (mbar + k) → ℝ) : (T *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Tᵀ *ᵥ v) := by
    rw [dotProduct_comm, _root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose,
      dotProduct_comm]
  have hcMzc : c ⬝ᵥ (Mz *ᵥ c) = x ⬝ᵥ (P⁻¹ *ᵥ x) - sSq⁻¹ * (x ⬝ᵥ x) := by
    have hsub : (sGSq / sSq) • (T * Tᵀ * P⁻¹) = P⁻¹ - sSq⁻¹ • 1 := by
      rw [show (sGSq / sSq) • (T * Tᵀ * P⁻¹) = sSq⁻¹ • ((sSq • 1 - P) * P⁻¹) by
        simp [P, perturbationCov, T, ← _root_.Matrix.smul_mul, smul_smul, div_eq_inv_mul,
          mul_comm], _root_.Matrix.sub_mul, _root_.Matrix.smul_mul, _root_.Matrix.one_mul,
        _root_.Matrix.mul_nonsing_inv P hPu, smul_sub, smul_smul,
        inv_mul_cancel₀ hsSq.ne', one_smul]
    rw [hMzc, show c = (sGSq / sSq) • (Tᵀ *ᵥ x) from rfl, smul_dotProduct,
      dotProduct_comm (Tᵀ *ᵥ x), ← hTdot, _root_.Matrix.mulVec_mulVec,
      _root_.Matrix.mulVec_mulVec, ← smul_dotProduct, ← _root_.Matrix.smul_mulVec, hsub,
      dotProduct_comm]
    simp [_root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
      _root_.Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad_z : (T *ᵥ z) ⬝ᵥ (P⁻¹ *ᵥ (T *ᵥ z)) + sGSq⁻¹ * (z ⬝ᵥ z) = z ⬝ᵥ (Mz *ᵥ z) := by
    rw [← hMz_eq, _root_.Matrix.add_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← _root_.Matrix.mulVec_mulVec,
      ← _root_.Matrix.mulVec_mulVec, hTdot]
  simp only [_root_.Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  linarith [hsym hPinv_sym (T *ᵥ z) x, (hTdot z (P⁻¹ *ᵥ x)).trans (by rw [← hMzc]),
    hsym (show Mzᵀ = Mz from (posDef_condPrecMatrix hsGSq Rf hgap).isHermitian.eq) c z,
    hquad_z, hcMzc]

end Woodbury

/-! ### 3. Ideal perturbation preimage law and MP12 Section 5.4 Convolution Theorem -/

section ConvolutionTheorem

/-- Idealized MP12 Section 5.4 perturbation-convolution preimage distribution:
draw `p ← idealPerturbationLaw`, set `v = Hinv * (u - A * p)` modulo `q`, draw
`z ← gadgetCosetGaussian q w s_G _ v`, and return `p + [R; I] * z`. -/
@[expose] noncomputable def idealPerturbationSamplePre {n mbar w q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q))
    (s sG : ℝ) (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    (u : Fin n → ZMod q) : PMF (Fin (mbar + n * w) → ℤ) :=
  (idealPerturbationLaw (sSq := s ^ 2) (sGSq := sG ^ 2) (sq_nonneg sG)
      (flattenTrapdoor R) hgap).bind fun p =>
    let v : Fin n → ZMod q := Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p))
    (gadgetCosetGaussian q w sG hsG v).map fun z =>
      p + perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ fun k => z (finProdFinEquiv.symm k)

/-- Explicit TV-distance error bound of the MP12 Section 5.4 convolution theorem:
`1 - ((1 - δ_G) / (1 + δ_G)) ^ n * ((1 - δ_z) / (1 + δ_z))` where `δ_G = (1 + ε_G)^w - 1`
and `δ_z = (1 + ε_z)^{n * w} - 1`. -/
@[expose] noncomputable def mp12ConvError (n w : ℕ) (εG εz : ℝ) : ℝ :=
  let δG := (1 + εG) ^ w - 1
  let δz := (1 + εz) ^ (n * w) - 1
  1 - ((1 - δG) / (1 + δG)) ^ n * ((1 - δz) / (1 + δz))

/-- Nonnegativity of `mp12ConvError` for all nonnegative smoothing errors `εG, εz >= 0`. -/
theorem mp12ConvError_nonneg (n w : ℕ) {εG εz : ℝ} (hεG0 : 0 ≤ εG) (hεz0 : 0 ≤ εz) :
    0 ≤ mp12ConvError n w εG εz := by
  have habs {δ : ℝ} (hδ : 0 ≤ δ) : |(1 - δ) / (1 + δ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + δ), div_le_one (by linarith : 0 < 1 + δ),
      abs_le]
    constructor <;> linarith
  have hG : |((1 - ((1 + εG) ^ w - 1)) / (1 + ((1 + εG) ^ w - 1))) ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (habs (sub_nonneg.mpr (one_le_pow₀ (by linarith))))
  have hz : |(1 - ((1 + εz) ^ (n * w) - 1)) / (1 + ((1 + εz) ^ (n * w) - 1))| ≤ 1 :=
    habs (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have hprod : ((1 - ((1 + εG) ^ w - 1)) / (1 + ((1 + εG) ^ w - 1))) ^ n *
      ((1 - ((1 + εz) ^ (n * w) - 1)) / (1 + ((1 + εz) ^ (n * w) - 1))) ≤ 1 :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hG (abs_nonneg _)).trans (by linarith)
  simpa only [mp12ConvError, sub_nonneg] using hprod

private theorem covolume_scalarBasisMod_pos {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) :
    0 < ZLattice.covolume (Submodule.span ℤ (Set.range (scalarBasisModCols q w))) := by
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range (scalarBasisModCols q w))) := ⟨by
    rw [Submodule.span_span_of_tower ℤ ℝ]
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card (linearIndependent_scalarBasisModCols hq hqw)).trans (by simp))⟩
  exact ZLattice.covolume_pos _ _

private theorem gadgetMatrixMod_mulVec_apply {n q w : ℕ} (z : Fin n × Fin w → ℤ) (i : Fin n) :
    (gadgetMatrixMod q w *ᵥ (Int.cast ∘ z)) i =
      gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ fun j => z (i, j)) := by
  simp only [_root_.Matrix.mulVec, dotProduct, gadgetMatrixMod_apply, Function.comp_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun r _ hri => Finset.sum_eq_zero fun _ _ => by simp [hri.symm])
    (fun hm => (hm (Finset.mem_univ i)).elim)]
  simp [gadgetVectorMod_apply]

private theorem gaussianMass_scalarBasisMod_mem_Icc {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (sG : ℝ) (hsG : 0 < sG) {εG : ℝ} (hεG0 : 0 < εG)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤ sG)
    (u : ZMod q) :
    let L := Submodule.span ℤ (Set.range (scalarBasisModCols q w))
    let CG := sG ^ w / ZLattice.covolume L
    let δG := (1 + εG) ^ w - 1
    ZLattice.gaussianMass L sG (-gpvIntToEuclid (scalarDecompMod q w u)) ∈
      Set.Icc (CG * (1 - δG)) (CG * (1 + δG)) :=
  Cslib.ForMathlib.ZLattice.gaussianMass_mem_Icc_of_basis_gramSchmidt (scalarBasisModCols q w)
    (linearIndependent_scalarBasisModCols hq hqw) finrank_euclideanSpace_fin hsG hεG0
    (fun j => ((mul_le_mul_of_nonneg_left (norm_gramSchmidt_scalarBasisMod_le q w j)
      (ZLattice.smoothingParameter_nonneg _ _)).trans_eq (mul_comm _ _)).trans hηG)
    (-gpvIntToEuclid (scalarDecompMod q w u))

private theorem gaussianMass_condPrec_mem_Icc {mbar k : ℕ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (Rf : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm Rf ^ 2) < s ^ 2)
    {εz : ℝ} (hεz0 : 0 < εz)
    (hηz : s * ZLattice.smoothingParameter ZLattice.intLatticeReal εz ≤
      sG * Real.sqrt (s ^ 2 - sG ^ 2 * (1 + trapdoorSpectralNorm Rf ^ 2)))
    (c : Fin k → ℝ) :
    let hMz := posDef_condPrecMatrix (sq_pos_of_pos hsG) Rf hgap
    let Lz := MetricVec.intLattice hMz
    let Cz := (1 : ℝ) / ZLattice.covolume Lz
    let δz := (1 + εz) ^ k - 1
    ZLattice.gaussianMass Lz 1 (⟨c⟩ : MetricVec hMz) ∈
      Set.Icc (Cz * (1 - δz)) (Cz * (1 + δz)) := by
  intro hMz Lz Cz δz
  set rp := Real.sqrt (s ^ 2 - sG ^ 2 * (1 + trapdoorSpectralNorm Rf ^ 2))
  have hrp_pos : 0 < rp := Real.sqrt_pos.mpr (sub_pos.mpr hgap)
  have hgs_le (j : Fin k) : ‖gramSchmidt ℝ (MetricVec.stdBasis hMz) j‖ ≤ s / (sG * rp) := by
    refine (norm_gramSchmidt_le ℝ (MetricVec.stdBasis hMz) j).trans
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_)
    rw [MetricVec.norm_sq_eq, show (MetricVec.stdBasis hMz j).val ⬝ᵥ
        (condPrecMatrix (s ^ 2) (sG ^ 2) Rf *ᵥ (MetricVec.stdBasis hMz j).val) =
        (s ^ 2 / sG ^ 2) * (dualQuadMatrix (s ^ 2) (sG ^ 2) Rf)⁻¹ j j by
      simp [MetricVec.stdBasis, condPrecMatrix, _root_.Matrix.mulVec_single],
      div_pow, mul_pow, Real.sq_sqrt (sub_pos.mpr hgap).le]
    exact (mul_le_mul_of_nonneg_left (inv_diag_le_of_dotProduct_ge (sub_pos.mpr hgap)
      (dotProduct_dualQuadMatrix_ge (sq_nonneg sG) Rf) j) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)
  simpa only [Cz, Lz, MetricVec.intLattice, one_pow] using
    Cslib.ForMathlib.ZLattice.gaussianMass_mem_Icc_of_basis_gramSchmidt (MetricVec.stdBasis hMz)
      (MetricVec.linearIndependent_stdBasis hMz)
      ((MetricVec.linearEquiv hMz).finrank_eq.trans (Module.finrank_fin_fun ℝ))
      zero_lt_one hεz0
      (fun j => ((mul_le_mul_of_nonneg_left (hgs_le j)
        (ZLattice.smoothingParameter_nonneg _ _)).trans_eq (by ring)).trans
        ((div_le_one (mul_pos hsG hrp_pos)).mpr hηz)) ⟨c⟩

private theorem idealPerturbationSamplePre_apply_tsum {n mbar w q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q))
    (s sG : ℝ) (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    (u : Fin n → ZMod q) (x : Fin (mbar + n * w) → ℤ) :
    let Rf := flattenTrapdoor R
    idealPerturbationSamplePre A R Hinv s sG hsG hgap u x =
      ∑' z : Fin n × Fin w → ℤ,
        idealPerturbationLaw (sq_nonneg sG) Rf hgap
          (x - perturbationLiftMatrix (K := ℤ) Rf *ᵥ fun k => z (finProdFinEquiv.symm k)) *
        gadgetCosetGaussian q w sG hsG
          (Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘
            (x - perturbationLiftMatrix (K := ℤ) Rf *ᵥ
              fun k => z (finProdFinEquiv.symm k))))) z := by
  classical
  intro Rf
  rw [idealPerturbationSamplePre, PMF.bind_apply]
  dsimp only
  have hstep (p : Fin (mbar + n * w) → ℤ) :
      idealPerturbationLaw (sq_nonneg sG) Rf hgap p *
        ((gadgetCosetGaussian q w sG hsG
            (Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p)))).map
          fun z => p + perturbationLiftMatrix (K := ℤ) Rf *ᵥ
            fun k => z (finProdFinEquiv.symm k)) x =
      ∑' z : Fin n × Fin w → ℤ,
        if x = p + perturbationLiftMatrix (K := ℤ) Rf *ᵥ fun k => z (finProdFinEquiv.symm k) then
          idealPerturbationLaw (sq_nonneg sG) Rf hgap p *
            gadgetCosetGaussian q w sG hsG (Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p))) z
        else 0 := by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    by_cases h : x = p + perturbationLiftMatrix (K := ℤ) Rf *ᵥ fun k => z (finProdFinEquiv.symm k)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [tsum_congr hstep, tsum_comm]
  refine tsum_congr fun z => ?_
  let p₀ := x - perturbationLiftMatrix (K := ℤ) Rf *ᵥ fun k => z (finProdFinEquiv.symm k)
  rw [tsum_eq_single p₀]
  · exact ite_eq_left (by simp [p₀])
  · intro p hp
    exact ite_eq_right fun hEq => hp (eq_sub_of_add_eq hEq.symm)

private theorem idealPerturbationSamplePre_apply_ne_zero {n mbar w q : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {s sG : ℝ} (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    (u : Fin n → ZMod q) {x : Fin (mbar + n * w) → ℤ}
    (hneq : mpToModMatrix A *ᵥ (Int.cast ∘ x) ≠ u) :
    idealPerturbationSamplePre A R Hinv s sG hsG hgap u x = 0 := by
  rw [idealPerturbationSamplePre_apply_tsum]
  refine tsum_eq_zero_iff.mpr fun z => ?_
  set p := x - perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ
    fun k => z (finProdFinEquiv.symm k)
  set v := Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p))
  have hnot : ∃ i₀ : Fin n, gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ fun j => z (i₀, j)) ≠ v i₀ := by
    by_contra h
    push Not at h
    have hAx := mpToModMatrix_mulVec_lift_eq hTrap.1 p z
    dsimp only at hAx
    rw [show p + perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ
        (fun k => z (finProdFinEquiv.symm k)) = x by simp [p],
      show gadgetMatrixMod q w *ᵥ (Int.cast ∘ z) = v from
        funext fun i => (gadgetMatrixMod_mulVec_apply z i).trans (h i),
      _root_.Matrix.mulVec_mulVec, hH, _root_.Matrix.one_mulVec, add_sub_cancel] at hAx
    exact hneq hAx
  obtain ⟨i₀, hi₀⟩ := hnot
  rw [gadgetCosetGaussian_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) (by
    rw [scalarCosetGaussian_apply hq hqw sG hsG (v i₀) (fun j => z (i₀, j)), ite_eq_right hi₀,
      ENNReal.coe_zero]), mul_zero]

private theorem idealPerturbationSamplePre_term_eq {n mbar w q : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {s sG : ℝ} (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    {u : Fin n → ZMod q} {x : Fin (mbar + n * w) → ℤ}
    (hAx : mpToModMatrix A *ᵥ (Int.cast ∘ x) = u) (z : Fin n × Fin w → ℤ) :
    let Rf := flattenTrapdoor R
    let hM := (posDef_perturbationCov (sq_nonneg sG) Rf hgap).inv
    let hMz := posDef_condPrecMatrix (sq_pos_of_pos hsG) Rf hgap
    let LG := Submodule.span ℤ (Set.range (scalarBasisModCols q w))
    let T := perturbationLiftMatrix (K := ℝ) Rf
    let xR : Fin (mbar + n * w) → ℝ := fun i => (x i : ℝ)
    let c : Fin (n * w) → ℝ := (sG ^ 2 / s ^ 2) • (Tᵀ *ᵥ xR)
    let p := x - perturbationLiftMatrix (K := ℤ) Rf *ᵥ fun k => z (finProdFinEquiv.symm k)
    let zR : Fin (n * w) → ℝ := fun k => (z (finProdFinEquiv.symm k) : ℝ)
    let DG := ∏ i : Fin n, ZLattice.gaussianMass LG sG
      (-gpvIntToEuclid (scalarDecompMod q w ((gadgetMatrixMod q w *ᵥ (Int.cast ∘ z)) i)))
    idealPerturbationLaw (sq_nonneg sG) Rf hgap p *
        gadgetCosetGaussian q w sG hsG (Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p))) z =
      (Real.toNNReal ((gaussianWeight s (gpvIntToEuclid x) *
        gaussianWeight 1 ((⟨zR⟩ : MetricVec hMz) - (⟨c⟩ : MetricVec hMz))) /
          (ZLattice.gaussianMass (MetricVec.intLattice hM) 1 0 * DG)) : ℝ≥0) := by
  intro Rf hM hMz LG T xR c p zR DG
  have hv_eq : Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p)) =
      gadgetMatrixMod q w *ᵥ (Int.cast ∘ z) := by
    have hlift := mpToModMatrix_mulVec_lift_eq hTrap.1 p z
    simp only [p, Rf, sub_add_cancel, hAx] at hlift
    rw [show u - mpToModMatrix A *ᵥ (Int.cast ∘ p) =
        H *ᵥ (gadgetMatrixMod q w *ᵥ (Int.cast ∘ z)) by rw [hlift, add_sub_cancel_left],
      _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.inv_eq_right_inv hH,
      _root_.Matrix.nonsing_inv_mul H (hTrap.2.map _root_.Matrix.detMonoidHom),
      _root_.Matrix.one_mulVec]
  have hpR : (fun i => (p i : ℝ)) = xR - T *ᵥ zR := funext fun i => by
    simp only [p, xR, T, zR, Pi.sub_apply, Int.cast_sub, _root_.Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, perturbationLiftMatrix]
    cases finSumFinEquiv.symm i <;> simp
  rw [idealPerturbationLaw_apply, hv_eq, gadgetCosetGaussian_apply]
  simp_rw [fun i => (scalarCosetGaussian_apply hq hqw sG hsG
    ((gadgetMatrixMod q w *ᵥ (Int.cast ∘ z)) i) (fun j => z (i, j))).trans
    (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (ite_eq_left (gadgetMatrixMod_mulVec_apply z i).symm))]
  change ENNReal.ofReal _ * (∏ i : Fin n, ENNReal.ofReal _) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (gaussianWeight_pos _ _).le
      (ZLattice.gaussianMass_pos LG sG hsG _).le), Finset.prod_div_distrib,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
      (ZLattice.gaussianMass_pos (MetricVec.intLattice hM) 1 zero_lt_one 0).le), div_mul_div_comm]
  refine congrArg (fun a => ENNReal.ofReal (a / _)) ?_
  have hsum_sq : (∑ i : Fin n, ‖gpvIntToEuclid fun j => z (i, j)‖ ^ 2) = zR ⬝ᵥ zR := by
    rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [EuclideanSpace.norm_sq_eq, gpvIntToEuclid, zR, Equiv.symm_apply_apply,
      Real.norm_eq_abs, sq_abs, sq]
  have hGprod : (∏ i : Fin n, gaussianWeight sG (gpvIntToEuclid fun j => z (i, j))) =
      Real.exp (-Real.pi * ((sG ^ 2)⁻¹ * (zR ⬝ᵥ zR))) := by
    simp only [gaussianWeight, ← Real.exp_sum, ← hsum_sq, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
  have hx_norm : ‖gpvIntToEuclid x‖ ^ 2 = xR ⬝ᵥ xR := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, gpvIntToEuclid, xR, sq]
  rw [hGprod, ← Real.exp_add, hpR, show -Real.pi * _ + -Real.pi * _ =
    -Real.pi * (((xR - T *ᵥ zR) ⬝ᵥ ((perturbationCov (s ^ 2) (sG ^ 2) Rf)⁻¹ *ᵥ (xR - T *ᵥ zR))) +
      (sG ^ 2)⁻¹ * (zR ⬝ᵥ zR)) by ring,
    woodbury_complete_square (sq_pos_of_pos hsG) Rf hgap xR zR]
  simp only [gaussianWeight, hx_norm, MetricVec.norm_sq_eq,
    show ((⟨zR⟩ : MetricVec hMz) - ⟨c⟩).val = zR - c from rfl, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

private theorem sum_condPrec_gaussianWeight {n mbar w : ℕ} {s sG : ℝ} (hsG : 0 < sG)
    (Rf : _root_.Matrix (Fin mbar) (Fin (n * w)) ℤ)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm Rf ^ 2) < s ^ 2)
    (x : Fin (mbar + n * w) → ℤ) (c : Fin (n * w) → ℝ) :
    let hMz := posDef_condPrecMatrix (sq_pos_of_pos hsG) Rf hgap
    Summable (fun z : Fin n × Fin w → ℤ =>
      gaussianWeight s (gpvIntToEuclid x) *
        gaussianWeight 1 ((⟨fun k => (z (finProdFinEquiv.symm k) : ℝ)⟩ : MetricVec hMz) -
          (⟨c⟩ : MetricVec hMz))) ∧
    (∑' z : Fin n × Fin w → ℤ,
      gaussianWeight s (gpvIntToEuclid x) *
        gaussianWeight 1 ((⟨fun k => (z (finProdFinEquiv.symm k) : ℝ)⟩ : MetricVec hMz) -
          (⟨c⟩ : MetricVec hMz))) =
    gaussianWeight s (gpvIntToEuclid x) *
      ZLattice.gaussianMass (MetricVec.intLattice hMz) 1 ⟨c⟩ := by
  intro hMz
  let eLat : (Fin n × Fin w → ℤ) ≃ MetricVec.intLattice hMz :=
    ⟨fun z => ⟨⟨fun k => (z (finProdFinEquiv.symm k) : ℝ)⟩,
        (MetricVec.mem_intLattice_iff hMz _).mpr ⟨fun k => z (finProdFinEquiv.symm k), rfl⟩⟩,
      fun v p => Int.floor (v.val.val (finProdFinEquiv p)),
      fun _ => funext fun _ => by simp [Int.floor_intCast],
      fun v => Subtype.ext (MetricVec.ext (funext fun k => by
        obtain ⟨q', hq'⟩ := (MetricVec.mem_intLattice_iff hMz v.val).mp v.property
        simp only [Equiv.apply_symm_apply, ← hq', Int.floor_intCast]))⟩
  have h := ZLattice.summable_gaussianWeight (MetricVec.intLattice hMz) 1 zero_lt_one ⟨c⟩
  refine ⟨by simpa [Function.comp_def, eLat] using (h.mul_left _).comp_injective eLat.injective, ?_⟩
  simpa [eLat, tsum_mul_left, ZLattice.gaussianMass] using eLat.tsum_eq
    fun v => gaussianWeight s (gpvIntToEuclid x) * gaussianWeight 1 ((v : MetricVec hMz) - ⟨c⟩)

private theorem prod_gaussianMass_scalarBasisMod_bounds {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (sG : ℝ) (hsG : 0 < sG) {εG : ℝ} (hεG0 : 0 < εG) (hδG : (1 + εG) ^ w < 2)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤ sG)
    (v : Fin n → ZMod q) :
    let LG := Submodule.span ℤ (Set.range (scalarBasisModCols q w))
    let CG := sG ^ w / ZLattice.covolume LG
    let δG := (1 + εG) ^ w - 1
    let DG := ∏ i : Fin n, ZLattice.gaussianMass LG sG (-gpvIntToEuclid (scalarDecompMod q w (v i)))
    (CG * (1 - δG)) ^ n ≤ DG ∧ DG ≤ (CG * (1 + δG)) ^ n := by
  intro LG CG δG DG
  have hpt (i : Fin n) := gaussianMass_scalarBasisMod_mem_Icc hq hqw sG hsG hεG0 hηG (v i)
  refine ⟨?_, ?_⟩
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ => mul_nonneg (div_pos (pow_pos hsG w) (covolume_scalarBasisMod_pos hq hqw)).le
          (sub_nonneg.mpr (by linarith))) (fun i _ => (hpt i).1)
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => (ZLattice.gaussianMass_pos LG sG hsG _).le) (fun i _ => (hpt i).2)

private theorem idealPerturbationSamplePre_apply_coset_bounds {n mbar w q : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    {εG εz : ℝ} (hεG0 : 0 < εG) (hεz0 : 0 < εz)
    (hδG : (1 + εG) ^ w < 2)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤ sG)
    (hηz : s * ZLattice.smoothingParameter ZLattice.intLatticeReal εz ≤
      sG * Real.sqrt (s ^ 2 - sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2)))
    {u : Fin n → ZMod q} {x : Fin (mbar + n * w) → ℤ}
    (hAx : mpToModMatrix A *ᵥ (Int.cast ∘ x) = u) :
    let Rf := flattenTrapdoor R
    let hM := (posDef_perturbationCov (sq_nonneg sG) Rf hgap).inv
    let hMz := posDef_condPrecMatrix (sq_pos_of_pos hsG) Rf hgap
    let LG := Submodule.span ℤ (Set.range (scalarBasisModCols q w))
    let K := (1 / ZLattice.covolume (MetricVec.intLattice hMz)) /
      (ZLattice.gaussianMass (MetricVec.intLattice hM) 1 0 * (sG ^ w / ZLattice.covolume LG) ^ n)
    let δG := (1 + εG) ^ w - 1
    let δz := (1 + εz) ^ (n * w) - 1
    (Real.toNNReal (K * ((1 - δz) / (1 + δG) ^ n) * gaussianWeight s (gpvIntToEuclid x)) : ℝ≥0) ≤
      idealPerturbationSamplePre A R Hinv s sG hsG hgap u x ∧
    idealPerturbationSamplePre A R Hinv s sG hsG hgap u x ≤
      (Real.toNNReal (K * ((1 + δz) / (1 - δG) ^ n) *
        gaussianWeight s (gpvIntToEuclid x)) : ℝ≥0) := by
  intro Rf hM hMz LG K δG δz
  have hCG_pos : 0 < sG ^ w / ZLattice.covolume LG :=
    div_pos (pow_pos hsG w) (covolume_scalarBasisMod_pos hq hqw)
  have hZp_pos := ZLattice.gaussianMass_pos (MetricVec.intLattice hM) 1 zero_lt_one 0
  have h1mG : 0 < 1 - δG := by dsimp only [δG]; linarith
  have h1pG : 0 < 1 + δG := by linarith [one_le_pow₀ (n := w) (show (1 : ℝ) ≤ 1 + εG by linarith)]
  set c : Fin (n * w) → ℝ := (sG ^ 2 / s ^ 2) •
    ((perturbationLiftMatrix (K := ℝ) Rf)ᵀ *ᵥ fun i => (x i : ℝ))
  have hMz_icc := gaussianMass_condPrec_mem_Icc hs hsG Rf hgap hεz0 hηz c
  have hden_hi_pos := mul_pos hZp_pos (pow_pos (mul_pos hCG_pos h1pG) n)
  have hden_lo_pos := mul_pos hZp_pos (pow_pos (mul_pos hCG_pos h1mG) n)
  have hK_alg (a b : ℝ) (hb : 0 < b) : K * (a / b ^ n) * gaussianWeight s (gpvIntToEuclid x) =
      (gaussianWeight s (gpvIntToEuclid x) *
        (1 / ZLattice.covolume (MetricVec.intLattice hMz) * a)) /
      (ZLattice.gaussianMass (MetricVec.intLattice hM) 1 0 *
        (sG ^ w / ZLattice.covolume LG * b) ^ n) := by
    simp only [K, mul_pow]
    field_simp
  have hsum_div (d : ℝ) (hd : 0 < d) :
      ENNReal.ofReal ((gaussianWeight s (gpvIntToEuclid x) *
        ZLattice.gaussianMass (MetricVec.intLattice hMz) 1 ⟨c⟩) / d) =
      ∑' z : Fin n × Fin w → ℤ, ENNReal.ofReal ((gaussianWeight s (gpvIntToEuclid x) *
        gaussianWeight 1 ((⟨fun k => (z (finProdFinEquiv.symm k) : ℝ)⟩ : MetricVec hMz) -
          ⟨c⟩)) / d) := by
    have ⟨hsumm, hsum_eq⟩ := sum_condPrec_gaussianWeight (s := s) hsG Rf hgap x c
    rw [← hsum_eq, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun _ =>
      div_nonneg (mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le) hd.le)
      (hsumm.div_const d)]
  have hbd (z : Fin n × Fin w → ℤ) := prod_gaussianMass_scalarBasisMod_bounds hq hqw sG hsG
    hεG0 hδG hηG (gadgetMatrixMod q w *ᵥ (Int.cast ∘ z))
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal (hK_alg _ _ h1pG ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMz_icc.1 (gaussianWeight_pos _ _).le) hden_hi_pos.le))
      ((le_of_eq (hsum_div _ hden_hi_pos)).trans ?_),
    le_trans ?_ ((le_of_eq (hsum_div _ hden_lo_pos).symm).trans (ENNReal.ofReal_le_ofReal
      (hK_alg _ _ h1mG ▸ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMz_icc.2 (gaussianWeight_pos _ _).le) hden_lo_pos.le)))⟩
  · rw [idealPerturbationSamplePre_apply_tsum]
    refine tsum_le_tsum fun z =>
      (idealPerturbationSamplePre_term_eq hq hqw hTrap hH hsG hgap hAx z).symm ▸
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
          (mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le)
          (mul_pos hZp_pos (Finset.prod_pos fun _ _ => ZLattice.gaussianMass_pos LG sG hsG _))
          (mul_le_mul_of_nonneg_left (hbd z).2 hZp_pos.le))
  · rw [idealPerturbationSamplePre_apply_tsum]
    refine tsum_le_tsum fun z =>
      (idealPerturbationSamplePre_term_eq hq hqw hTrap hH hsG hgap hAx z).symm ▸
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
          (mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le) hden_lo_pos
          (mul_le_mul_of_nonneg_left (hbd z).1 hZp_pos.le))

/-- **MP12 Section 5.4 Convolution Theorem** ([MicciancioPeikert2012], customarily Theorem 5.4):
for any general modulus `1 <= q <= 2 ^ w`, `H`-tag `G`-trapdoor `R` with invertible tag
`H * Hinv = 1`, gadget width `s_G >= √5 * η_{ε_G}(ℤ)`, perturbation gap
`r_p² = s² - s_G² (1 + s₁(R)²) > 0`, and conditional smoothing `s * η_{ε_z}(ℤ) <= s_G * r_p`,
the perturbation-convolution law `idealPerturbationSamplePre` is within `mp12ConvError n w ε_G ε_z`
of the exact coset discrete Gaussian `modCosetGaussian (mpToModMatrix A) s hs t` for any preimage
`t` of `u`. -/
theorem idealPerturbationSamplePre_closeTo_modCosetGaussian {n mbar w q : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2)
    {εG εz : ℝ} (hεG0 : 0 < εG) (hεz0 : 0 < εz) (hδG : (1 + εG) ^ w < 2)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤ sG)
    (hηz : s * ZLattice.smoothingParameter ZLattice.intLatticeReal εz ≤
      sG * Real.sqrt (s ^ 2 - sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2)))
    {u : Fin n → ZMod q} {t : Fin (mbar + n * w) → ℤ}
    (ht : mpToModMatrix A *ᵥ (Int.cast ∘ t) = u) :
    CloseTo (idealPerturbationSamplePre A R Hinv s sG hsG hgap u)
      (modCosetGaussian (mpToModMatrix A) s hs t)
      (Real.toNNReal (mp12ConvError n w εG εz) : ℝ≥0) := by
  set δG := (1 + εG) ^ w - 1
  set δz := (1 + εz) ^ (n * w) - 1
  have h1mG : 0 < 1 - δG := by linarith
  have h1pG : 0 < 1 + δG := by linarith [one_le_pow₀ (n := w) (show (1 : ℝ) ≤ 1 + εG by linarith)]
  have h1pz : 0 < 1 + δz := by
    linarith [one_le_pow₀ (n := n * w) (show (1 : ℝ) ≤ 1 + εz by linarith)]
  refine CloseTo.of_le_apply (mp12ConvError_nonneg n w hεG0.le hεz0.le) fun x => ?_
  by_cases hδz : (1 + εz) ^ (n * w) < 2
  swap
  · rw [mp12ConvError, sub_sub_cancel, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (div_nonneg h1mG.le h1pG.le) n) (div_nonpos_of_nonpos_of_nonneg (by linarith)
      h1pz.le)), zero_mul]
    exact zero_le
  have h1mz : 0 < 1 - δz := by linarith
  set K := (1 / ZLattice.covolume (MetricVec.intLattice
      (posDef_condPrecMatrix (sq_pos_of_pos hsG) (flattenTrapdoor R) hgap))) /
    (ZLattice.gaussianMass (MetricVec.intLattice
        (posDef_perturbationCov (sq_nonneg sG) (flattenTrapdoor R) hgap).inv) 1 0 *
      (sG ^ w / ZLattice.covolume (Submodule.span ℤ (Set.range (scalarBasisModCols q w)))) ^ n)
  have hK_pos : 0 < K := div_pos (div_pos one_pos (ZLattice.covolume_pos _ _))
    (mul_pos (ZLattice.gaussianMass_pos _ 1 zero_lt_one 0)
      (pow_pos (div_pos (pow_pos hsG w) (covolume_scalarBasisMod_pos hq hqw)) n))
  set Zcos := ZLattice.gaussianMass (kernelLattice (mpToModMatrix A)) s (-gpvIntToEuclid t)
  have hZcos_pos : 0 < Zcos := ZLattice.gaussianMass_pos _ s hs _
  have hK_lower : 1 ≤ K * ((1 + δz) / (1 - δG) ^ n) * Zcos := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_one, ← (idealPerturbationSamplePre A R Hinv s sG hsG hgap u).tsum_coe]
    calc (∑' y, idealPerturbationSamplePre A R Hinv s sG hsG hgap u y)
        ≤ ∑' y, ENNReal.ofReal (K * ((1 + δz) / (1 - δG) ^ n) * Zcos) *
            modCosetGaussian (mpToModMatrix A) s hs t y := tsum_le_tsum fun y => by
          rw [modCosetGaussian_apply, ht]
          by_cases hcos : mpToModMatrix A *ᵥ (Int.cast ∘ y) = u
          · rw [ite_eq_left hcos]
            change _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
            rw [← ENNReal.ofReal_mul (by positivity), show K * ((1 + δz) / (1 - δG) ^ n) * Zcos *
                (gaussianWeight s (gpvIntToEuclid y) / Zcos) =
                K * ((1 + δz) / (1 - δG) ^ n) * gaussianWeight s (gpvIntToEuclid y) by field_simp]
            exact (idealPerturbationSamplePre_apply_coset_bounds hq hqw hTrap hH hs hsG hgap
              hεG0 hεz0 hδG hηG hηz hcos).2
          · rw [ite_eq_right hcos, ENNReal.coe_zero, mul_zero,
              idealPerturbationSamplePre_apply_ne_zero hq hqw hTrap hH hsG hgap u hcos]
      _ = ENNReal.ofReal (K * ((1 + δz) / (1 - δG) ^ n) * Zcos) := by
          rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [modCosetGaussian_apply, ht]
  by_cases hcos : mpToModMatrix A *ᵥ (Int.cast ∘ x) = u
  · rw [ite_eq_left hcos]
    change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
    rw [mp12ConvError, sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (idealPerturbationSamplePre_apply_coset_bounds
      hq hqw hTrap hH hs hsG hgap hεG0 hεz0 hδG hηG hηz hcos).1
    rw [div_pow, show ((1 - δG) ^ n / (1 + δG) ^ n) * ((1 - δz) / (1 + δz)) *
        (gaussianWeight s (gpvIntToEuclid x) / Zcos) = (1 / (Zcos * ((1 + δz) / (1 - δG) ^ n))) *
        (((1 - δz) / (1 + δG) ^ n) * gaussianWeight s (gpvIntToEuclid x)) by field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (mul_pos hZcos_pos (by positivity))).mpr (by linarith))
      (by positivity [gaussianWeight_pos s (gpvIntToEuclid x)])
  · rw [ite_eq_right hcos, ENNReal.coe_zero, mul_zero]
    exact zero_le

end ConvolutionTheorem

/-! ### 4. Checked concrete quantitative `< 1` non-vacuity witness -/

/-- Concrete quantitative `< 1` non-vacuity witness for
`idealPerturbationSamplePre_closeTo_modCosetGaussian` via `invertSyndromeMod` at prime modulus
`q = 5`, width `w = 3`, `n = 1`, `mbar = 1`, nonzero `Abar`, nonzero trapdoor `R`, non-identity
invertible tag `H`, nonzero syndrome `u = 3`, and `ε_G = ε_z = 1 / 100`. -/
private example :
    let Abar : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5) := fun _ _ => 2
    let R : _root_.Matrix (Fin 1) (Fin 1 × Fin 3) ℤ := fun _ _ => 1
    let H : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5) := fun _ _ => 2
    let Hinv : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5) := fun _ _ => 3
    let A := taggedMatrixMod 5 3 Abar R H
    let u : Fin 1 → ZMod 5 := fun _ => 3
    let t := invertSyndromeMod 5 Hinv R u
    ∃ (s sG : ℝ) (hs : 0 < s) (hsG : 0 < sG)
      (hgap : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2),
      CloseTo (idealPerturbationSamplePre A R Hinv s sG hsG hgap u)
        (modCosetGaussian (mpToModMatrix A) s hs t)
        (Real.toNNReal (mp12ConvError 1 3 (1 / 100) (1 / 100)) : ℝ≥0) ∧
        mpToModMatrix A *ᵥ (Int.cast ∘ t) = u ∧
        mp12ConvError 1 3 (1 / 100) (1 / 100) < 1 := by
  intro Abar R H Hinv A u t
  have hH : H * Hinv = 1 := by decide
  have hH_unit : IsUnit H := ⟨⟨H, Hinv, hH, by decide⟩, rfl⟩
  have hTrap : IsHTagTrapdoorMod 5 3 A R H := isHTagTrapdoorMod_taggedMatrixMod 5 3 Abar R hH_unit
  have ht : mpToModMatrix A *ᵥ (Int.cast ∘ t) = u :=
    mpToModMatrix_mulVec_invertSyndromeMod (by decide) (by decide) hTrap hH u
  let η := ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ)
  have hη0 : 0 ≤ η := ZLattice.smoothingParameter_nonneg _ _
  let M : ℝ := 1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2
  have hM : 1 ≤ M := by
    dsimp only [M]
    nlinarith [sq_nonneg (trapdoorSpectralNorm (flattenTrapdoor R))]
  let sG : ℝ := Real.sqrt 5 * η + 1
  have hsG : 0 < sG := by
    dsimp only [sG]
    positivity
  let s : ℝ := Real.sqrt 2 * sG * Real.sqrt M
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hs2 : s ^ 2 = 2 * sG ^ 2 * M := by
    dsimp only [s]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
  have hgap : sG ^ 2 * M < s ^ 2 := by
    rw [hs2]
    nlinarith [sq_pos_of_pos hsG]
  have hdiff : s ^ 2 - sG ^ 2 * M = (sG * Real.sqrt M) ^ 2 := by
    rw [hs2, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hηG : Real.sqrt 5 * η ≤ sG := by
    dsimp only [sG]
    linarith
  have hηz : s * η ≤ sG * Real.sqrt (s ^ 2 - sG ^ 2 * M) := by
    rw [hdiff, Real.sqrt_sq (by positivity)]
    have h25 : Real.sqrt 2 * η ≤ sG := by
      have : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
      dsimp only [sG]
      nlinarith
    calc s * η = (Real.sqrt 2 * η) * (sG * Real.sqrt M) := by
          dsimp only [s]
          ring
      _ ≤ sG * (sG * Real.sqrt M) := mul_le_mul_of_nonneg_right h25 (by positivity)
  have hclose := idealPerturbationSamplePre_closeTo_modCosetGaussian
    (hq := by decide) (hqw := by decide) hTrap hH hs hsG hgap
    (εG := 1 / 100) (εz := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    hηG hηz ht
  have herr : mp12ConvError 1 3 (1 / 100) (1 / 100) < 1 := by
    unfold mp12ConvError
    norm_num
  exact ⟨s, sG, hs, hsG, hgap, hclose, ht, herr⟩

end Cslib.Crypto.LWE.Trapdoor
