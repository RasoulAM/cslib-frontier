/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart
public import CslibFrontier.MachineLearning.OnlineSGD.Model
import Mathlib.Tactic.Ring

/-!
# Gaussian Local-Field Closure and Macroscopic ODE Drift for One-Pass SGD

Second layer of the Online SGD order-parameter ODE limit stack tracked in #25617 (building on
`CslibFrontier.MachineLearning.OnlineSGD.Model`), crediting [SaadSolla1995] and
[GoldtAdvaniSaxeKrzakalaZdeborova2019] for the macroscopic generalization-error and ODE-drift
closure (no specific theorem number or locator claimed).

Under `x ∼ 𝒩(0, I_N)`, the joint student-teacher local-field vector
`(λ, ρ) = stackedWeightMat θ θ* *ᵥ x` on `Fin K ⊕ Fin M` has exact law
`gaussianVec (opCov (orderParamsOf θ θ*))` (`localFieldVec_map_eq_gaussianVec`), reusing
`Cslib.ForMathlib.ProbabilityTheory.gaussianVec`. This yields exact macroscopic closure of the
generalization error (`genError_eq_genErrorOP`), the five-block ODE drift vector field
`driftField = (driftR, driftQ, 0, 0, driftV)` with symmetry and fixed-point properties, and
exact closed-form linear-network formulas (`genErrorOP_id`, `driftR_id`, `driftQ_id`, `driftV_id`).

## Main definitions

* `Cslib.MachineLearning.OnlineSGD.localFieldVec`, `noiselessErr`, `fieldErr`: joint local fields
  and noiseless prediction error `Δ₀`.
* `Cslib.MachineLearning.OnlineSGD.genError`, `genErrorOP`: microscopic and macroscopic
  half-squared generalization errors.
* `Cslib.MachineLearning.OnlineSGD.driftR`, `driftQ`, `driftV`, `driftField`: macroscopic ODE
  drift blocks and full vector field on `OrderParams K M`.

## Main results

* `localFieldVec_map_eq_gaussianVec`, `genError_eq_genErrorOP`: exact Gaussian local-field law and
  generalization-error closure.
* `driftQ_symm`, `driftV_of_etaV_zero`, `driftField_eq_zero_of_fieldErr_ae_zero`: structural
  properties of the ODE drift.
* `genErrorOP_id`, `driftR_id`, `driftQ_id`, `driftV_id`: exact linear-network closure formulas
  via `Cslib.ForMathlib.ProbabilityTheory.integral_mul_gaussianVec`.

## References

* [D. Saad and S. A. Solla, *On-line learning in soft committee machines*][SaadSolla1995],
  Phys. Rev. E 52(4), 4225–4243.
* [S. Goldt, M. S. Advani, A. M. Saxe, F. Krzakala, and L. Zdeborová, *Dynamics of stochastic
  gradient descent for two-layer neural networks in the teacher-student
  setup*][GoldtAdvaniSaxeKrzakalaZdeborova2019], NeurIPS 32, 6979–6989.
-/

public noncomputable section

namespace Cslib.MachineLearning.OnlineSGD

open Matrix MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators

/-! ## 1. Joint Local-Field Law and Generalization-Error Closure -/

section LocalFieldAndGenError

/-- Joint `(Fin K ⊕ Fin M)`-indexed local-field vector `(λ, ρ) = stackedWeightMat θ θ* *ᵥ x`. -/
def localFieldVec {K M N : ℕ} (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) : Fin K ⊕ Fin M → ℝ :=
  stackedWeightMat θ θStar *ᵥ x

/-- Defining equation of `localFieldVec`. -/
theorem localFieldVec_def {K M N : ℕ} (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) : localFieldVec θ θStar x = stackedWeightMat θ θStar *ᵥ x := by rfl

/-- Student coordinate of `localFieldVec`. -/
@[simp] theorem localFieldVec_inl {K M N : ℕ} (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) (i : Fin K) :
    localFieldVec θ θStar x (Sum.inl i) = localField (θ.w i) x := by
  simp [localFieldVec_def, stackedWeightMat_def, Matrix.mulVec, dotProduct, localField_def,
    Finset.sum_div, div_mul_eq_mul_div]

/-- Teacher coordinate of `localFieldVec`. -/
@[simp] theorem localFieldVec_inr {K M N : ℕ} (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) (n : Fin M) :
    localFieldVec θ θStar x (Sum.inr n) = localField (θStar.w n) x := by
  simp [localFieldVec_def, stackedWeightMat_def, Matrix.mulVec, dotProduct, localField_def,
    Finset.sum_div, div_mul_eq_mul_div]

/-- Exact finite-`N` joint Gaussianity of `(λ, ρ)` under `x ∼ 𝒩(0, I_N)`. -/
theorem localFieldVec_map_eq_gaussianVec {K M N : ℕ}
    (θ : NetWeights K N) (θStar : NetWeights M N) :
    (Measure.pi fun _ : Fin N => gaussianReal 0 1).map (localFieldVec θ θStar) =
      gaussianVec (opCov (orderParamsOf θ θStar)) := by
  rw [← gaussianVec_one]
  change (gaussianVec (1 : Matrix (Fin N) (Fin N) ℝ)).map (stackedWeightMat θ θStar *ᵥ ·) = _
  simpa only [Matrix.mul_one, opCov_orderParamsOf_eq_mul_transpose] using
    gaussianVec_map Matrix.PosSemidef.one (stackedWeightMat θ θStar)

/-- Noiseless microscopic prediction error `Δ₀(x) = φ(x, θ) - φ(x, θ*)`. -/
def noiselessErr {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) : ℝ :=
  netOutput g θ x - netOutput g θStar x

/-- Defining equation of `noiselessErr`. -/
theorem noiselessErr_def {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N) (θStar : NetWeights M N)
    (x : Fin N → ℝ) :
    noiselessErr g θ θStar x = netOutput g θ x - netOutput g θStar x := by rfl

/-- `sgdErr` decomposes as `noiselessErr - σ * ζ`. -/
theorem sgdErr_eq_noiselessErr_sub {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N)
    (θStar : NetWeights M N) (σ : ℝ) (x : Fin N → ℝ) (ζ : ℝ) :
    sgdErr g θ θStar σ x ζ = noiselessErr g θ θStar x - σ * ζ := by
  rw [sgdErr_def, noiselessErr_def]

/-- Noiseless prediction error `Δ₀(z) = ∑ k, v_k g(z (inl k)) - ∑ n, v*_n g(z (inr n))`
as a function of the joint local-field vector `z : Fin K ⊕ Fin M → ℝ`. -/
def fieldErr {K M : ℕ} (g : ℝ → ℝ) (m : OrderParams K M) (z : Fin K ⊕ Fin M → ℝ) : ℝ :=
  (∑ k : Fin K, opV m k * g (z (Sum.inl k))) -
    (∑ n : Fin M, opVStar m n * g (z (Sum.inr n)))

/-- Defining equation of `fieldErr`. -/
theorem fieldErr_def {K M : ℕ} (g : ℝ → ℝ) (m : OrderParams K M) (z : Fin K ⊕ Fin M → ℝ) :
    fieldErr g m z =
      (∑ k : Fin K, opV m k * g (z (Sum.inl k))) -
        (∑ n : Fin M, opVStar m n * g (z (Sum.inr n))) := by rfl

/-- Evaluating `fieldErr` on `localFieldVec θ θ* x` recovers `noiselessErr`. -/
theorem fieldErr_localFieldVec {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N)
    (θStar : NetWeights M N) (x : Fin N → ℝ) :
    fieldErr g (orderParamsOf θ θStar) (localFieldVec θ θStar x) =
      noiselessErr g θ θStar x := by
  simp [fieldErr_def, noiselessErr_def, netOutput_def]

private lemma measurable_fieldErr {K M : ℕ} {g : ℝ → ℝ} (hg : Measurable g)
    (m : OrderParams K M) : Measurable (fieldErr g m) := by
  unfold fieldErr
  exact (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (hg.comp (measurable_pi_apply _))).sub
    (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul (hg.comp (measurable_pi_apply _)))

private lemma measurable_localFieldVec {K M N : ℕ} (θ : NetWeights K N) (θStar : NetWeights M N) :
    Measurable (localFieldVec θ θStar) := by
  refine measurable_pi_iff.mpr fun a => ?_
  change Measurable fun x : Fin N → ℝ => ∑ j : Fin N, stackedWeightMat θ θStar a j * x j
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

/-- Microscopic half-squared generalization error
`ε_g(θ, θ*) = (1 / 2) 𝔼_{x ∼ 𝒩(0, I_N)}[(φ(x, θ) - φ(x, θ*))²]`. -/
def genError {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N) (θStar : NetWeights M N) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ x, (noiselessErr g θ θStar x) ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- Defining equation of `genError`. -/
theorem genError_def {K M N : ℕ} (g : ℝ → ℝ) (θ : NetWeights K N) (θStar : NetWeights M N) :
    genError g θ θStar = (1 / 2 : ℝ) *
      ∫ x, (noiselessErr g θ θStar x) ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by rfl

/-- Macroscopic half-squared generalization error
`ε_g(m) = (1 / 2) 𝔼_{z ∼ 𝒩(0, C(m))}[Δ₀(z)²]`. -/
def genErrorOP {K M : ℕ} (g : ℝ → ℝ) (m : OrderParams K M) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (fieldErr g m z) ^ 2 ∂gaussianVec (opCov m)

/-- Defining equation of `genErrorOP`. -/
theorem genErrorOP_def {K M : ℕ} (g : ℝ → ℝ) (m : OrderParams K M) :
    genErrorOP g m = (1 / 2 : ℝ) * ∫ z, (fieldErr g m z) ^ 2 ∂gaussianVec (opCov m) := by rfl

/-- `genErrorOP g m ≥ 0` for all `g` and `m`. -/
theorem genErrorOP_nonneg {K M : ℕ} (g : ℝ → ℝ) (m : OrderParams K M) : 0 ≤ genErrorOP g m :=
  mul_nonneg (one_div_nonneg.mpr zero_le_two) (integral_nonneg fun _ => sq_nonneg _)

/-- Exact closure of generalization error: `genError g θ θ* = genErrorOP g (orderParamsOf θ θ*)`
for every measurable `g` and every `K, M, N : ℕ`. -/
theorem genError_eq_genErrorOP {K M N : ℕ} {g : ℝ → ℝ} (hg : Measurable g)
    (θ : NetWeights K N) (θStar : NetWeights M N) :
    genError g θ θStar = genErrorOP g (orderParamsOf θ θStar) := by
  rw [genError_def, genErrorOP_def, ← localFieldVec_map_eq_gaussianVec]
  congr 1
  have hfe : Measurable (fun z : Fin K ⊕ Fin M → ℝ => (fieldErr g (orderParamsOf θ θStar) z) ^ 2) :=
    (measurable_fieldErr hg _).pow_const 2
  rw [integral_map (measurable_localFieldVec θ θStar).aemeasurable hfe.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [fieldErr_localFieldVec]

end LocalFieldAndGenError

/-! ## 2. Macroscopic ODE Drift Vector Field -/

section DriftVectorField

/-- `R`-block of the macroscopic ODE drift `f_R(m)_{in} = -η_w v_i ⟨Δ₀ g'(λ_i) ρ_n⟩`. -/
def driftR {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    Matrix (Fin K) (Fin M) ℝ :=
  Matrix.of fun i n => -(p.ηw * opV m i) *
    ∫ z, fieldErr g m z * g' (z (Sum.inl i)) * z (Sum.inr n) ∂gaussianVec (opCov m)

/-- Defining equation of `driftR`. -/
theorem driftR_def {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    driftR g g' p m = Matrix.of fun i n => -(p.ηw * opV m i) *
      ∫ z, fieldErr g m z * g' (z (Sum.inl i)) * z (Sum.inr n) ∂gaussianVec (opCov m) := by rfl

/-- `Q`-block of the macroscopic ODE drift:
`f_Q(m)_{ik} = -η_w v_i ⟨Δ₀ g'(λ_i) λ_k⟩ - η_w v_k ⟨Δ₀ g'(λ_k) λ_i⟩`
`+ η_w² v_i v_k ⟨Δ₀² g'(λ_i) g'(λ_k)⟩ + η_w² v_i v_k σ² ⟨g'(λ_i) g'(λ_k)⟩`. -/
def driftQ {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i k =>
    -(p.ηw * opV m i) *
        (∫ z, fieldErr g m z * g' (z (Sum.inl i)) * z (Sum.inl k) ∂gaussianVec (opCov m)) -
      (p.ηw * opV m k) *
        (∫ z, fieldErr g m z * g' (z (Sum.inl k)) * z (Sum.inl i) ∂gaussianVec (opCov m)) +
      (p.ηw ^ 2 * opV m i * opV m k) *
        (∫ z, (fieldErr g m z) ^ 2 * g' (z (Sum.inl i)) * g' (z (Sum.inl k))
          ∂gaussianVec (opCov m)) +
      (p.ηw ^ 2 * opV m i * opV m k * p.σ ^ 2) *
        (∫ z, g' (z (Sum.inl i)) * g' (z (Sum.inl k)) ∂gaussianVec (opCov m))

/-- Defining equation of `driftQ`. -/
theorem driftQ_def {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    driftQ g g' p m =
      Matrix.of fun i k =>
        -(p.ηw * opV m i) *
            (∫ z, fieldErr g m z * g' (z (Sum.inl i)) * z (Sum.inl k) ∂gaussianVec (opCov m)) -
          (p.ηw * opV m k) *
            (∫ z, fieldErr g m z * g' (z (Sum.inl k)) * z (Sum.inl i) ∂gaussianVec (opCov m)) +
          (p.ηw ^ 2 * opV m i * opV m k) *
            (∫ z, (fieldErr g m z) ^ 2 * g' (z (Sum.inl i)) * g' (z (Sum.inl k))
              ∂gaussianVec (opCov m)) +
          (p.ηw ^ 2 * opV m i * opV m k * p.σ ^ 2) *
            (∫ z, g' (z (Sum.inl i)) * g' (z (Sum.inl k)) ∂gaussianVec (opCov m)) := by rfl

/-- `v`-block of the macroscopic ODE drift `f_v(m)_i = -η_v ⟨Δ₀ g(λ_i)⟩`. -/
def driftV {K M : ℕ} (g : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) : Fin K → ℝ :=
  fun i => -p.ηv * ∫ z, fieldErr g m z * g (z (Sum.inl i)) ∂gaussianVec (opCov m)

/-- Defining equation of `driftV`. -/
theorem driftV_def {K M : ℕ} (g : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    driftV g p m =
      fun i => -p.ηv * ∫ z, fieldErr g m z * g (z (Sum.inl i)) ∂gaussianVec (opCov m) := by rfl

/-- Full macroscopic ODE drift vector field `f(m) = (f_R(m), f_Q(m), 0, 0, f_v(m))`. -/
def driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    OrderParams K M :=
  mkOrderParams (driftR g g' p m) (driftQ g g' p m) 0 0 (driftV g p m)

/-- Defining equation of `driftField`. -/
theorem driftField_def {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    driftField g g' p m =
      mkOrderParams (driftR g g' p m) (driftQ g g' p m) 0 0 (driftV g p m) := by rfl

/-- `opR` projection of `driftField`. -/
@[simp] theorem opR_driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    opR (driftField g g' p m) = driftR g g' p m := by
  rw [driftField_def, opR_mk]

/-- `opQ` projection of `driftField`. -/
@[simp] theorem opQ_driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    opQ (driftField g g' p m) = driftQ g g' p m := by
  rw [driftField_def, opQ_mk]

/-- `opT` projection of `driftField` is `0`. -/
@[simp] theorem opT_driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    opT (driftField g g' p m) = 0 := by
  rw [driftField_def, opT_mk]

/-- `opVStar` projection of `driftField` is `0`. -/
@[simp] theorem opVStar_driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    opVStar (driftField g g' p m) = 0 := by
  rw [driftField_def, opVStar_mk]

/-- `opV` projection of `driftField`. -/
@[simp] theorem opV_driftField {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M) :
    opV (driftField g g' p m) = driftV g p m := by
  rw [driftField_def, opV_mk]

/-- When `ηv = 0`, the second-layer drift `driftV` vanishes identically. -/
theorem driftV_of_etaV_zero {K M : ℕ} (g : ℝ → ℝ) {p : SgdParams} (hp : p.ηv = 0)
    (m : OrderParams K M) : driftV g p m = 0 := by
  ext i
  simp [driftV_def, hp]

/-- `driftQ` is always symmetric in `(i, k)`. -/
theorem driftQ_symm {K M : ℕ} (g g' : ℝ → ℝ) (p : SgdParams) (m : OrderParams K M)
    (i k : Fin K) : driftQ g g' p m i k = driftQ g g' p m k i := by
  simp only [driftQ_def, Matrix.of_apply]
  have h1 : (fun z : Fin K ⊕ Fin M → ℝ =>
      (fieldErr g m z) ^ 2 * g' (z (Sum.inl i)) * g' (z (Sum.inl k))) =
      fun z => (fieldErr g m z) ^ 2 * g' (z (Sum.inl k)) * g' (z (Sum.inl i)) := by ext z; ring
  have h2 : (fun z : Fin K ⊕ Fin M → ℝ => g' (z (Sum.inl i)) * g' (z (Sum.inl k))) =
      fun z => g' (z (Sum.inl k)) * g' (z (Sum.inl i)) := by ext z; ring
  rw [h1, h2]
  ring

/-- When `σ = 0` and `fieldErr g m = 0` a.e. under `gaussianVec (opCov m)`, `m` is an exact fixed
point of `driftField` with zero generalization error. -/
theorem driftField_eq_zero_of_fieldErr_ae_zero {K M : ℕ} (g g' : ℝ → ℝ) {p : SgdParams}
    (hσ : p.σ = 0) {m : OrderParams K M}
    (hae : ∀ᵐ z ∂gaussianVec (opCov m), fieldErr g m z = 0) :
    driftField g g' p m = 0 ∧ genErrorOP g m = 0 := by
  have h0 := (norm_orderParams_le_iff (m := (0 : OrderParams K M)) (B := 0) le_rfl).mp (by simp)
  constructor
  · refine orderParams_ext ?_ ?_ ?_ ?_ ?_
    · ext i n
      simp only [opR_driftField, driftR_def, Matrix.of_apply]
      rw [integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]), mul_zero,
        (abs_nonpos_iff.mp (h0.1 i n)).symm]
    · ext i k
      simp only [opQ_driftField, driftQ_def, Matrix.of_apply, hσ]
      rw [integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]),
        integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]),
        integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]),
        abs_nonpos_iff.mp (h0.2.1 i k)]
      ring
    · ext n l
      rw [opT_driftField, Matrix.zero_apply, abs_nonpos_iff.mp (h0.2.2.1 n l)]
    · ext n
      rw [opVStar_driftField, Pi.zero_apply, abs_nonpos_iff.mp (h0.2.2.2.1 n)]
    · ext i
      simp only [opV_driftField, driftV_def]
      rw [integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]), mul_zero,
        (abs_nonpos_iff.mp (h0.2.2.2.2 i)).symm]
  · rw [genErrorOP_def, integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz]), mul_zero]

end DriftVectorField

/-! ## 3. Exact Linear Specialization -/

section LinearSpecialization

private lemma integral_fieldErr_id_mul_eval {K M : ℕ} {m : OrderParams K M} (hm : IsValidOP m)
    (b : Fin K ⊕ Fin M) :
    ∫ z, fieldErr id m z * z b ∂gaussianVec (opCov m) =
      (∑ j : Fin K, opV m j * opCov m (Sum.inl j) b) -
        (∑ l : Fin M, opVStar m l * opCov m (Sum.inr l) b) := by
  have hint (a : Fin K ⊕ Fin M) : Integrable (fun z => z a * z b) (gaussianVec (opCov m)) :=
    integrable_mul_gaussianVec (opCov m) a b
  have hexp : (fun z : Fin K ⊕ Fin M → ℝ => fieldErr id m z * z b) = fun z =>
      (∑ j : Fin K, opV m j * (z (Sum.inl j) * z b)) -
        (∑ l : Fin M, opVStar m l * (z (Sum.inr l) * z b)) := by
    ext z
    simp only [fieldErr_def, id_eq, sub_mul, Finset.sum_mul, mul_assoc]
  rw [hexp, integral_sub
      (integrable_finsetSum _ fun j _ => (hint _).const_mul _)
      (integrable_finsetSum _ fun l _ => (hint _).const_mul _),
    integral_finsetSum _ (fun j _ => (hint _).const_mul _),
    integral_finsetSum _ (fun l _ => (hint _).const_mul _)]
  simp_rw [integral_const_mul, integral_mul_gaussianVec ((isValidOP_iff m).mp hm)]

/-- Exact closed-form generalization error for a linear two-layer network (`g = id`). -/
theorem genErrorOP_id {K M : ℕ} {m : OrderParams K M} (hm : IsValidOP m) :
    genErrorOP id m =
      (1 / 2 : ℝ) * (∑ i : Fin K, ∑ k : Fin K, opV m i * opV m k * opQ m i k) +
      (1 / 2 : ℝ) * (∑ n : Fin M, ∑ l : Fin M, opVStar m n * opVStar m l * opT m n l) -
      ∑ i : Fin K, ∑ n : Fin M, opV m i * opVStar m n * opR m i n := by
  have hint (a b : Fin K ⊕ Fin M) : Integrable (fun z => z a * z b) (gaussianVec (opCov m)) :=
    integrable_mul_gaussianVec (opCov m) a b
  have hexp : (fun z : Fin K ⊕ Fin M → ℝ => (fieldErr id m z) ^ 2) = fun z =>
      (∑ i : Fin K, ∑ k : Fin K, (opV m i * opV m k) * (z (Sum.inl i) * z (Sum.inl k))) +
      (∑ n : Fin M, ∑ l : Fin M, (opVStar m n * opVStar m l) * (z (Sum.inr n) * z (Sum.inr l))) -
      2 * (∑ i : Fin K, ∑ n : Fin M,
        (opV m i * opVStar m n) * (z (Sum.inl i) * z (Sum.inr n))) := by
    ext z
    rw [fieldErr_def, sub_sq]
    simp only [id_eq, sq, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∑ i : Fin K, ∑ k : Fin K, opV m k * z (Sum.inl k) * (opV m i * z (Sum.inl i)) =
        ∑ i : Fin K, ∑ k : Fin K, opV m i * opV m k * (z (Sum.inl i) * z (Sum.inl k)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ n : Fin M, ∑ l : Fin M,
        opVStar m l * z (Sum.inr l) * (opVStar m n * z (Sum.inr n)) =
        ∑ n : Fin M, ∑ l : Fin M, opVStar m n * opVStar m l * (z (Sum.inr n) * z (Sum.inr l)) :=
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => by ring
    have h3 : ∑ n : Fin M, ∑ i : Fin K,
        2 * (opV m i * z (Sum.inl i)) * (opVStar m n * z (Sum.inr n)) =
        ∑ i : Fin K, ∑ n : Fin M,
          2 * (opV m i * opVStar m n * (z (Sum.inl i) * z (Sum.inr n))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring
    rw [h1, h2, h3]; ring
  have hi1 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun k _ =>
      (hint (Sum.inl i) (Sum.inl k)).const_mul (opV m i * opV m k)
  have hi2 := integrable_finsetSum Finset.univ fun n _ =>
    integrable_finsetSum Finset.univ fun l _ =>
      (hint (Sum.inr n) (Sum.inr l)).const_mul (opVStar m n * opVStar m l)
  have hi3 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun n _ =>
      (hint (Sum.inl i) (Sum.inr n)).const_mul (opV m i * opVStar m n)
  have hi12 : Integrable (fun z : Fin K ⊕ Fin M → ℝ =>
      (∑ i : Fin K, ∑ k : Fin K, (opV m i * opV m k) * (z (Sum.inl i) * z (Sum.inl k))) +
      (∑ n : Fin M, ∑ l : Fin M, (opVStar m n * opVStar m l) * (z (Sum.inr n) * z (Sum.inr l))))
      (gaussianVec (opCov m)) := hi1.add hi2
  rw [genErrorOP_def, hexp, integral_sub hi12 (hi3.const_mul 2), integral_add hi1 hi2,
    integral_const_mul,
    integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _),
    integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _),
    integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun _ _ => (hint _ _).const_mul _), integral_const_mul,
    integral_mul_gaussianVec ((isValidOP_iff m).mp hm)]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂]
  ring

/-- Exact `R`-drift for a linear two-layer network (`g = id, g' ≡ 1`). -/
theorem driftR_id {K M : ℕ} (p : SgdParams) {m : OrderParams K M} (hm : IsValidOP m)
    (i : Fin K) (n : Fin M) :
    driftR id (fun _ => 1) p m i n =
      p.ηw * opV m i *
        ((∑ l : Fin M, opVStar m l * opT m n l) - (∑ j : Fin K, opV m j * opR m j n)) := by
  simp only [driftR_def, Matrix.of_apply, mul_one]
  rw [integral_fieldErr_id_mul_eval hm (Sum.inr n)]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
  have hT : ∑ l : Fin M, opVStar m l * opT m l n = ∑ l : Fin M, opVStar m l * opT m n l :=
    Finset.sum_congr rfl fun l _ => by rw [hm.opT_symm l n]
  rw [hT]; ring

/-- Exact `Q`-drift for a linear two-layer network (`g = id, g' ≡ 1`). -/
theorem driftQ_id {K M : ℕ} (p : SgdParams) {m : OrderParams K M} (hm : IsValidOP m)
    (i k : Fin K) :
    driftQ id (fun _ => 1) p m i k =
      p.ηw * opV m i *
        ((∑ l : Fin M, opVStar m l * opR m k l) - (∑ j : Fin K, opV m j * opQ m k j)) +
      p.ηw * opV m k *
        ((∑ l : Fin M, opVStar m l * opR m i l) - (∑ j : Fin K, opV m j * opQ m i j)) +
      p.ηw ^ 2 * opV m i * opV m k * (2 * genErrorOP id m + p.σ ^ 2) := by
  simp only [driftQ_def, Matrix.of_apply, mul_one]
  rw [integral_fieldErr_id_mul_eval hm (Sum.inl k),
    integral_fieldErr_id_mul_eval hm (Sum.inl i), genErrorOP_def]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.transpose_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hQ (a : Fin K) : ∑ j : Fin K, opV m j * opQ m j a = ∑ j : Fin K, opV m j * opQ m a j :=
    Finset.sum_congr rfl fun j _ => by rw [hm.opQ_symm j a]
  rw [hQ k, hQ i]; ring

/-- Exact `v`-drift for a linear two-layer network (`g = id`). -/
theorem driftV_id {K M : ℕ} (p : SgdParams) {m : OrderParams K M} (hm : IsValidOP m)
    (i : Fin K) :
    driftV id p m i =
      p.ηv * ((∑ n : Fin M, opVStar m n * opR m i n) - (∑ j : Fin K, opV m j * opQ m i j)) := by
  simp only [driftV_def, id_eq]
  rw [integral_fieldErr_id_mul_eval hm (Sum.inl i)]
  simp only [opCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.transpose_apply]
  have hQ : ∑ j : Fin K, opV m j * opQ m j i = ∑ j : Fin K, opV m j * opQ m i j :=
    Finset.sum_congr rfl fun j _ => by rw [hm.opQ_symm j i]
  rw [hQ]; ring

/-- Non-vacuity witness: for `K = M = 1`, `N = 2`, the valid state `m = (0, 1, 1, 1, 1)` with
`p = ⟨1, 1, 0⟩` and linear activation `g = id, g' = 1` has `genErrorOP = 1`, `driftR = 1`,
`driftQ = 0`, `driftV = -1`, and admits a microscopic realization `(θ, θ*)` with `genError = 1`. -/
private example :
    let m : OrderParams 1 1 := mkOrderParams 0 1 1 (fun _ => 1) (fun _ => 1)
    let p : SgdParams := ⟨1, 1, 0⟩
    genErrorOP id m = 1 ∧ driftR id (fun _ => 1) p m 0 0 = 1 ∧
      driftQ id (fun _ => 1) p m 0 0 = 0 ∧ driftV id p m 0 = -1 ∧
      ∃ (θ : NetWeights 1 2) (θStar : NetWeights 1 2),
        orderParamsOf θ θStar = m ∧ genError id θ θStar = 1 := by
  intro m p
  have hm : IsValidOP m := by
    rw [isValidOP_iff, opCov_def, opQ_mk, opR_mk, opT_mk, transpose_zero, Matrix.fromBlocks_one]
    exact Matrix.PosSemidef.one
  have hgen : genErrorOP id m = 1 := by
    rw [genErrorOP_id hm]
    simp only [m, opQ_mk, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.zero_apply,
      Matrix.one_apply_eq]; ring
  have hR : driftR id (fun _ => 1) p m 0 0 = 1 := by
    rw [driftR_id p hm]
    simp only [m, p, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.zero_apply,
      Matrix.one_apply_eq]; ring
  have hQ : driftQ id (fun _ => 1) p m 0 0 = 0 := by
    rw [driftQ_id p hm, hgen]
    simp only [m, p, opQ_mk, opR_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.zero_apply,
      Matrix.one_apply_eq]; ring
  have hV : driftV id p m 0 = -1 := by
    rw [driftV_id p hm]
    simp only [m, p, opQ_mk, opR_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.zero_apply,
      Matrix.one_apply_eq]; ring
  obtain ⟨θ, θStar, hreal⟩ := exists_weights_of_isValidOP (N := 2) (by omega) hm
  refine ⟨hgen, hR, hQ, hV, θ, θStar, hreal, ?_⟩
  rw [genError_eq_genErrorOP measurable_id, hreal, hgen]

end LinearSpecialization

end Cslib.MachineLearning.OnlineSGD
