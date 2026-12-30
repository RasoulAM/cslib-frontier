/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.SphereProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical self-attention (USA and SA) interaction energies and dissipation

Formalizes the pairwise interaction energies, velocity fields, unit-sphere invariance, and exact
energy-dissipation identities for unnormalized self-attention (USA) and normalized softmax
self-attention (SA) on the unit sphere of any real inner product space `E`, following
Geshkovski, Letrouit, Polyanskiy, and Rigollet [Geshkovski2025]:

* **General pairwise interaction energy (`interactionEnergy`):**
  `E_g(x) = (2 |ι|²)⁻¹ ∑_{i, j} g(⟪x_i, x_j⟫)` with exact master derivative
  `interactionEnergy_hasDerivAt` and unit-sphere upper bound `interactionEnergy_le_of_bound`.
* **Unnormalized self-attention (USA):** velocity field `usaVel`, sphere invariance
  `usa_sphere_invariant`, exact gradient-flow dissipation `usa_energy_deriv`, monotonicity
  `usa_energy_monotone`, and single-cluster equilibrium `consensus_is_usa_solution`.
* **Normalized softmax self-attention (SA):** partition function `saPartition` (with uniform
  sphere bounds `saPartition_ge`, `saPartition_le`), velocity field `saVel` (with `saVel_norm_le`),
  sphere invariance `sa_sphere_invariant`, energy `saEnergy`, exact weighted dissipation identity
  `sa_energy_deriv`, and monotonicity `sa_energy_monotone`.

## Main definitions

* `Cslib.MachineLearning.Transformers.GLPR.interactionEnergy`: pairwise interaction energy.
* `Cslib.MachineLearning.Transformers.GLPR.usaVel`: unnormalized self-attention velocity field.
* `Cslib.MachineLearning.Transformers.GLPR.saPartition`,
  `Cslib.MachineLearning.Transformers.GLPR.saVel`,
  `Cslib.MachineLearning.Transformers.GLPR.saEnergy`: softmax self-attention partition function,
  velocity field, and interaction energy.

## Main results

* `Cslib.MachineLearning.Transformers.GLPR.interactionEnergy_hasDerivAt`: master derivative
  formula for pairwise interaction energies.
* `Cslib.MachineLearning.Transformers.GLPR.usa_sphere_invariant`,
  `Cslib.MachineLearning.Transformers.GLPR.usa_energy_deriv`,
  `Cslib.MachineLearning.Transformers.GLPR.usa_energy_monotone`: USA sphere invariance and
  Lyapunov monotonicity.
* `Cslib.MachineLearning.Transformers.GLPR.sa_sphere_invariant`,
  `Cslib.MachineLearning.Transformers.GLPR.sa_energy_deriv`,
  `Cslib.MachineLearning.Transformers.GLPR.sa_energy_monotone`: SA sphere invariance, exact
  weighted dissipation identity, and Lyapunov monotonicity ([Geshkovski2025]).

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib Set
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Pairwise interaction energy -/

/-- General pairwise interaction energy on tokens `x : ι → E` for a scalar potential `g : ℝ → ℝ`:
`interactionEnergy g x = (2 * |ι|²)⁻¹ * ∑ i, ∑ j, g ⟪x i, x j⟫`. -/
def interactionEnergy (g : ℝ → ℝ) (x : ι → E) : ℝ :=
  (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, g ⟪x i, x j⟫

/-- Defining formula for `interactionEnergy`. -/
theorem interactionEnergy_def (g : ℝ → ℝ) (x : ι → E) :
    interactionEnergy g x = (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, g ⟪x i, x j⟫ := by
  rw [interactionEnergy]

/-- **Master derivative formula for pairwise interaction energy:** along any differentiable
curve `x_i'(t) = v_i`,
`d/dt E_g(x(t)) = |ι|⁻² * ∑ i, ⟪v i, ∑ j, g' ⟪x t i, x t j⟫ • x t j⟫`. -/
theorem interactionEnergy_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {x : ℝ → ι → E} {v : ι → E} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => interactionEnergy g (x s))
      (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ⟪v i, ∑ j : ι, g' ⟪x t i, x t j⟫ • x t j⟫) t := by
  have hpair (i j : ι) :
      HasDerivAt (fun s => g ⟪x s i, x s j⟫)
        (g' ⟪x t i, x t j⟫ * (⟪x t i, v j⟫ + ⟪v i, x t j⟫)) t :=
    (hg ⟪x t i, x t j⟫).comp t ((hx i).inner ℝ (hx j))
  have hsum : HasDerivAt (fun s => ∑ i : ι, ∑ j : ι, g ⟪x s i, x s j⟫)
      (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * (⟪x t i, v j⟫ + ⟪v i, x t j⟫)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hpair i j
  have hsymm :
      (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * (⟪x t i, v j⟫ + ⟪v i, x t j⟫)) =
      2 * ∑ i : ι, ⟪v i, ∑ j : ι, g' ⟪x t i, x t j⟫ • x t j⟫ := by
    have hsplit :
        (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * (⟪x t i, v j⟫ + ⟪v i, x t j⟫)) =
        (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * ⟪x t i, v j⟫) +
        (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * ⟪v i, x t j⟫) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * ⟪x t i, v j⟫) =
        (∑ i : ι, ∑ j : ι, g' ⟪x t i, x t j⟫ * ⟪v i, x t j⟫) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (x t j) (x t i), real_inner_comm (x t j) (v i)]
    rw [hsplit, hswap, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
  have htot := hsum.const_mul (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹
  rw [hsymm] at htot
  refine htot.congr_deriv ?_
  rw [mul_inv]
  ring

/-- Upper bound on `interactionEnergy g x` for unit-sphere configurations when `g ≤ M` on
`[-1, 1]`. -/
theorem interactionEnergy_le_of_bound [Nonempty ι] {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, g s ≤ M) {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    interactionEnergy g x ≤ M / 2 := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [interactionEnergy_def]
  have hmem (i j : ι) : ⟪x i, x j⟫ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]
    calc |⟪x i, x j⟫| ≤ ‖x i‖ * ‖x j‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hx i, hx j, mul_one]
  calc (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, g ⟪x i, x j⟫
      ≤ (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ _i : ι, ∑ _j : ι, M := by
        gcongr with i _ j _
        exact hg _ (hmem i j)
    _ = M / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-! ### Unnormalized self-attention (USA) -/

/-- The unnormalized self-attention (USA) velocity field for potential derivative `g'`:
`usaVel g' x i = sphereProj (x i) ((|ι| : ℝ)⁻¹ • ∑ j, g' ⟪x i, x j⟫ • x j)`. -/
def usaVel (g' : ℝ → ℝ) (x : ι → E) (i : ι) : E :=
  sphereProj (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪x i, x j⟫ • x j)

/-- Defining formula for `usaVel`. -/
theorem usaVel_def (g' : ℝ → ℝ) (x : ι → E) (i : ι) :
    usaVel g' x i = sphereProj (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪x i, x j⟫ • x j) := by
  rw [usaVel]

/-- Every USA trajectory with continuous `g'` starting on the unit sphere remains on the unit
sphere for all `t ∈ ℝ`. -/
theorem usa_sphere_invariant {g' : ℝ → ℝ} (hg' : Continuous g') {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t)
    (h0 : ∀ i, ‖x 0 i‖ = 1) (t : ℝ) (i : ι) :
    ‖x t i‖ = 1 := by
  have hc (j : ι) : Continuous (fun s => x s j) :=
    (show Differentiable ℝ (fun s => x s j) from fun s => (hx s j).differentiableAt).continuous
  let w : ℝ → E := fun s => (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪x s i, x s j⟫ • x s j
  have hw_cont : Continuous w := by
    dsimp only [w]
    fun_prop
  exact norm_eq_one_of_tangent_ode (fun s => by simpa [usaVel_def, w] using hx s i) hw_cont
    (h0 i) t

/-- **Exact USA energy-dissipation identity:** along any spherical USA trajectory,
`d/dt E_g(x(t)) = |ι|⁻¹ * ∑ i, ‖usaVel g' (x t) i‖²`. -/
theorem usa_energy_deriv {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {x : ℝ → ι → E} {t : ℝ} (hunit : ∀ i, ‖x t i‖ = 1)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) :
    HasDerivAt (fun s => interactionEnergy g (x s))
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖usaVel g' (x t) i‖ ^ 2) t := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simpa [hcard] using interactionEnergy_hasDerivAt hg hx
  · have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hmaster := interactionEnergy_hasDerivAt hg hx
    refine hmaster.congr_deriv ?_
    have hterm (i : ι) :
        ⟪usaVel g' (x t) i, ∑ j : ι, g' ⟪x t i, x t j⟫ • x t j⟫ =
          (Fintype.card ι : ℝ) * ‖usaVel g' (x t) i‖ ^ 2 := by
      let u : E := ∑ j : ι, g' ⟪x t i, x t j⟫ • x t j
      have hu : usaVel g' (x t) i = (Fintype.card ι : ℝ)⁻¹ • sphereProj (x t i) u := by
        rw [usaVel_def, sphereProj_smul]
      rw [hu, real_inner_smul_left, inner_sphereProj_eq_norm_sq (hunit i) u,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow]
      field_simp [hNpos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hNpos.ne']

/-- `interactionEnergy g` is monotone nondecreasing along any spherical USA trajectory. -/
theorem usa_energy_monotone {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {x : ℝ → ι → E} (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) :
    Monotone (fun t => interactionEnergy g (x t)) := by
  refine monotone_of_deriv_nonneg
    (fun t => (usa_energy_deriv hg (hunit t) (hx t)).differentiableAt) fun t => ?_
  rw [(usa_energy_deriv hg (hunit t) (hx t)).deriv]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Every constant single-cluster configuration `x_i(t) ≡ u` (`‖u‖ = 1`) is an equilibrium of the
USA flow. -/
theorem consensus_is_usa_solution (g' : ℝ → ℝ) {u : E} (hu : ‖u‖ = 1) (t : ℝ) (i : ι) :
    HasDerivAt (fun _ : ℝ => u) (usaVel g' (fun _ : ι => u) i) t := by
  have hzero : usaVel g' (fun _ : ι => u) i = 0 := by
    rw [usaVel_def]
    simp only [← Finset.sum_smul, ← mul_smul]
    exact sphereProj_self_smul hu _
  rw [hzero]
  exact hasDerivAt_const t u

/-! ### Normalized softmax self-attention (SA) -/

/-- The softmax partition function `Z_i(x) = ∑ j, exp (β * ⟪x i, x j⟫)` for token `i`. -/
def saPartition (β : ℝ) (x : ι → E) (i : ι) : ℝ :=
  ∑ j : ι, Real.exp (β * ⟪x i, x j⟫)

/-- Defining formula for `saPartition`. -/
theorem saPartition_def (β : ℝ) (x : ι → E) (i : ι) :
    saPartition β x i = ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) := by
  rw [saPartition]

/-- The softmax partition function is strictly positive for every token `i`. -/
theorem saPartition_pos (β : ℝ) (x : ι → E) (i : ι) :
    0 < saPartition β x i := by
  rw [saPartition_def]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩

/-- Uniform lower bound `|ι| * exp (-|β|) ≤ Z_i(x)` on the unit sphere. -/
theorem saPartition_ge (β : ℝ) {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    (Fintype.card ι : ℝ) * Real.exp (-|β|) ≤ saPartition β x i := by
  rw [saPartition_def]
  calc (Fintype.card ι : ℝ) * Real.exp (-|β|) = ∑ _j : ι, Real.exp (-|β|) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) := by
        gcongr with j _
        have hin : |⟪x i, x j⟫| ≤ 1 := by
          calc |⟪x i, x j⟫| ≤ ‖x i‖ * ‖x j‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hx i, hx j, mul_one]
        have habs : |β * ⟪x i, x j⟫| ≤ |β| := by
          rw [abs_mul]
          nlinarith [abs_nonneg β]
        exact (abs_le.mp habs).1

/-- Uniform upper bound `Z_i(x) ≤ |ι| * exp |β|` on the unit sphere. -/
theorem saPartition_le (β : ℝ) {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    saPartition β x i ≤ (Fintype.card ι : ℝ) * Real.exp |β| := by
  rw [saPartition_def]
  calc ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) ≤ ∑ _j : ι, Real.exp |β| := by
        gcongr with j _
        have hin : |⟪x i, x j⟫| ≤ 1 := by
          calc |⟪x i, x j⟫| ≤ ‖x i‖ * ‖x j‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hx i, hx j, mul_one]
        have habs : |β * ⟪x i, x j⟫| ≤ |β| := by
          rw [abs_mul]
          nlinarith [abs_nonneg β]
        exact (abs_le.mp habs).2
    _ = (Fintype.card ι : ℝ) * Real.exp |β| := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The normalized (softmax) self-attention (SA) velocity field:
`saVel β x i = (saPartition β x i)⁻¹ • sphereProj (x i) (∑ j, exp (β * ⟪x i, x j⟫) • x j)`. -/
def saVel (β : ℝ) (x : ι → E) (i : ι) : E :=
  (saPartition β x i)⁻¹ • sphereProj (x i) (∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j)

/-- Defining formula for `saVel`. -/
theorem saVel_def (β : ℝ) (x : ι → E) (i : ι) :
    saVel β x i =
      (saPartition β x i)⁻¹ • sphereProj (x i) (∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j) := by
  rw [saVel]

/-- On the unit sphere, every SA velocity has norm at most `1`. -/
theorem saVel_norm_le (β : ℝ) {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    ‖saVel β x i‖ ≤ 1 := by
  have hZpos : 0 < saPartition β x i := saPartition_pos β x i
  rw [saVel_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZpos.le)]
  calc (saPartition β x i)⁻¹ * ‖sphereProj (x i) (∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j)‖
      ≤ (saPartition β x i)⁻¹ * ‖∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j‖ := by
        gcongr
        exact norm_sphereProj_le (hx i) _
    _ ≤ (saPartition β x i)⁻¹ * ∑ j : ι, ‖Real.exp (β * ⟪x i, x j⟫) • x j‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = (saPartition β x i)⁻¹ * saPartition β x i := by
        congr 1
        rw [saPartition_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hx j, mul_one]
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

/-- The self-attention interaction energy
`saEnergy β x = (2 * β * |ι|²)⁻¹ * ∑ i, ∑ j, exp (β * ⟪x i, x j⟫)`. -/
def saEnergy (β : ℝ) (x : ι → E) : ℝ :=
  (2 * β * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, Real.exp (β * ⟪x i, x j⟫)

/-- Defining formula for `saEnergy`. -/
theorem saEnergy_def (β : ℝ) (x : ι → E) :
    saEnergy β x =
      (2 * β * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) := by
  rw [saEnergy]

/-- `saEnergy β` coincides with `interactionEnergy (fun s => β⁻¹ * Real.exp (β * s))`. -/
theorem saEnergy_eq_interactionEnergy (β : ℝ) (x : ι → E) :
    saEnergy β x = interactionEnergy (fun s => β⁻¹ * Real.exp (β * s)) x := by
  simp only [saEnergy_def, interactionEnergy_def, ← Finset.mul_sum, mul_inv]
  ring

/-- Every SA trajectory starting on the unit sphere remains on the unit sphere for all `t ∈ ℝ`. -/
theorem sa_sphere_invariant (β : ℝ) {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t)
    (h0 : ∀ i, ‖x 0 i‖ = 1) (t : ℝ) (i : ι) :
    ‖x t i‖ = 1 := by
  have hc (j : ι) : Continuous (fun s => x s j) :=
    (show Differentiable ℝ (fun s => x s j) from fun s => (hx s j).differentiableAt).continuous
  let w : ℝ → E := fun s =>
    (saPartition β (x s) i)⁻¹ • ∑ j : ι, Real.exp (β * ⟪x s i, x s j⟫) • x s j
  have hZ_cont : Continuous (fun s => saPartition β (x s) i) := by
    simp_rw [saPartition_def]
    fun_prop
  have hw_cont : Continuous w := by
    have hsum : Continuous (fun s => ∑ j : ι, Real.exp (β * ⟪x s i, x s j⟫) • x s j) := by
      fun_prop
    exact (hZ_cont.inv₀ fun s => (saPartition_pos β (x s) i).ne').smul hsum
  have hx' (s : ℝ) : HasDerivAt (fun τ => x τ i) (sphereProj (x s i) (w s)) s := by
    have hrew : sphereProj (x s i) (w s) = saVel β (x s) i := by
      simp [w, saVel_def, sphereProj_smul]
    rw [hrew]
    exact hx s i
  exact norm_eq_one_of_tangent_ode hx' hw_cont (h0 i) t

/-- **Exact SA weighted dissipation identity ([Geshkovski2025]):** for `β ≠ 0`, along any
spherical SA trajectory,
`d/dt E_β(x(t)) = |ι|⁻² * ∑ i, Z_i(t) * ‖saVel β (x t) i‖²`. -/
theorem sa_energy_deriv {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E} {t : ℝ}
    (hunit : ∀ i, ‖x t i‖ = 1) (hx : ∀ i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) :
    HasDerivAt (fun s => saEnergy β (x s))
      (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, saPartition β (x t) i * ‖saVel β (x t) i‖ ^ 2)
      t := by
  have hfun : (fun s => saEnergy β (x s)) =
      fun s => interactionEnergy (fun r => β⁻¹ * Real.exp (β * r)) (x s) :=
    funext fun s => saEnergy_eq_interactionEnergy β (x s)
  rw [hfun]
  have hpot (s : ℝ) : HasDerivAt (fun r => β⁻¹ * Real.exp (β * r)) (Real.exp (β * s)) s := by
    have h := (((hasDerivAt_id s).const_mul β).exp).const_mul β⁻¹
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp [hβ]
  have hmaster := interactionEnergy_hasDerivAt hpot hx
  refine hmaster.congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let Z : ℝ := saPartition β (x t) i
  let u : E := ∑ j : ι, Real.exp (β * ⟪x t i, x t j⟫) • x t j
  have hZpos : 0 < Z := saPartition_pos β (x t) i
  have hvel : saVel β (x t) i = Z⁻¹ • sphereProj (x t i) u := saVel_def β (x t) i
  rw [hvel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZpos.le), mul_pow,
    real_inner_smul_left, inner_sphereProj_eq_norm_sq (hunit i) u]
  field_simp [hZpos.ne']
  dsimp only [Z]
  ring

/-- For `β ≠ 0`, `saEnergy β` is monotone nondecreasing along any spherical SA trajectory. -/
theorem sa_energy_monotone {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E}
    (hunit : ∀ t i, ‖x t i‖ = 1) (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) :
    Monotone (fun t => saEnergy β (x t)) := by
  refine monotone_of_deriv_nonneg
    (fun t => (sa_energy_deriv hβ (hunit t) (hx t)).differentiableAt) fun t => ?_
  rw [(sa_energy_deriv hβ (hunit t) (hx t)).deriv]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (saPartition_pos β (x t) i).le (sq_nonneg _))

/-! ### Non-vacuity witness -/

/-- Witness: a constant unit-vector configuration on `ℝ` is a USA equilibrium. -/
private example (i : Fin 2) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (usaVel Real.exp (fun _ : Fin 2 => (1 : ℝ)) i) 0 :=
  consensus_is_usa_solution Real.exp (by simp) 0 i

end Cslib.MachineLearning.Transformers.GLPR
