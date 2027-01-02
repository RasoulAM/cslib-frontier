/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Classical.CurieWeiss
public import CslibFrontier.MachineLearning.Hopfield.Classical.Dynamics
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Hopfield partition functions, quenched pressures, and Bogoliubov lower bound

Formalizes the finite-`N` partition functions, quenched pressures, zero-diagonal shift,
single-pattern gauge invariance, and deterministic Bogoliubov / Curie–Weiss lower bound for the
classical binary Hopfield model (tracked in #24372), following [Bovier1994] (background reference
only; no specific theorem number or locator is claimed).

## Main definitions

* `Cslib.MachineLearning.Hopfield.Classical.partition`,
  `Cslib.MachineLearning.Hopfield.Classical.normPartition`: unnormalized and `2^{-N}`-normalized
  with-diagonal Hebbian partition functions.
* `Cslib.MachineLearning.Hopfield.Classical.pressure`,
  `Cslib.MachineLearning.Hopfield.Classical.normPressure`: quenched pressures `N⁻¹ log Z`.
* `Cslib.MachineLearning.Hopfield.Classical.zeroDiagPartition`,
  `Cslib.MachineLearning.Hopfield.Classical.zeroDiagPressure`: zero-diagonal Hebbian partition
  function and pressure.

## Main results

* `Cslib.MachineLearning.Hopfield.Classical.energy_hebbianCoupling`,
  `Cslib.MachineLearning.Hopfield.Classical.energy_hebbianZeroDiag`: exact overlap quadratic-form
  and diagonal-shift identities connecting `Dynamics.lean` to the partition function.
* `Cslib.MachineLearning.Hopfield.Classical.zeroDiagPressure_eq`: exact zero-diagonal pressure
  shift `zeroDiagPressure β ξ = pressure β ξ - β * M / (2 * N)`.
* `Cslib.MachineLearning.Hopfield.Classical.partition_one_eq_const`: exact `M = 1` gauge
  invariance reducing any single pattern to the zero-field Curie–Weiss model.
* `Cslib.MachineLearning.Hopfield.Classical.normPressure_nonneg`,
  `Cslib.MachineLearning.Hopfield.Classical.normPressure_le_half_beta_mul`: deterministic
  two-sided bounds `0 ≤ normPressure β ξ ≤ β * M / 2`.
* `Cslib.MachineLearning.Hopfield.Classical.cwLimPressure_le_pressure`: deterministic Bogoliubov
  lower bound `cwLimPressure β ≤ pressure β ξ` for all `M ≥ 1`, `N ≥ 1`, `β ≥ 0`, and every
  pattern family `ξ`.
-/

namespace Cslib.MachineLearning.Hopfield.Classical

open Cslib.BitString
open scoped BigOperators

public noncomputable section

/-! ### Partition functions and quenched pressures -/

/-- Unnormalized classical Hopfield partition function (with-diagonal Hebbian Hamiltonian):
`Z_{N,M}(β, ξ) = ∑_{σ ∈ {±1}^N} exp ((β / (2 N)) ∑_μ (∑_i ξ^μ_i σ_i)²)`. -/
def partition {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  ∑ σ : Fin N → Bool,
    Real.exp (β / (2 * (N : ℝ)) * ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2)

/-- Defining equation of `partition`. -/
theorem partition_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    partition β ξ = ∑ σ : Fin N → Bool, Real.exp (β / (2 * (N : ℝ)) *
      ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2) := by
  rw [partition]

/-- `2^{-N}`-normalized classical Hopfield partition function (following [Bovier1994]):
`Z̃_{N,M}(β, ξ) = 𝔼_σ [exp ((β / (2 N)) ∑_μ (∑_i ξ^μ_i σ_i)²)]`. -/
def normPartition {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  𝔼 σ : Fin N → Bool,
    Real.exp (β / (2 * (N : ℝ)) * ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2)

/-- Defining equation of `normPartition`. -/
theorem normPartition_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    normPartition β ξ = 𝔼 σ : Fin N → Bool, Real.exp (β / (2 * (N : ℝ)) *
      ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2) := by
  rw [normPartition]

/-- Quenched Hopfield pressure `p_{N,M}(β, ξ) = N⁻¹ * log (partition β ξ)`. -/
def pressure {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (partition β ξ)

/-- Defining equation of `pressure`. -/
theorem pressure_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    pressure β ξ = (N : ℝ)⁻¹ * Real.log (partition β ξ) := by
  rw [pressure]

/-- `2^{-N}`-normalized quenched Hopfield pressure `p̃_{N,M}(β, ξ) = N⁻¹ * log (normPartition β ξ)`.
Equals `pressure β ξ - log 2` for `N ≥ 1`. -/
def normPressure {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (normPartition β ξ)

/-- Defining equation of `normPressure`. -/
theorem normPressure_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    normPressure β ξ = (N : ℝ)⁻¹ * Real.log (normPartition β ξ) := by
  rw [normPressure]

/-- Zero-diagonal classical Hopfield partition function
`∑_σ exp (-(β / N) * energy (hebbianZeroDiag ξ) 0 σ)`. -/
def zeroDiagPartition {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (-(β / (N : ℝ)) * energy (hebbianZeroDiag ξ) 0 σ)

/-- Defining equation of `zeroDiagPartition`. -/
theorem zeroDiagPartition_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    zeroDiagPartition β ξ =
      ∑ σ : Fin N → Bool, Real.exp (-(β / (N : ℝ)) * energy (hebbianZeroDiag ξ) 0 σ) := by
  rw [zeroDiagPartition]

/-- Zero-diagonal quenched Hopfield pressure `N⁻¹ * log (zeroDiagPartition β ξ)`. -/
def zeroDiagPressure {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (zeroDiagPartition β ξ)

/-- Defining equation of `zeroDiagPressure`. -/
theorem zeroDiagPressure_def {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    zeroDiagPressure β ξ = (N : ℝ)⁻¹ * Real.log (zeroDiagPartition β ξ) := by
  rw [zeroDiagPressure]

/-- `partition β ξ` is strictly positive for all `M, N : ℕ`, `β : ℝ`, and `ξ`. -/
theorem partition_pos {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    0 < partition β ξ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `normPartition β ξ = (2 ^ N)⁻¹ * partition β ξ`. -/
theorem normPartition_eq {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    normPartition β ξ = ((2 : ℝ) ^ N)⁻¹ * partition β ξ := by
  rw [normPartition_def, partition_def, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]

/-- `normPartition β ξ` is strictly positive for all `M, N : ℕ`, `β : ℝ`, and `ξ`. -/
theorem normPartition_pos {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    0 < normPartition β ξ := by
  rw [normPartition_eq]
  exact mul_pos (by positivity) (partition_pos β ξ)

/-- `pressure β ξ = log 2 + normPressure β ξ` for `N ≥ 1`. -/
theorem pressure_eq_log_two_add_norm {M N : ℕ} (hN : 0 < N)
    (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    pressure β ξ = Real.log 2 + normPressure β ξ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [pressure_def, normPressure_def, normPartition_eq,
    Real.log_mul (by positivity) (partition_pos β ξ).ne', Real.log_inv, Real.log_pow]
  field_simp [hNne]
  ring

/-! ### Energy identities, zero-diagonal shift, and gauge invariance -/

/-- Quadratic form identity connecting `Classical.energy (hebbianCoupling ξ) 0` to pattern overlaps.
-/
theorem energy_hebbianCoupling {M N : ℕ} (ξ : Fin M → Fin N → Bool) (σ : Fin N → Bool) :
    energy (hebbianCoupling ξ) 0 σ =
      -(1 / 2 : ℝ) * ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2 := by
  rw [energy_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  have hsq (μ : Fin M) :
      (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          signVal (ξ μ i) * signVal (ξ μ j) * signVal (σ i) * signVal (σ j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsq, hebbianCoupling_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

/-- Exact diagonal shift between `energy (hebbianZeroDiag ξ) 0` and
`energy (hebbianCoupling ξ) 0`. -/
theorem energy_hebbianZeroDiag {M N : ℕ} (ξ : Fin M → Fin N → Bool) (σ : Fin N → Bool) :
    energy (hebbianZeroDiag ξ) 0 σ =
      energy (hebbianCoupling ξ) 0 σ + (M : ℝ) * (N : ℝ) / 2 := by
  rw [energy_def, energy_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hrow (i : Fin N) :
      (∑ j : Fin N, hebbianCoupling ξ i j * signVal (σ i) * signVal (σ j)) -
      (∑ j : Fin N, hebbianZeroDiag ξ i j * signVal (σ i) * signVal (σ j)) = (M : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      hebbianCoupling_diag, hebbianZeroDiag_diag, Fintype.card_fin]
    have hrest :
        (∑ j ∈ Finset.univ.erase i, hebbianZeroDiag ξ i j * signVal (σ i) * signVal (σ j)) =
        ∑ j ∈ Finset.univ.erase i, hebbianCoupling ξ i j * signVal (σ i) * signVal (σ j) :=
      Finset.sum_congr rfl fun j hj => by
        simp [hebbianZeroDiag_apply, hebbianCoupling_apply, (Finset.ne_of_mem_erase hj).symm]
    rw [hrest, mul_assoc, signVal_mul_self, mul_one]
    ring
  have hsum : (∑ i : Fin N, ∑ j : Fin N, hebbianCoupling ξ i j * signVal (σ i) * signVal (σ j)) -
      (∑ i : Fin N, ∑ j : Fin N, hebbianZeroDiag ξ i j * signVal (σ i) * signVal (σ j)) =
      (M : ℝ) * (N : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- `partition β ξ` equals `∑ σ, exp (-(β / N) * energy (hebbianCoupling ξ) 0 σ)`. -/
theorem partition_eq_sum_exp_energy {M N : ℕ} (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    partition β ξ =
      ∑ σ : Fin N → Bool, Real.exp (-(β / (N : ℝ)) * energy (hebbianCoupling ξ) 0 σ) := by
  rw [partition_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [energy_hebbianCoupling]
  congr 1
  ring

/-- Exact zero-diagonal pressure shift: `zeroDiagPressure β ξ = pressure β ξ - β * M / (2 * N)`. -/
theorem zeroDiagPressure_eq {M N : ℕ} (hN : 0 < N) (β : ℝ) (ξ : Fin M → Fin N → Bool) :
    zeroDiagPressure β ξ = pressure β ξ - β * (M : ℝ) / (2 * (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hZ : zeroDiagPartition β ξ = Real.exp (-(β * (M : ℝ) / 2)) * partition β ξ := by
    rw [zeroDiagPartition_def, partition_eq_sum_exp_energy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [energy_hebbianZeroDiag, ← Real.exp_add]
    congr 1
    field_simp [hNne]
    ring
  rw [zeroDiagPressure_def, pressure_def, hZ,
    Real.log_mul (Real.exp_pos _).ne' (partition_pos β ξ).ne', Real.log_exp]
  ring

/-- Exact `M = 1` gauge invariance: every single pattern yields the same partition function as the
constant all-`false` pattern (Curie–Weiss). -/
theorem partition_one_eq_const {N : ℕ} (β : ℝ) (ξ : Fin 1 → Fin N → Bool) :
    partition β ξ = partition β (fun (_ : Fin 1) (_ : Fin N) => false) := by
  rw [partition_def, partition_def]
  have hinv : Function.Involutive (fun (σ : Fin N → Bool) i => ξ 0 i ^^ σ i) := by
    intro σ
    funext i
    dsimp only
    cases ξ 0 i <;> cases σ i <;> rfl
  let e : (Fin N → Bool) ≃ (Fin N → Bool) := hinv.toPerm
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  simp only [Fin.sum_univ_one, signVal_false, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change signVal (ξ 0 i) * signVal (ξ 0 i ^^ σ i) = signVal (σ i)
  rw [signVal_xor, ← mul_assoc, signVal_mul_self, one_mul]

/-! ### Deterministic pressure bounds and Bogoliubov lower bound -/

/-- `normPressure β ξ ≥ 0` for all `M, N : ℕ`, `β ≥ 0`, and `ξ`. -/
theorem normPressure_nonneg {M N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (ξ : Fin M → Fin N → Bool) :
    0 ≤ normPressure β ξ := by
  rw [normPressure_def]
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  have h1 : (1 : ℝ) = 𝔼 _σ : Fin N → Bool, (1 : ℝ) := (Fintype.expect_const (1 : ℝ)).symm
  rw [normPartition_def, h1]
  exact Finset.expect_le_expect fun _ _ => Real.one_le_exp
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Deterministic upper bound `normPressure β ξ ≤ β * M / 2` for `N ≥ 1`, `β ≥ 0`. -/
theorem normPressure_le_half_beta_mul {M N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β)
    (ξ : Fin M → Fin N → Bool) :
    normPressure β ξ ≤ β * (M : ℝ) / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZ : normPartition β ξ ≤ Real.exp ((N : ℝ) * (β * (M : ℝ) / 2)) := by
    have hconst : Real.exp ((N : ℝ) * (β * (M : ℝ) / 2)) =
        𝔼 _σ : Fin N → Bool, Real.exp ((N : ℝ) * (β * (M : ℝ) / 2)) :=
      (Fintype.expect_const _).symm
    rw [normPartition_def, hconst]
    refine Finset.expect_le_expect fun σ _ => Real.exp_le_exp.mpr ?_
    have hsum : ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2 ≤
        (M : ℝ) * (N : ℝ) ^ 2 := by
      calc ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2
          ≤ ∑ _μ : Fin M, (N : ℝ) ^ 2 := Finset.sum_le_sum fun μ _ => by
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            calc |∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)|
                ≤ ∑ i : Fin N, |signVal (ξ μ i) * signVal (σ i)| := Finset.abs_sum_le_sum_abs _ _
              _ = (N : ℝ) := by simp [abs_mul]
        _ = (M : ℝ) * (N : ℝ) ^ 2 := by simp
    calc β / (2 * (N : ℝ)) * _ ≤ β / (2 * (N : ℝ)) * ((M : ℝ) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) * (β * (M : ℝ) / 2) := by field_simp [hNpos.ne']
  rw [normPressure_def]
  have hlog := Real.log_le_log (normPartition_pos β ξ) hZ
  rw [Real.log_exp] at hlog
  calc (N : ℝ)⁻¹ * Real.log (normPartition β ξ)
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (β * (M : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = β * (M : ℝ) / 2 := by field_simp [hNpos.ne']

/-- Deterministic Bogoliubov lower bound (following [Bovier1994]): for all `M ≥ 1`, `N ≥ 1`,
`β ≥ 0`, and any pattern family `ξ`, `cwLimPressure β ≤ pressure β ξ`. -/
theorem cwLimPressure_le_pressure {M N : ℕ} (hM : 1 ≤ M) (hN : 0 < N)
    {β : ℝ} (hβ : 0 ≤ β) (ξ : Fin M → Fin N → Bool) :
    cwLimPressure β ≤ pressure β ξ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set m := cwSpontMag β
  rw [cwLimPressure_eq_at_spontMag hβ, pressure_eq_log_two_add_norm hN, normPressure_def]
  have hZ : Real.exp ((N : ℝ) * cwPhi β m) ≤ normPartition β ξ := by
    have hmgf : Real.exp ((N : ℝ) * Real.log (Real.cosh (β * m))) =
        𝔼 σ : Fin N → Bool,
          Real.exp ((β * m) * ∑ i : Fin N, signVal (ξ ⟨0, hM⟩ i) * signVal (σ i)) := by
      rw [expect_exp_mul_sum_mul_signVal (fun i => signVal (ξ ⟨0, hM⟩ i)) (β * m)]
      have hterm (i : Fin N) :
          Real.cosh ((β * m) * signVal (ξ ⟨0, hM⟩ i)) = Real.cosh (β * m) := by
        cases ξ ⟨0, hM⟩ i <;> simp [Real.cosh_neg]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.exp_log (Real.cosh_pos (β * m)), ← Real.exp_natCast_mul,
        Real.exp_log (Real.cosh_pos (β * m))]
    calc Real.exp ((N : ℝ) * cwPhi β m)
        = Real.exp (-((N : ℝ) * β * m ^ 2 / 2)) *
            Real.exp ((N : ℝ) * Real.log (Real.cosh (β * m))) := by
          rw [cwPhi_def, ← Real.exp_add]
          congr 1
          ring
      _ = 𝔼 σ : Fin N → Bool, Real.exp (-((N : ℝ) * β * m ^ 2 / 2)) *
            Real.exp ((β * m) * ∑ i : Fin N, signVal (ξ ⟨0, hM⟩ i) * signVal (σ i)) := by
          rw [hmgf, Finset.mul_expect]
      _ ≤ normPartition β ξ := by
          rw [normPartition_def]
          refine Finset.expect_le_expect fun σ _ => ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          set S := ∑ i : Fin N, signVal (ξ ⟨0, hM⟩ i) * signVal (σ i)
          have hsq : 0 ≤ β / (2 * (N : ℝ)) * (S - (N : ℝ) * m) ^ 2 := by positivity
          have hid : β / (2 * (N : ℝ)) * S ^ 2 -
              (-((N : ℝ) * β * m ^ 2 / 2) + (β * m) * S) =
              β / (2 * (N : ℝ)) * (S - (N : ℝ) * m) ^ 2 := by
            field_simp [hNpos.ne']
            ring
          have hle1 : β / (2 * (N : ℝ)) * S ^ 2 ≤
              β / (2 * (N : ℝ)) *
                ∑ μ : Fin M, (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum
                (f := fun μ : Fin M => (∑ i : Fin N, signVal (ξ μ i) * signVal (σ i)) ^ 2)
                (fun μ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
              (by positivity)
          linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hZ
  rw [Real.log_exp] at hlog
  have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)
  have heq : (N : ℝ)⁻¹ * ((N : ℝ) * cwPhi β m) = cwPhi β m := by field_simp [hNpos.ne']
  linarith

/-! ### Non-vacuity witness -/

/-- Positive non-vacuity witness in the ferromagnetic regime (`β = 2`, `M = 1`, `N = 1`):
`cwSpontMag 2 > 0` and the deterministic Bogoliubov lower bound holds. -/
private example :
    0 < cwSpontMag 2 ∧
      cwLimPressure 2 ≤ pressure (M := 1) (N := 1) 2 (fun _ _ => false) :=
  ⟨cwSpontMag_pos (by norm_num),
    cwLimPressure_le_pressure (by decide) (by decide) (by norm_num) (fun _ _ => false)⟩

end

end Cslib.MachineLearning.Hopfield.Classical
