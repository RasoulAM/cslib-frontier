/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Classical.Dynamics
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPRV (1987) storage capacity and one-step error correction for classical Hopfield networks

Formalizes the finite-`N` and asymptotic storage-capacity achievability bounds of McEliece,
Posner, Rodemich, and Venkatesh [McEliece1987] for classical binary Hopfield networks under both
zero-diagonal (`hebbianZeroDiag`) and with-diagonal (`hebbianCoupling`) Hebbian couplings, with
zero thresholds and uniform i.i.d. Rademacher patterns `ξ : Fin M → Fin N → Bool` (averaged via
`Fintype.expect` `𝔼`):

* **Crosstalk sub-Gaussian tail (`expect_crosstalk_ge_le`):** for `m ≥ 1` interfering patterns,
  `N ≥ 2`, and `t ≥ 0`, `ℙ(crosstalk s τ i η ≥ t) ≤ exp (-t² / (2 m (N - 1)))`, proved directly
  from `Cslib.BitString.dens_sum_mul_signVal_ge_le` via a sign-flipping bijection on
  `Fin m × Fin N → Bool`.
* **Finite-`N` stability & recovery bounds:** `mprv_neuron_error_prob_le`,
  `mprv_single_stability_prob_le`, `mprv_all_stability_prob_le`,
  `mprv_single_recovery_prob_le`, `mprv_all_recovery_prob_le`.
* **Asymptotic thresholds ([McEliece1987]):**
  - Single-pattern one-step recovery from Hamming radius `ρ N` (`ρ < 1/2`) and exact stability
    for `M(N) ≤ C (1 - 2ρ)² N / log N` with `C < 1/2` (`mprv_single_recovery_tendsto_zero`,
    `mprv_single_stability_tendsto_zero`).
  - All-pattern simultaneous one-step recovery and exact stability for
    `M(N) ≤ C (1 - 2ρ)² N / log N` with `C < 1/4` (`mprv_all_recovery_tendsto_zero`,
    `mprv_all_stability_tendsto_zero`).

## Main definitions

* `Cslib.MachineLearning.Hopfield.Classical.crosstalk`: off-diagonal interference from `m`
  other patterns on neuron `i`.

## Main results

* `Cslib.MachineLearning.Hopfield.Classical.expect_crosstalk_ge_le`: finite-`N` sub-Gaussian
  tail bound for crosstalk.
* `Cslib.MachineLearning.Hopfield.Classical.mprv_single_stability_prob_le`,
  `Cslib.MachineLearning.Hopfield.Classical.mprv_all_stability_prob_le`: finite-`N` single- and
  all-pattern stability error bounds.
* `Cslib.MachineLearning.Hopfield.Classical.mprv_single_recovery_tendsto_zero`,
  `Cslib.MachineLearning.Hopfield.Classical.mprv_single_stability_tendsto_zero`: `C < 1/2`
  single-pattern capacity.
* `Cslib.MachineLearning.Hopfield.Classical.mprv_all_recovery_tendsto_zero`,
  `Cslib.MachineLearning.Hopfield.Classical.mprv_all_stability_tendsto_zero`: `C < 1/4`
  all-pattern simultaneous capacity.

## References

* [R. J. McEliece, E. C. Posner, E. R. Rodemich, and S. S. Venkatesh, *The capacity of the
  Hopfield associative memory*][McEliece1987], IEEE Trans. Inform. Theory 33(4), 461–482.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Classical

open Cslib.BitString Filter
open scoped BigOperators Topology

/-! ### Off-diagonal crosstalk -/

/-- Off-diagonal crosstalk from `m` interfering patterns `η : Fin m → Fin N → Bool` against
target sign `s` at neuron `i` and probe `τ`:
`∑ ν, (-signVal s * signVal (η ν i)) * ∑ j ≠ i, signVal (η ν j) * signVal (τ j)`. -/
def crosstalk {m N : ℕ} (s : Bool) (τ : Fin N → Bool) (i : Fin N)
    (η : Fin m → Fin N → Bool) : ℝ :=
  ∑ ν : Fin m, (-signVal s * signVal (η ν i)) *
    ∑ j ∈ Finset.univ.erase i, signVal (η ν j) * signVal (τ j)

/-- Defining formula for `crosstalk`. -/
theorem crosstalk_def {m N : ℕ} (s : Bool) (τ : Fin N → Bool) (i : Fin N)
    (η : Fin m → Fin N → Bool) :
    crosstalk s τ i η = ∑ ν : Fin m, (-signVal s * signVal (η ν i)) *
      ∑ j ∈ Finset.univ.erase i, signVal (η ν j) * signVal (τ j) := by
  rw [crosstalk]

/-! ### Finite uniform-expectation helpers -/

private theorem expect_indicator_nonneg {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    0 ≤ 𝔼 x : α, if P x then (1 : ℝ) else 0 :=
  Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num

private theorem expect_indicator_mono {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    (𝔼 x : α, if P x then (1 : ℝ) else 0) ≤ 𝔼 x : α, if Q x then (1 : ℝ) else 0 :=
  Finset.expect_le_expect fun x _ => by
    by_cases hp : P x
    · simp [hp, h x hp]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> norm_num

private theorem expect_indicator_exists_le {α ι : Type*} [Fintype α] [Fintype ι]
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] [DecidablePred fun x => ∃ i, P i x] :
    (𝔼 x : α, if ∃ i, P i x then (1 : ℝ) else 0) ≤
      ∑ i : ι, 𝔼 x : α, if P i x then (1 : ℝ) else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases h : ∃ i, P i x
  · obtain ⟨i₀, hi₀⟩ := h
    rw [ite_eq_left ⟨i₀, hi₀⟩]
    calc (1 : ℝ) = if P i₀ x then 1 else 0 := by rw [ite_eq_left hi₀]
      _ ≤ ∑ i : ι, if P i x then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun i => if P i x then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

private theorem expect_insertNth_le {m N : ℕ} (μ : Fin (m + 1))
    (P : (Fin (m + 1) → Fin N → Bool) → Prop) [DecidablePred P]
    {B : ℝ} (hB : ∀ x : Fin N → Bool,
      (𝔼 η : Fin m → Fin N → Bool, if P (μ.insertNth x η) then (1 : ℝ) else 0) ≤ B) :
    (𝔼 ξ : Fin (m + 1) → Fin N → Bool, if P ξ then (1 : ℝ) else 0) ≤ B := by
  let e : ((Fin N → Bool) × (Fin m → Fin N → Bool)) ≃ (Fin (m + 1) → Fin N → Bool) :=
    { toFun := fun p => μ.insertNth p.1 p.2
      invFun := fun ξ => (ξ μ, fun j => ξ (μ.succAbove j))
      left_inv := fun ⟨x, η⟩ => by ext <;> simp
      right_inv := fun ξ => by
        funext ν
        refine Fin.succAboveCases μ ?_ ?_ ν <;> simp }
  have h1 : (𝔼 ξ : Fin (m + 1) → Fin N → Bool, if P ξ then (1 : ℝ) else 0) =
      𝔼 p : (Fin N → Bool) × (Fin m → Fin N → Bool),
        if P (μ.insertNth p.1 p.2) then (1 : ℝ) else 0 :=
    (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
  rw [h1, Fintype.expect_prod_type]
  calc (𝔼 x : Fin N → Bool, 𝔼 η : Fin m → Fin N → Bool,
          if P (μ.insertNth x η) then (1 : ℝ) else 0)
      ≤ 𝔼 _x : Fin N → Bool, B := Finset.expect_le_expect fun x _ => hB x
    _ = B := Finset.expect_const Finset.univ_nonempty _

/-! ### Crosstalk sub-Gaussian tail and signal-plus-crosstalk decompositions -/

/-- **Non-asymptotic crosstalk sub-Gaussian tail bound:** for `m ≥ 1` i.i.d. uniform binary
interfering patterns, `N ≥ 2`, and `t ≥ 0`,
`ℙ(crosstalk s τ i η ≥ t) ≤ exp (-t² / (2 m (N - 1)))`. -/
theorem expect_crosstalk_ge_le {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    (s : Bool) (τ : Fin N → Bool) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 η : Fin m → Fin N → Bool, if t ≤ crosstalk s τ i η then (1 : ℝ) else 0) ≤
      Real.exp (-(t ^ 2) / (2 * ((m : ℝ) * ((N - 1 : ℕ) : ℝ)))) := by
  classical
  let e : (Fin m × Fin N → Bool) ≃ (Fin m → Fin N → Bool) :=
    { toFun := fun z ν j => if j = i then z (ν, i) else (!s ^^ (z (ν, i) ^^ τ j)) ^^ z (ν, j)
      invFun := fun η p =>
        if p.2 = i then η p.1 i else (!s ^^ (η p.1 i ^^ τ p.2)) ^^ η p.1 p.2
      left_inv := fun z => by
        funext ⟨ν, j⟩
        by_cases hj : j = i
        · subst hj
          simp
        · simp only [↓reduceIte, hj]
          cases s <;> cases z (ν, i) <;> cases τ j <;> cases z (ν, j) <;> rfl
      right_inv := fun η => by
        funext ν j
        by_cases hj : j = i
        · subst hj
          simp
        · simp only [↓reduceIte, hj]
          cases s <;> cases η ν i <;> cases τ j <;> cases η ν j <;> rfl }
  let a : Fin m × Fin N → ℝ := fun p => if p.2 = i then 0 else 1
  have hrew (z : Fin m × Fin N → Bool) :
      crosstalk s τ i (e z) = ∑ p : Fin m × Fin N, a p * signVal (z p) := by
    rw [crosstalk_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [a, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, hji, signVal_xor, signVal_not, one_mul]
    have hs := signVal_sq s
    have hz := signVal_sq (z (ν, i))
    have ht' := signVal_sq (τ j)
    calc (-signVal s * signVal (z (ν, i))) *
          (-signVal s * (signVal (z (ν, i)) * signVal (τ j)) * signVal (z (ν, j)) *
            signVal (τ j))
        = signVal s ^ 2 * signVal (z (ν, i)) ^ 2 * signVal (τ j) ^ 2 * signVal (z (ν, j)) := by
          ring
      _ = signVal (z (ν, j)) := by
          rw [hs, hz, ht']
          ring
  have hV : 0 < (m : ℝ) * ((N - 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (by omega))
  have ha : ∑ p : Fin m × Fin N, a p ^ 2 ≤ (m : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner (ν : Fin m) : ∑ j : Fin N, a (ν, j) ^ 2 = ((N - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : ∀ j ∈ Finset.univ.erase i, a (ν, j) ^ 2 = (1 : ℝ) := fun j hj => by
        simp [a, Finset.ne_of_mem_erase hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp [a]
    simp [hinner]
  rw [← Fintype.expect_equiv e
    (fun z => if t ≤ crosstalk s τ i (e z) then (1 : ℝ) else 0)
    (fun η => if t ≤ crosstalk s τ i η then (1 : ℝ) else 0)
    (fun _ => rfl)]
  simp_rw [hrew]
  rw [Fintype.expect_boole]
  exact dens_sum_mul_signVal_ge_le a hV ha ht

/-- Signal-plus-crosstalk decomposition for the zero-diagonal Hebbian local field. -/
theorem signVal_mul_localField_hebbianZeroDiag_insertNth {m N : ℕ} (μ : Fin (m + 1))
    (x τ : Fin N → Bool) (η : Fin m → Fin N → Bool) (i : Fin N) :
    signVal (x i) * localField (hebbianZeroDiag (μ.insertNth x η)) τ i =
      ((∑ j : Fin N, signVal (x j) * signVal (τ j)) - signVal (x i) * signVal (τ i)) -
        crosstalk (x i) τ i η := by
  rw [localField_def, crosstalk_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hebbianZeroDiag_diag, zero_mul, zero_add]
  let ξ : Fin (m + 1) → Fin N → Bool := μ.insertNth x η
  have h1 : (∑ j ∈ Finset.univ.erase i, hebbianZeroDiag ξ i j * signVal (τ j)) =
      ∑ ν : Fin (m + 1), signVal (ξ ν i) *
        ∑ j ∈ Finset.univ.erase i, signVal (ξ ν j) * signVal (τ j) := by
    calc _ = ∑ j ∈ Finset.univ.erase i, ∑ ν : Fin (m + 1),
              signVal (ξ ν i) * (signVal (ξ ν j) * signVal (τ j)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp only [hebbianZeroDiag_apply, hij, ↓reduceIte, Finset.sum_mul]
            exact Finset.sum_congr rfl fun ν _ => by ring
      _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ => (Finset.mul_sum _ _ _).symm
  dsimp only [ξ] at h1
  rw [h1, Fin.sum_univ_succAbove _ μ, Fin.insertNth_apply_same]
  simp_rw [Fin.insertNth_apply_succAbove]
  rw [mul_add, ← mul_assoc, ← sq, signVal_sq, one_mul, Finset.mul_sum]
  have hov : (∑ j : Fin N, signVal (x j) * signVal (τ j)) - signVal (x i) * signVal (τ i) =
      ∑ j ∈ Finset.univ.erase i, signVal (x j) * signVal (τ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hov, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- Signal-plus-crosstalk decomposition for the with-diagonal Hebbian local field. -/
theorem signVal_mul_localField_hebbianCoupling_insertNth {m N : ℕ} (μ : Fin (m + 1))
    (x τ : Fin N → Bool) (η : Fin m → Fin N → Bool) (i : Fin N) :
    signVal (x i) * localField (hebbianCoupling (μ.insertNth x η)) τ i =
      ((∑ j : Fin N, signVal (x j) * signVal (τ j)) +
          (m : ℝ) * (signVal (x i) * signVal (τ i))) -
        crosstalk (x i) τ i η := by
  have hrel : localField (hebbianCoupling (μ.insertNth x η)) τ i =
      localField (hebbianZeroDiag (μ.insertNth x η)) τ i +
        ((m + 1 : ℕ) : ℝ) * signVal (τ i) := by
    rw [localField_def, localField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      hebbianCoupling_diag, hebbianZeroDiag_diag, zero_mul, zero_add, Fintype.card_fin]
    have hrest :
        (∑ j ∈ Finset.univ.erase i, hebbianCoupling (μ.insertNth x η) i j * signVal (τ j)) =
        ∑ j ∈ Finset.univ.erase i, hebbianZeroDiag (μ.insertNth x η) i j * signVal (τ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [hebbianZeroDiag_apply, hebbianCoupling_apply, (Finset.ne_of_mem_erase hj).symm]
    rw [hrest, add_comm]
  rw [hrel, mul_add, signVal_mul_localField_hebbianZeroDiag_insertNth]
  push_cast
  ring

/-! ### Finite-`N` MPRV stability and one-step recovery bounds -/

/-- Finite-`N` single-neuron one-step recovery error bound under zero-diagonal (`withDiag = false`)
or with-diagonal (`withDiag = true`) Hebbian couplings, for any probe map `g` depending only on
`ξ μ` with deterministic signal lower bound `t ≥ 0`. -/
theorem mprv_neuron_error_prob_le {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (withDiag : Bool) (μ : Fin M) (i : Fin N)
    (g : (Fin N → Bool) → (Fin N → Bool)) {t : ℝ} (ht : 0 ≤ t)
    (hsig : ∀ x : Fin N → Bool,
      t ≤ if withDiag then
            (∑ j : Fin N, signVal (x j) * signVal (g x j)) +
              ((M - 1 : ℕ) : ℝ) * (signVal (x i) * signVal (g x i))
          else
            (∑ j : Fin N, signVal (x j) * signVal (g x j)) -
              signVal (x i) * signVal (g x i)) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
          (g (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      Real.exp (-(t ^ 2) / (2 * (((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hm : 0 < m := by omega
  refine expect_insertNth_le μ _ fun x => ?_
  refine (expect_indicator_mono ?_).trans (expect_crosstalk_ge_le hm hN (x i) (g x) i ht)
  intro η hη
  simp only [Fin.insertNth_apply_same] at hη
  have hle : signVal (x i) *
      localField (if withDiag then hebbianCoupling (μ.insertNth x η)
        else hebbianZeroDiag (μ.insertNth x η)) (g x) i ≤ 0 := by
    by_contra hpos
    push Not at hpos
    rw [syncStep_apply, updateAt_def] at hη
    exact hη (signRound_eq_of_mul_pos (by simpa [Pi.zero_apply] using hpos))
  have hs := hsig x
  cases withDiag
  · simp only [Bool.false_eq_true, ↓reduceIte] at hle hs
    rw [signVal_mul_localField_hebbianZeroDiag_insertNth] at hle
    linarith
  · simp only [↓reduceIte, Nat.add_sub_cancel] at hle hs
    rw [signVal_mul_localField_hebbianCoupling_insertNth] at hle
    linarith

/-- **Finite-`N` single-pattern exact stability bound ([McEliece1987]):** for `M ≥ 2`,
any pattern index `μ : Fin M`, and both zero-diagonal and with-diagonal Hebbian couplings,
`ℙ(∃ i, T_i(ξ^μ) ≠ ξ^μ_i) ≤ N * exp (-(N - 1) / (2 (M - 1)))`. -/
theorem mprv_single_stability_prob_le {M N : ℕ} (hM : 2 ≤ M)
    (withDiag : Bool) (μ : Fin M) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
          (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      (N : ℝ) * Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) := by
  by_cases hN : 2 ≤ N
  · refine (expect_indicator_exists_le _).trans ?_
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm (i : Fin N) :
        (𝔼 ξ : Fin M → Fin N → Bool,
          if syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
              (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
          Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) := by
      refine (mprv_neuron_error_prob_le hM hN withDiag μ i id hN1.le fun x => ?_).trans_eq ?_
      · simp only [id_eq, signVal_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        cases withDiag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      · congr 1
        field_simp [hN1.ne', hM1.ne']
    calc ∑ i : Fin N, _ ≤ ∑ _i : Fin N,
            Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) := by simp
  · rcases N with _ | _ | N
    · simp
    · simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact (Finset.expect_le_expect (f := fun ξ : Fin M → Fin 1 → Bool =>
        if ∃ i : Fin 1, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) (g := fun _ => (1 : ℝ)) fun _ _ => by
        split_ifs <;> norm_num).trans_eq (by simp [Finset.expect_const])
    · omega

/-- **Finite-`N` all-pattern simultaneous stability bound ([McEliece1987]):** for `M ≥ 2`,
`ℙ(∃ μ i, T_i(ξ^μ) ≠ ξ^μ_i) ≤ M * N * exp (-(N - 1) / (2 (M - 1)))`. -/
theorem mprv_all_stability_prob_le {M N : ℕ} (hM : 2 ≤ M) (withDiag : Bool) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if ∃ (μ : Fin M) (i : Fin N),
          syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      (M : ℝ) * (N : ℝ) * Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) := by
  refine (expect_indicator_exists_le _).trans ?_
  calc ∑ μ : Fin M, _ ≤ ∑ _μ : Fin M,
          (N : ℝ) * Real.exp (-((N - 1 : ℕ) : ℝ) / (2 * ((M - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun μ _ => mprv_single_stability_prob_le hM withDiag μ
    _ = _ := by simp [mul_assoc]

private theorem single_pattern_syncStep_eq {N : ℕ} (withDiag : Bool)
    (ξ : Fin 1 → Fin N → Bool) (τ : Fin N → Bool) (i : Fin N)
    (hpos : 0 < if withDiag then
        ∑ j : Fin N, signVal (ξ 0 j) * signVal (τ j)
      else
        (∑ j : Fin N, signVal (ξ 0 j) * signVal (τ j)) - signVal (ξ 0 i) * signVal (τ i)) :
    syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0 τ i = ξ 0 i := by
  have hξeq : ξ = (0 : Fin 1).insertNth (ξ 0) Fin.elim0 := by
    funext ν j
    fin_cases ν
    simp
  rw [syncStep_apply, updateAt_def]
  refine signRound_eq_of_mul_pos ?_
  simp only [Pi.zero_apply, sub_zero]
  cases withDiag
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    have hloc := signVal_mul_localField_hebbianZeroDiag_insertNth (0 : Fin 1) (ξ 0) τ Fin.elim0 i
    rw [← hξeq] at hloc
    rw [hloc, crosstalk_def, Fin.sum_univ_zero, sub_zero]
    exact hpos
  · simp only [↓reduceIte] at hpos ⊢
    have hloc := signVal_mul_localField_hebbianCoupling_insertNth (0 : Fin 1) (ξ 0) τ Fin.elim0 i
    rw [← hξeq] at hloc
    rw [hloc, crosstalk_def, Fin.sum_univ_zero, sub_zero]
    simpa using hpos

/-- Finite-`N` single-pattern one-step synchronous recovery bound from Hamming radius `ρ * N`, for
any fixed corruption map `g` depending only on `ξ μ`. Also holds for `M = 1` (probability `0`
once `(1 - 2 ρ) * N > 1`). -/
theorem mprv_single_recovery_prob_le {M N : ℕ} (withDiag : Bool)
    (μ : Fin M) {ρ : ℝ} (g : (Fin N → Bool) → (Fin N → Bool))
    (hg : ∀ x, (hammingDist x (g x) : ℝ) ≤ ρ * (N : ℝ))
    (hpos : 0 < (1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
          (g (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      if M ≤ 1 then 0
      else (N : ℝ) * Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) ^ 2) /
        (2 * (((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))) := by
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt μ.pos
  have hsig (i : Fin N) (x : Fin N → Bool) :
      (1 - 2 * ρ) * (N : ℝ) - (M : ℝ) ≤
        if withDiag then
          (∑ j : Fin N, signVal (x j) * signVal (g x j)) +
            ((M - 1 : ℕ) : ℝ) * (signVal (x i) * signVal (g x i))
        else
          (∑ j : Fin N, signVal (x j) * signVal (g x j)) - signVal (x i) * signVal (g x i) := by
    have hov : (1 - 2 * ρ) * (N : ℝ) ≤ ∑ j : Fin N, signVal (x j) * signVal (g x j) := by
      rw [sum_signVal_mul_signVal_eq_card_sub, Fintype.card_fin]
      linarith [hg x]
    have hprod : |signVal (x i) * signVal (g x i)| = 1 := by
      rw [abs_mul, abs_signVal, abs_signVal, mul_one]
    have hlo : -1 ≤ signVal (x i) * signVal (g x i) := (abs_le.mp hprod.le).1
    have hhi : signVal (x i) * signVal (g x i) ≤ 1 := (abs_le.mp hprod.le).2
    have hMc : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
    have hMge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    cases withDiag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte, hMc]
      nlinarith
  by_cases hMle : M ≤ 1
  · simp only [hMle, ↓reduceIte]
    have hMeq : M = 1 := by omega
    subst hMeq
    have hμ0 : μ = 0 := Subsingleton.elim μ 0
    subst hμ0
    have hzero (ξ : Fin 1 → Fin N → Bool) :
        (if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (g (ξ 0)) i ≠ ξ 0 i then (1 : ℝ) else 0) = 0 := by
      rw [ite_eq_right]
      push Not
      intro i
      refine single_pattern_syncStep_eq withDiag ξ (g (ξ 0)) i ?_
      have hs := hsig i (ξ 0)
      cases withDiag <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
        zero_mul, add_zero] at hs ⊢ <;> linarith
    simp [hzero]
  · simp only [hMle, ↓reduceIte]
    have hM2 : 2 ≤ M := by omega
    have hρN : 0 ≤ ρ * (N : ℝ) := (Nat.cast_nonneg _).trans (hg (fun _ => false))
    have hMN : M < N := Nat.cast_lt.mp (by linarith : (M : ℝ) < (N : ℝ))
    have hN : 2 ≤ N := by omega
    refine (expect_indicator_exists_le _).trans ?_
    calc ∑ i : Fin N, _ ≤ ∑ _i : Fin N,
            Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) ^ 2) /
              (2 * (((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun i _ =>
            mprv_neuron_error_prob_le hM2 hN withDiag μ i g hpos.le (hsig i)
      _ = _ := by simp

/-- Finite-`N` all-pattern one-step synchronous recovery bound from Hamming radius `ρ * N`, for
any fixed family of corruption maps `g μ` depending only on `ξ μ`. -/
theorem mprv_all_recovery_prob_le {M N : ℕ} (withDiag : Bool)
    {ρ : ℝ} (g : Fin M → (Fin N → Bool) → (Fin N → Bool))
    (hg : ∀ μ x, (hammingDist x (g μ x) : ℝ) ≤ ρ * (N : ℝ))
    (hpos : 0 < (1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if ∃ (μ : Fin M) (i : Fin N),
          syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (g μ (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      if M ≤ 1 then 0
      else (M : ℝ) * (N : ℝ) * Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) ^ 2) /
        (2 * (((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))) := by
  refine (expect_indicator_exists_le _).trans ?_
  calc ∑ μ : Fin M, _ ≤ ∑ _μ : Fin M,
          (if M ≤ 1 then (0 : ℝ)
           else (N : ℝ) * Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M : ℝ)) ^ 2) /
             (2 * (((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ))))) :=
        Finset.sum_le_sum fun μ _ =>
          mprv_single_recovery_prob_le withDiag μ (g μ) (hg μ) hpos
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases hMle : M ≤ 1 <;> simp [hMle, mul_assoc]

/-! ### Asymptotic MPRV capacity thresholds (`C < 1/2` and `C < 1/4`) -/

private theorem tendsto_log_natCast_atTop :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_exp_neg_mul_log_natCast {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun N : ℕ => Real.exp (-γ * Real.log (N : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_log_natCast_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))

private theorem mprv_exponent_eventually_ge {C ρ κ : ℝ} (hC : 0 < C) (hρ1 : ρ < 1 / 2)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1 / (2 * C)) {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, (M N : ℝ) ≤ C * (1 - 2 * ρ) ^ 2 * (N : ℝ) / Real.log (N : ℝ)) :
    ∀ᶠ N in atTop, 2 ≤ N ∧ (M N : ℝ) ≤ (N : ℝ) ∧
      0 < (1 - 2 * ρ) * (N : ℝ) - (M N : ℝ) ∧
      (2 ≤ M N →
        κ * Real.log (N : ℝ) ≤
          ((1 - 2 * ρ) * (N : ℝ) - (M N : ℝ)) ^ 2 /
            (2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))) := by
  set s : ℝ := 1 - 2 * ρ
  have hs : 0 < s := by
    dsimp only [s]
    linarith
  have h2Cκ_nn : 0 ≤ 2 * C * κ := by positivity
  have h2Cκ : 2 * C * κ < 1 := by
    rwa [lt_div_iff₀ (by positivity : 0 < 2 * C), mul_comm] at hκ
  set δ : ℝ := (1 - Real.sqrt (2 * C * κ)) / 2
  have hsr_lt : Real.sqrt (2 * C * κ) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h2Cκ_nn h2Cκ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith
  have h1δ_pos : 0 < 1 - δ := by
    dsimp only [δ]
    linarith [Real.sqrt_nonneg (2 * C * κ)]
  have h1δ_sq : 2 * C * κ ≤ (1 - δ) ^ 2 := by
    have hge : Real.sqrt (2 * C * κ) ≤ 1 - δ := by
      dsimp only [δ]
      linarith
    calc 2 * C * κ = (Real.sqrt (2 * C * κ)) ^ 2 := (Real.sq_sqrt h2Cκ_nn).symm
      _ ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      max 1 (max (C * s ^ 2) (C * s / δ)) ≤ Real.log (N : ℝ) :=
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 2, hM, hlog_big] with N hN2 hMN hlog
  have hlog1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_cs2 : C * s ^ 2 ≤ Real.log (N : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have hlog_csd : C * s / δ ≤ Real.log (N : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_le_N : (M N : ℝ) ≤ (N : ℝ) := by
    refine hMN.trans ?_
    rw [div_le_iff₀ hlog_pos]
    nlinarith
  have hM_le_δsN : (M N : ℝ) ≤ δ * s * (N : ℝ) := by
    refine hMN.trans ?_
    rw [div_le_iff₀ hlog_pos]
    have hcs : C * s ≤ δ * Real.log (N : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hlog_csd
      linarith
    calc C * s ^ 2 * (N : ℝ) = (C * s) * (s * (N : ℝ)) := by ring
      _ ≤ (δ * Real.log (N : ℝ)) * (s * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcs (mul_nonneg hs.le hNpos.le)
      _ = δ * s * (N : ℝ) * Real.log (N : ℝ) := by ring
  have hsig_ge : (1 - δ) * s * (N : ℝ) ≤ s * (N : ℝ) - (M N : ℝ) := by linarith
  have hsig_pos : 0 < s * (N : ℝ) - (M N : ℝ) := by
    have : 0 < (1 - δ) * s * (N : ℝ) := by positivity
    linarith
  refine ⟨hN2, hM_le_N, hsig_pos, fun hM2 => ?_⟩
  have hM1_pos : (0 : ℝ) < ((M N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_le : ((M N - 1 : ℕ) : ℝ) ≤ (M N : ℝ) := by exact_mod_cast Nat.sub_le (M N) 1
  have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hden_pos : 0 < 2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)) := by positivity
  have hden_le : 2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤
      2 * (C * s ^ 2 * (N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) := by
    have h1 := hM1_le.trans hMN
    nlinarith
  rw [le_div_iff₀ hden_pos]
  have hnum_ge : (1 - δ) ^ 2 * s ^ 2 * (N : ℝ) ^ 2 ≤ (s * (N : ℝ) - (M N : ℝ)) ^ 2 := by
    calc (1 - δ) ^ 2 * s ^ 2 * (N : ℝ) ^ 2
        = ((1 - δ) * s * (N : ℝ)) ^ 2 := by ring
      _ ≤ (s * (N : ℝ) - (M N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hsig_ge 2
  calc κ * Real.log (N : ℝ) * (2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)))
      ≤ κ * Real.log (N : ℝ) * (2 * (C * s ^ 2 * (N : ℝ) / Real.log (N : ℝ)) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg hκ0 hlog_pos.le)
    _ = (2 * C * κ) * s ^ 2 * (N : ℝ) ^ 2 := by field_simp [hlog_pos.ne']
    _ ≤ (1 - δ) ^ 2 * s ^ 2 * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1δ_sq (sq_nonneg s)) (sq_nonneg (N : ℝ))
    _ ≤ (s * (N : ℝ) - (M N : ℝ)) ^ 2 := hnum_ge

/-- **MPRV (1987) single-pattern one-step error correction (`C < 1/2`, [McEliece1987]):** for
`ρ < 1/2`, `C < 1/2`, `M(N) ≤ C (1 - 2ρ)² N / log N` eventually, any pattern index
`μ : ∀ N, Fin (M N)`, and any corruption map `g N` depending only on `ξ (μ N)` within Hamming
radius `ρ N`, the probability that one synchronous step fails to recover `ξ (μ N)` vanishes as
`N → ∞` (for both zero-diagonal and with-diagonal Hebbian rules). -/
theorem mprv_single_recovery_tendsto_zero {C ρ : ℝ} (hC : C < 1 / 2)
    (hρ1 : ρ < 1 / 2) (withDiag : Bool) {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, (M N : ℝ) ≤ C * (1 - 2 * ρ) ^ 2 * (N : ℝ) / Real.log (N : ℝ))
    (μ : ∀ N, Fin (M N))
    (g : ∀ N, (Fin N → Bool) → (Fin N → Bool))
    (hg : ∀ N x, (hammingDist x (g N x) : ℝ) ≤ ρ * (N : ℝ)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (g N (ξ (μ N))) i ≠ ξ (μ N) i then (1 : ℝ) else 0) atTop (𝓝 0) := by
  set C' : ℝ := max C (1 / 4)
  have hC'0 : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC'lt : C' < 1 / 2 := max_lt hC (by norm_num)
  have hM' : ∀ᶠ N in atTop, (M N : ℝ) ≤ C' * (1 - 2 * ρ) ^ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hM] with N hN2 hMN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    refine hMN.trans (div_le_div_of_nonneg_right ?_ hlog.le)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Nat.cast_nonneg N)
  have h1 : 1 < 1 / (2 * C') := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set κ : ℝ := (1 + 1 / (2 * C')) / 2
  have hκ1 : 1 < κ := by
    dsimp only [κ]
    linarith
  have hκlt : κ < 1 / (2 * C') := by
    dsimp only [κ]
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => expect_indicator_nonneg _) ?_
    (tendsto_exp_neg_mul_log_natCast (sub_pos.mpr hκ1))
  filter_upwards [mprv_exponent_eventually_ge hC'0 hρ1 (by linarith) hκlt hM'] with
    N ⟨hN2, _, hsig, hexp⟩
  refine (mprv_single_recovery_prob_le withDiag (μ N) (g N) (hg N) hsig).trans ?_
  by_cases hMle : M N ≤ 1
  · simp only [hMle, ↓reduceIte]
    exact (Real.exp_pos _).le
  · simp only [hMle, ↓reduceIte]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hle := hexp (by omega)
    calc (N : ℝ) * Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M N : ℝ)) ^ 2) /
            (2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ))))
        ≤ (N : ℝ) * Real.exp (-(κ * Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNpos.le
          rw [neg_div]
          linarith
      _ = Real.exp (-(κ - 1) * Real.log (N : ℝ)) := by
          conv_lhs => lhs; rw [← Real.exp_log hNpos]
          rw [← Real.exp_add]
          congr 1
          ring

/-- **MPRV (1987) single-pattern exact stability (`C < 1/2`, [McEliece1987]):** for `C < 1/2`,
`M(N) ≤ C N / log N` eventually, and any `μ : ∀ N, Fin (M N)`,
`ℙ(∃ i, T_i(ξ^{μ_N}) ≠ ξ^{μ_N}_i) → 0`. -/
theorem mprv_single_stability_tendsto_zero {C : ℝ} (hC : C < 1 / 2)
    (withDiag : Bool) {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, (M N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ))
    (μ : ∀ N, Fin (M N)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ (μ N)) i ≠ ξ (μ N) i then (1 : ℝ) else 0) atTop (𝓝 0) :=
  mprv_single_recovery_tendsto_zero (ρ := 0) hC (by norm_num) withDiag
    (by simpa using hM) μ (fun _ => id) (fun _ x => by simp)

/-- **MPRV (1987) all-pattern one-step error correction (`C < 1/4`, [McEliece1987]):** for
`ρ < 1/2`, `C < 1/4`, `M(N) ≤ C (1 - 2ρ)² N / log N` eventually, and any corruption maps
`g N μ` depending only on `ξ μ` within Hamming radius `ρ N`, the probability that *any* pattern
fails exact recovery in one synchronous step vanishes as `N → ∞`. -/
theorem mprv_all_recovery_tendsto_zero {C ρ : ℝ} (hC : C < 1 / 4)
    (hρ1 : ρ < 1 / 2) (withDiag : Bool) {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, (M N : ℝ) ≤ C * (1 - 2 * ρ) ^ 2 * (N : ℝ) / Real.log (N : ℝ))
    (g : ∀ N, Fin (M N) → (Fin N → Bool) → (Fin N → Bool))
    (hg : ∀ N μ x, (hammingDist x (g N μ x) : ℝ) ≤ ρ * (N : ℝ)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ (μ : Fin (M N)) (i : Fin N),
            syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
              (g N μ (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) atTop (𝓝 0) := by
  set C' : ℝ := max C (1 / 8)
  have hC'0 : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC'lt : C' < 1 / 4 := max_lt hC (by norm_num)
  have hM' : ∀ᶠ N in atTop, (M N : ℝ) ≤ C' * (1 - 2 * ρ) ^ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hM] with N hN2 hMN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    refine hMN.trans (div_le_div_of_nonneg_right ?_ hlog.le)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Nat.cast_nonneg N)
  have h2 : 2 < 1 / (2 * C') := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set κ : ℝ := (2 + 1 / (2 * C')) / 2
  have hκ2 : 2 < κ := by
    dsimp only [κ]
    linarith
  have hκlt : κ < 1 / (2 * C') := by
    dsimp only [κ]
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => expect_indicator_nonneg _) ?_
    (tendsto_exp_neg_mul_log_natCast (sub_pos.mpr hκ2))
  filter_upwards [mprv_exponent_eventually_ge hC'0 hρ1 (by linarith) hκlt hM'] with
    N ⟨hN2, hMN, hsig, hexp⟩
  refine (mprv_all_recovery_prob_le withDiag (g N) (hg N) hsig).trans ?_
  by_cases hMle : M N ≤ 1
  · simp only [hMle, ↓reduceIte]
    exact (Real.exp_pos _).le
  · simp only [hMle, ↓reduceIte]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hle := hexp (by omega)
    calc (M N : ℝ) * (N : ℝ) * Real.exp (-(((1 - 2 * ρ) * (N : ℝ) - (M N : ℝ)) ^ 2) /
            (2 * (((M N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ))))
        ≤ (N : ℝ) * (N : ℝ) * Real.exp (-(κ * Real.log (N : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hMN hNpos.le)
            (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          rw [neg_div]
          linarith
      _ = Real.exp (-(κ - 2) * Real.log (N : ℝ)) := by
          conv_lhs => lhs; rw [← Real.exp_log hNpos, ← Real.exp_add]
          rw [← Real.exp_add]
          congr 1
          ring

/-- **MPRV (1987) all-pattern simultaneous exact stability (`C < 1/4`, [McEliece1987]):** for
`C < 1/4` and `M(N) ≤ C N / log N` eventually, `ℙ(∃ μ i, T_i(ξ^μ) ≠ ξ^μ_i) → 0`. -/
theorem mprv_all_stability_tendsto_zero {C : ℝ} (hC : C < 1 / 4)
    (withDiag : Bool) {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, (M N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ (μ : Fin (M N)) (i : Fin N),
            syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
              (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) atTop (𝓝 0) :=
  mprv_all_recovery_tendsto_zero (ρ := 0) hC (by norm_num) withDiag
    (by simpa using hM) (fun _ _ => id) (fun _ _ x => by simp)

/-! ### Non-vacuity witness -/

/-- Witness: for `M = 2`, `N = 4`, the finite-`N` single-pattern stability error probability is
strictly less than `1` (bounded above by `4 * exp (-3 / 2) < 1`). -/
private example :
    (𝔼 ξ : Fin 2 → Fin 4 → Bool,
      if ∃ i : Fin 4, syncStep (hebbianZeroDiag ξ) 0 (ξ 0) i ≠ ξ 0 i
        then (1 : ℝ) else 0) < 1 := by
  have h1 : (𝔼 ξ : Fin 2 → Fin 4 → Bool,
      if ∃ i : Fin 4, syncStep (hebbianZeroDiag ξ) 0 (ξ 0) i ≠ ξ 0 i
        then (1 : ℝ) else 0) ≤ (4 : ℝ) * Real.exp (-(3 : ℝ) / 2) := by
    simpa using mprv_single_stability_prob_le (M := 2) (N := 4) (by norm_num) false 0
  have h2 : (4 : ℝ) * Real.exp (-(3 : ℝ) / 2) < 1 := by
    have hgt : (4 : ℝ) < Real.exp ((3 : ℝ) / 2) := by
      have h3 : (2 : ℝ) < Real.exp ((3 : ℝ) / 4) := by
        have := Real.sum_le_exp_of_nonneg (x := (3 : ℝ) / 4) (by norm_num) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have hsq : (2 : ℝ) ^ 2 < Real.exp ((3 : ℝ) / 4) ^ 2 := by nlinarith
      rw [← Real.exp_natCast_mul] at hsq
      norm_num at hsq
      linarith
    rw [neg_div, Real.exp_neg]
    have hexp_pos : 0 < Real.exp ((3 : ℝ) / 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_one hexp_pos]
    exact hgt
  exact lt_of_le_of_lt h1 h2

end Cslib.MachineLearning.Hopfield.Classical
