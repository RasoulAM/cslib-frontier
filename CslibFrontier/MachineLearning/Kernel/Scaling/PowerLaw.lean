/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Kernel.Scaling.ErrorAndBias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.PowerSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-law spectral scaling laws and saturation for kernel ridge regression

Formalizes explicit, non-asymptotic two-sided power-law scaling laws for the finite-mode
eigenlearning and spectral-bias deterministic-equivalent equations from
`CslibFrontier.MachineLearning.Kernel.Scaling.Basic` and
`CslibFrontier.MachineLearning.Kernel.Scaling.ErrorAndBias`, following
[CanatarBordelonPehlevan2021], [SimonDickensKarkadaDeWeese2023], and
[BahriDyerKaplanLeeSharma2024] (background references only; no specific theorem number or locator
is claimed).

For the power-law spectrum `λ_i = (i + 1)^{-(1 + α)}` (`α > 0`, 0-indexed) truncated to `M ≥ 2 n`
modes and ridge `δ ≥ 0`:

* **Effective regularization `κ`** (`powerLaw_kappa_general_ridge`, `powerLaw_kappa_bounds`):
  `κ = Θ(δ / n + n^{-(1 + α)})` for all `δ ≥ 0`, and `κ ≍ n^{-(1 + α)}`, `κ_CBP ≍ n^{-α}` for
  `0 ≤ δ ≤ c₀ n^{-α}`.
* **Variance-inflation factor `γ`** (`powerLaw_gamma_bounds`): uniform spectral gap
  `c_γ ≤ γ(n) ≤ 1 - c_γ < 1` independent of `n ≥ 1`, `M ≥ 2 n`, and `δ ∈ [0, c₀ n^{-α}]`.
* **Excess generalization error & saturation** (`powerLaw_iso_detEq_genErr_bounds`,
  `powerLaw_source_unsaturated_genErr_bounds`, `powerLaw_source_saturated_genErr_bounds`,
  `powerLaw_source_detEq_genErr_bounds`, `powerLaw_source_r_bounds`): for `σ = 0` and
  `0 ≤ δ ≤ c₀ n^{-α}`, `E_g(n) ≍ n^{-α}` for the isotropic teacher (`w̄_i = 1`),
  `E_g(n) ≍ n^{-min(β - 1, 2(1 + α))}` for `b_i² = (i + 1)^{-β}` (`β > 1`, `β ≠ 2(1 + α) + 1`),
  and `E_g(n) ≍ n^{-min(r, 2) * (1 + α)}` for `b_i² = (i + 1)^{-(1 + r(1 + α))}` (`r > 0`,
  `r ≠ 2`), exhibiting classical KRR saturation at `r = 2`.

All results are unconditional finite-mode analytical theorems about the deterministic-equivalent
equations; no replica trick or Gaussian-universality hypothesis is assumed.
-/

namespace Cslib.MachineLearning.Kernel.Scaling

public noncomputable section

/-! ### Power-law spectrum and scaling constants -/

/-- Power-law kernel eigenvalue `λ_i = (i + 1)^{-(1 + α)}` (`i : ℕ`, 0-indexed).
Total and strictly positive for all `α : ℝ`; strictly decreasing for `α > -1`. -/
def powerLawEig (α : ℝ) (i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))

/-- Defining equation of `powerLawEig`. -/
theorem powerLawEig_def (α : ℝ) (i : ℕ) :
    powerLawEig α i = ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
  rw [powerLawEig]

/-- Every power-law eigenvalue is strictly positive for all `α : ℝ`. -/
theorem powerLawEig_pos (α : ℝ) (i : ℕ) : 0 < powerLawEig α i := by
  rw [powerLawEig_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `powerLawEig α` is antitone whenever `-1 ≤ α`. -/
theorem powerLawEig_antitone {α : ℝ} (hα : -1 ≤ α) : Antitone (powerLawEig α) := by
  intro i j hij
  rw [powerLawEig_def, powerLawEig_def]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)

/-- Lower constant `2^{-(1 + α)}` in `κ(n) ≍ n^{-(1 + α)}`. -/
def plKappaLo (α : ℝ) : ℝ := (2 : ℝ) ^ (-(1 + α))

/-- Defining equation of `plKappaLo`. -/
theorem plKappaLo_def (α : ℝ) : plKappaLo α = (2 : ℝ) ^ (-(1 + α)) := by
  rw [plKappaLo]

/-- Upper constant `2 * (c₀ + 1 + 3^α / α)` in `κ(n) ≍ n^{-(1 + α)}` for `0 ≤ δ ≤ c₀ n^{-α}`. -/
def plKappaHi (α c₀ : ℝ) : ℝ := 2 * (c₀ + 1 + (3 : ℝ) ^ α / α)

/-- Defining equation of `plKappaHi`. -/
theorem plKappaHi_def (α c₀ : ℝ) : plKappaHi α c₀ = 2 * (c₀ + 1 + (3 : ℝ) ^ α / α) := by
  rw [plKappaHi]

/-- Uniform spectral gap `c_γ = plKappaLo(α)² / (1 + plKappaHi(α, c₀))²` for `γ(n)`. -/
def plGammaGap (α c₀ : ℝ) : ℝ := plKappaLo α ^ 2 / (1 + plKappaHi α c₀) ^ 2

/-- Defining equation of `plGammaGap`. -/
theorem plGammaGap_def (α c₀ : ℝ) :
    plGammaGap α c₀ = plKappaLo α ^ 2 / (1 + plKappaHi α c₀) ^ 2 := by
  rw [plGammaGap]

/-- Lower constant for isotropic-teacher (`w̄_i = 1`) power-law `E_g(n) ≍ n^{-α}`. -/
def plIsoLo (α c₀ : ℝ) : ℝ := plGammaGap α c₀ * plKappaLo α

/-- Defining equation of `plIsoLo`. -/
theorem plIsoLo_def (α c₀ : ℝ) : plIsoLo α c₀ = plGammaGap α c₀ * plKappaLo α := by
  rw [plIsoLo]

/-- Upper constant for isotropic-teacher (`w̄_i = 1`) power-law `E_g(n) ≍ n^{-α}`. -/
def plIsoHi (α c₀ : ℝ) : ℝ := (plGammaGap α c₀)⁻¹ * (plKappaHi α c₀ + α⁻¹)

/-- Defining equation of `plIsoHi`. -/
theorem plIsoHi_def (α c₀ : ℝ) :
    plIsoHi α c₀ = (plGammaGap α c₀)⁻¹ * (plKappaHi α c₀ + α⁻¹) := by
  rw [plIsoHi]

/-- Lower constant for general source-condition `b_i² = (i + 1)^{-β}` scaling. -/
def plSourceLo (α β c₀ : ℝ) : ℝ :=
  if β < 2 * (1 + α) + 1 then plGammaGap α c₀ * (2 : ℝ) ^ (-β) else plGammaGap α c₀

/-- Defining equation of `plSourceLo`. -/
theorem plSourceLo_def (α β c₀ : ℝ) :
    plSourceLo α β c₀ =
      if β < 2 * (1 + α) + 1 then plGammaGap α c₀ * (2 : ℝ) ^ (-β) else plGammaGap α c₀ := by
  rw [plSourceLo]

/-- Upper constant for general source-condition `b_i² = (i + 1)^{-β}` (`β ≠ 2(1 + α) + 1`). -/
def plSourceHi (α β c₀ : ℝ) : ℝ :=
  (plGammaGap α c₀)⁻¹ *
    (if β < 2 * (1 + α) + 1 then
      plKappaHi α c₀ ^ 2 * (1 + (2 * (1 + α) - β + 1)⁻¹) + (β - 1)⁻¹
    else
      plKappaHi α c₀ ^ 2 * (1 + (β - 2 * (1 + α) - 1)⁻¹) + (β - 1)⁻¹)

/-- Defining equation of `plSourceHi`. -/
theorem plSourceHi_def (α β c₀ : ℝ) :
    plSourceHi α β c₀ =
      (plGammaGap α c₀)⁻¹ *
        (if β < 2 * (1 + α) + 1 then
          plKappaHi α c₀ ^ 2 * (1 + (2 * (1 + α) - β + 1)⁻¹) + (β - 1)⁻¹
        else
          plKappaHi α c₀ ^ 2 * (1 + (β - 2 * (1 + α) - 1)⁻¹) + (β - 1)⁻¹) := by
  rw [plSourceHi]

/-- Positivity of `plKappaLo`, `plKappaHi`, `plGammaGap`, `plIsoLo`, and `plSourceLo` on
`α > 0, c₀ ≥ 0`. -/
theorem pl_consts_pos {α c₀ : ℝ} (hα : 0 < α) (hc₀ : 0 ≤ c₀) (β : ℝ) :
    0 < plKappaLo α ∧ 0 < plKappaHi α c₀ ∧ 0 < plGammaGap α c₀ ∧
      0 < plIsoLo α c₀ ∧ 0 < plSourceLo α β c₀ := by
  have hlo : 0 < plKappaLo α := by
    rw [plKappaLo_def]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hhi : 0 < plKappaHi α c₀ := by
    rw [plKappaHi_def]
    positivity
  have hgap : 0 < plGammaGap α c₀ := by
    rw [plGammaGap_def]
    positivity
  refine ⟨hlo, hhi, hgap, ?_, ?_⟩
  · rw [plIsoLo_def]
    exact mul_pos hgap hlo
  · rw [plSourceLo_def]
    split_ifs
    · exact mul_pos hgap (Real.rpow_pos_of_pos (by norm_num) _)
    · exact hgap

/-- `EigenValid` holds for the truncated power-law spectrum whenever `δ ≥ 0`, `n ≥ 1`, and
`n < M` (no condition on `α` is needed since `powerLawEig α i > 0` for all `α`). -/
theorem powerLaw_eigenValid {α δ : ℝ} (hδ : 0 ≤ δ) {M n : ℕ} (hn : 1 ≤ n) (hM : n < M) :
    EigenValid (fun i : Fin M => powerLawEig α i) δ (n : ℝ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδp
  · refine EigenValid.of_ridgeless (fun i => (powerLawEig_pos α i).le) (Nat.cast_pos.mpr hn) ?_
    have hcnt : eigenPosCount (fun i : Fin M => powerLawEig α i) = M := by
      rw [eigenPosCount_def,
        Finset.filter_true_of_mem (fun (i : Fin M) _ => powerLawEig_pos α i),
        Finset.card_univ, Fintype.card_fin]
    rw [hcnt]
    exact_mod_cast hM
  · exact EigenValid.of_ridge_pos (fun i => (powerLawEig_pos α i).le) hδp (Nat.cast_pos.mpr hn)

/-! ### Effective regularization `κ` and `κ_CBP` scaling -/

private theorem pl_n_mul_rpow_neg {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    (n : ℝ) * (n : ℝ) ^ (-b) = (n : ℝ) ^ (-(b - 1)) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (n : ℝ) * (n : ℝ) ^ (-b) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-b) by rw [Real.rpow_one],
    ← Real.rpow_add hn_r]
  congr 1
  ring

private theorem pl_sum_range_le_one_add_inv {q : ℝ} (hq : 0 < q) (M : ℕ) :
    ∑ i ∈ Finset.range M, powerLawEig q i ≤ 1 + q⁻¹ := by
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ K =>
    rw [Finset.sum_range_succ']
    have h0 : powerLawEig q 0 = 1 := by simp [powerLawEig_def]
    have ht : ∑ k ∈ Finset.range K, powerLawEig q (k + 1) ≤ q⁻¹ := by
      have h := Cslib.ForMathlib.Real.sum_range_rpow_neg_one_add_le hq (D := 1) le_rfl K
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
      refine (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)).trans h
      rw [powerLawEig_def]
      congr 2
      omega
    linarith

private theorem pl_filter_tail_le {γ : ℝ} (hγ : 0 < γ) {M ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ i ∈ (Finset.range M).filter (fun i => ℓ ≤ i), ((i + 1 : ℕ) : ℝ) ^ (-(1 + γ)) ≤
      γ⁻¹ * (ℓ : ℝ) ^ (-γ) := by
  let T := (Finset.range M).filter (fun i => ℓ ≤ i)
  calc ∑ i ∈ T, ((i + 1 : ℕ) : ℝ) ^ (-(1 + γ))
      = ∑ k ∈ T.image (fun i => i - ℓ), ((ℓ + 1 + k : ℕ) : ℝ) ^ (-(1 + γ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hli : ℓ ≤ i := (Finset.mem_filter.mp hi).2
          congr 2
          omega
        · intro i hi j hj hij
          have hli : ℓ ≤ i := (Finset.mem_filter.mp hi).2
          have hlj : ℓ ≤ j := (Finset.mem_filter.mp hj).2
          dsimp only at hij
          omega
    _ ≤ ∑ k ∈ Finset.range M, ((ℓ + 1 + k : ℕ) : ℝ) ^ (-(1 + γ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ γ⁻¹ * (ℓ : ℝ) ^ (-γ) := Cslib.ForMathlib.Real.sum_range_rpow_neg_one_add_le hγ hℓ M

private theorem pl_half_tail_le {α : ℝ} (hα : 0 < α) {M n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin M => n / 2 ≤ i.val), powerLawEig α i.val ≤
      (1 + (3 : ℝ) ^ α / α) * (n : ℝ) ^ (-α) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.reduceDiv, Nat.cast_one, Real.one_rpow, mul_one]
    have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => 0 ≤ i.val), powerLawEig α i.val ≤
        1 + α⁻¹ := by
      calc _ ≤ ∑ i : Fin M, powerLawEig α i.val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => (powerLawEig_pos α i).le)
        _ = ∑ i ∈ Finset.range M, powerLawEig α i := Fin.sum_univ_eq_sum_range _ M
        _ ≤ 1 + α⁻¹ := pl_sum_range_le_one_add_inv hα M
    have hinv : α⁻¹ ≤ (3 : ℝ) ^ α / α := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.one_le_rpow (by norm_num) hα.le) hα.le
    linarith
  · have h3ℓ : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : n ≤ n / 2 * 3)
    have hpow : ((n / 2 : ℕ) : ℝ) ^ (-α) ≤ (3 : ℝ) ^ α * (n : ℝ) ^ (-α) := by
      calc ((n / 2 : ℕ) : ℝ) ^ (-α)
          ≤ ((n : ℝ) / 3) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3ℓ (by linarith)
        _ = (n : ℝ) ^ (-α) / (3 : ℝ) ^ (-α) := Real.div_rpow hn_r.le (by norm_num) _
        _ = (3 : ℝ) ^ α * (n : ℝ) ^ (-α) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin M => n / 2 ≤ i.val), powerLawEig α i.val =
        ∑ k ∈ (Finset.range M).filter (fun k => n / 2 ≤ k), ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
      · intro k hk
        obtain ⟨hkM, hk2⟩ := Finset.mem_filter.mp hk
        exact ⟨⟨k, Finset.mem_range.mp hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩, rfl⟩
    calc _ ≤ α⁻¹ * ((n / 2 : ℕ) : ℝ) ^ (-α) := hsum_eq ▸ pl_filter_tail_le hα (by omega)
      _ ≤ α⁻¹ * ((3 : ℝ) ^ α * (n : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hα.le)
      _ = ((3 : ℝ) ^ α / α) * (n : ℝ) ^ (-α) := by ring
      _ ≤ (1 + (3 : ℝ) ^ α / α) * (n : ℝ) ^ (-α) := by linarith [Real.rpow_pos_of_pos hn_r (-α)]

/-- **General-ridge power-law `κ` scaling**: for `λ_i = (i + 1)^{-(1 + α)}` (`α > 0`), any
`δ ≥ 0`, `n ≥ 1`, and `M ≥ 2 n`, `κ = Θ(δ / n + n^{-(1 + α)})` with explicit constants
independent of `n`, `M`, and `δ`. -/
theorem powerLaw_kappa_general_ridge {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) :
    let κ := eigenKappa (fun i : Fin M => powerLawEig α i) δ (n : ℝ)
    max (δ / (n : ℝ)) (plKappaLo α * (n : ℝ) ^ (-(1 + α))) ≤ κ ∧
      κ ≤ 2 * (δ / (n : ℝ)) + plKappaHi α 0 * (n : ℝ) ^ (-(1 + α)) := by
  intro κ
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv := powerLaw_eigenValid (α := α) hδ hn (by omega : n < M)
  have hanti : Antitone (fun i : Fin M => powerLawEig α i) := fun _ _ h =>
    powerLawEig_antitone (by linarith) h
  have hlo2 : plKappaLo α * (n : ℝ) ^ (-(1 + α)) ≤ κ := by
    let ℓ : Fin M := ⟨2 * n - 1, by omega⟩
    have h := eigenKappa_ge_mode hv hanti ℓ
    have hℓ1 : ℓ.val + 1 = 2 * n := by
      dsimp only [ℓ]
      omega
    have hfac : ((ℓ.val + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 := by
      rw [hℓ1]
      push_cast
      field_simp [hn_r.ne']
      ring
    rw [hfac, mul_one] at h
    refine (le_of_eq ?_).trans h
    rw [plKappaLo_def, powerLawEig_def, hℓ1, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) hn_r.le]
  refine ⟨max_le (eigenKappa_ge_ridge_div hv) hlo2, ?_⟩
  have hℓ_lt : ((n / 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n / 2 < n)
  have hden_ge : (n : ℝ) / 2 ≤ (n : ℝ) - ((n / 2 : ℕ) : ℝ) := by
    have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    linarith
  have hrpow : (n : ℝ) ^ (-α) / (n : ℝ) = (n : ℝ) ^ (-(1 + α)) := by
    rw [div_eq_iff hn_r.ne', mul_comm, pl_n_mul_rpow_neg hn (1 + α)]
    congr 1
    ring
  calc κ ≤ (δ + (1 + (3 : ℝ) ^ α / α) * (n : ℝ) ^ (-α)) / ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) :=
        (eigenKappa_le_tail hv hℓ_lt).trans (div_le_div_of_nonneg_right
          (add_le_add le_rfl (pl_half_tail_le hα hn)) (sub_pos.mpr hℓ_lt).le)
    _ ≤ (δ + (1 + (3 : ℝ) ^ α / α) * (n : ℝ) ^ (-α)) / ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 * (δ / (n : ℝ)) + 2 * (1 + (3 : ℝ) ^ α / α) * ((n : ℝ) ^ (-α) / (n : ℝ)) := by ring
    _ = 2 * (δ / (n : ℝ)) + plKappaHi α 0 * (n : ℝ) ^ (-(1 + α)) := by
        rw [hrpow, plKappaHi_def]
        ring

/-- **Two-sided power-law scaling of `κ` and `κ_CBP`**: for `α > 0`, `0 ≤ δ ≤ c₀ n^{-α}`,
`n ≥ 1`, and `M ≥ 2 n`, `κ ≍ n^{-(1 + α)}` and `κ_CBP ≍ n^{-α}`. -/
theorem powerLaw_kappa_bounds {α c₀ δ : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    plKappaLo α * (n : ℝ) ^ (-(1 + α)) ≤ eigenKappa lam δ (n : ℝ) ∧
      eigenKappa lam δ (n : ℝ) ≤ plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α)) ∧
      plKappaLo α * (n : ℝ) ^ (-α) ≤ cbpKappa lam δ (n : ℝ) ∧
      cbpKappa lam δ (n : ℝ) ≤ plKappaHi α c₀ * (n : ℝ) ^ (-α) := by
  intro lam
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hlo, hhi⟩ := powerLaw_kappa_general_ridge hα hδ0 hn hM
  have h1 : plKappaLo α * (n : ℝ) ^ (-(1 + α)) ≤ eigenKappa lam δ (n : ℝ) :=
    (le_max_right _ _).trans hlo
  have hmul : (n : ℝ) * (n : ℝ) ^ (-(1 + α)) = (n : ℝ) ^ (-α) := by
    rw [pl_n_mul_rpow_neg hn (1 + α)]
    congr 1
    ring
  have hdiv : (n : ℝ) ^ (-α) / (n : ℝ) = (n : ℝ) ^ (-(1 + α)) :=
    (div_eq_iff hn_r.ne').mpr (by rw [mul_comm, hmul])
  have h2 : eigenKappa lam δ (n : ℝ) ≤ plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α)) := by
    have hδn : δ / (n : ℝ) ≤ c₀ * (n : ℝ) ^ (-(1 + α)) := by
      calc δ / (n : ℝ) ≤ c₀ * (n : ℝ) ^ (-α) / (n : ℝ) := div_le_div_of_nonneg_right hδ hn_r.le
        _ = c₀ * ((n : ℝ) ^ (-α) / (n : ℝ)) := by ring
        _ = c₀ * (n : ℝ) ^ (-(1 + α)) := by rw [hdiv]
    refine hhi.trans ?_
    calc 2 * (δ / (n : ℝ)) + plKappaHi α 0 * (n : ℝ) ^ (-(1 + α))
        ≤ 2 * (c₀ * (n : ℝ) ^ (-(1 + α))) + plKappaHi α 0 * (n : ℝ) ^ (-(1 + α)) := by linarith
      _ = plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α)) := by
          rw [plKappaHi_def, plKappaHi_def]
          ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [cbpKappa_def]
    calc plKappaLo α * (n : ℝ) ^ (-α) = (n : ℝ) * (plKappaLo α * (n : ℝ) ^ (-(1 + α))) := by
          rw [← hmul]
          ring
      _ ≤ (n : ℝ) * eigenKappa lam δ (n : ℝ) := mul_le_mul_of_nonneg_left h1 hn_r.le
  · rw [cbpKappa_def]
    calc (n : ℝ) * eigenKappa lam δ (n : ℝ) ≤
          (n : ℝ) * (plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) :=
          mul_le_mul_of_nonneg_left h2 hn_r.le
      _ = plKappaHi α c₀ * (n : ℝ) ^ (-α) := by
          rw [← hmul]
          ring

/-! ### Uniform bounds on the variance-inflation factor `γ` -/

private theorem pl_ratio_ge {c d s x y : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hxy : 0 < x + y)
    (hx : c * s ≤ x) (hsum : x + y ≤ d * s) : c / d ≤ x / (x + y) := by
  rw [div_le_div_iff₀ hd hxy]
  calc c * (x + y) ≤ c * (d * s) := mul_le_mul_of_nonneg_left hsum hc
    _ = (c * s) * d := by ring
    _ ≤ x * d := mul_le_mul_of_nonneg_right hx hd.le

private theorem pl_mid_mode_bounds {α c₀ κ : ℝ} (hα : 0 < α) (hc₀ : 0 ≤ c₀) {n i : ℕ}
    (hn : 1 ≤ n) (hi1 : n ≤ i) (hi2 : i < 2 * n)
    (hκ_lo : plKappaLo α * (n : ℝ) ^ (-(1 + α)) ≤ κ)
    (hκ_hi : κ ≤ plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) :
    let li := powerLawEig α i
    plGammaGap α c₀ ≤ (κ / (li + κ)) ^ 2 ∧
      plGammaGap α c₀ ≤ (li / (li + κ)) ^ 2 ∧
      plGammaGap α c₀ ≤ (li / (li + κ)) * (1 - li / (li + κ)) := by
  intro li
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set s : ℝ := (n : ℝ) ^ (-(1 + α))
  have hs : 0 < s := Real.rpow_pos_of_pos hn_r _
  obtain ⟨hclo, hchi, _, _, _⟩ := pl_consts_pos hα hc₀ 0
  have hli_lo : plKappaLo α * s ≤ li := by
    dsimp only [li]
    rw [plKappaLo_def, powerLawEig_def]
    calc (2 : ℝ) ^ (-(1 + α)) * s = (2 * (n : ℝ)) ^ (-(1 + α)) :=
          (Real.mul_rpow (by norm_num) hn_r.le).symm
      _ ≤ ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (by omega : i + 1 ≤ 2 * n)) (by linarith)
  have hli_hi : li ≤ s := by
    dsimp only [li]
    rw [powerLawEig_def]
    exact Real.rpow_le_rpow_of_nonpos hn_r (by exact_mod_cast (by omega : n ≤ i + 1)) (by linarith)
  have hden_pos : 0 < li + κ := by linarith [mul_pos hclo hs]
  have hden_hi : li + κ ≤ (1 + plKappaHi α c₀) * s := by linarith
  have h1 : plKappaLo α / (1 + plKappaHi α c₀) ≤ κ / (li + κ) := by
    rw [add_comm li κ]
    exact pl_ratio_ge hclo.le (by positivity) (by linarith) hκ_lo (by linarith)
  have h2 : plKappaLo α / (1 + plKappaHi α c₀) ≤ li / (li + κ) :=
    pl_ratio_ge hclo.le (by positivity) hden_pos hli_lo hden_hi
  have hsub : 1 - li / (li + κ) = κ / (li + κ) := by
    field_simp [hden_pos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [plGammaGap_def, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  · rw [plGammaGap_def, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) h2 2
  · rw [hsub, plGammaGap_def, ← div_pow, sq]
    exact mul_le_mul h2 h1 (by positivity) (div_nonneg (powerLawEig_pos α i).le hden_pos.le)

/-- **Uniform two-sided `γ(n) ≍ 1` bounds**: for `α > 0`, `0 ≤ δ ≤ c₀ n^{-α}`, `n ≥ 1`, and
`M ≥ 2 n`, `plGammaGap α c₀ ≤ cbpGamma lam δ n ≤ 1 - plGammaGap α c₀` uniformly in `n`, `M`,
and `δ`. -/
theorem powerLaw_gamma_bounds {α c₀ δ : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    plGammaGap α c₀ ≤ cbpGamma lam δ (n : ℝ) ∧
      cbpGamma lam δ (n : ℝ) ≤ 1 - plGammaGap α c₀ := by
  intro lam
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 ≤ c₀ :=
    nonneg_of_mul_nonneg_left (hδ0.trans hδ) (Real.rpow_pos_of_pos hn_r (-α))
  have hv := powerLaw_eigenValid (α := α) hδ0 hn (by omega : n < M)
  obtain ⟨hκ_lo, hκ_hi, _, _⟩ := powerLaw_kappa_bounds hα hδ0 hn hM hδ
  let S : Finset (Fin M) := Finset.univ.filter (fun i => n ≤ i.val ∧ i.val < 2 * n)
  have hScard : S.card = n := by
    have hbij : S.card = (Finset.Ico n (2 * n)).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun _ hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h) fun k hk => by
          have hk2 : k < 2 * n := (Finset.mem_Ico.mp hk).2
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩,
            rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  constructor
  · rw [cbpGamma_def, le_div_iff₀ hn_r]
    calc plGammaGap α c₀ * (n : ℝ)
        = ∑ _i ∈ S, plGammaGap α c₀ := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, (eigenModeLrn lam δ (n : ℝ) i) ^ 2 := Finset.sum_le_sum fun i hi => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          rw [eigenModeLrn_def]
          exact (pl_mid_mode_bounds hα hc₀ hn h1 h2 hκ_lo hκ_hi).2.1
      _ ≤ ∑ i : Fin M, (eigenModeLrn lam δ (n : ℝ) i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  · have hsub := eigenKappa_sub_sum_sq_eq hv
    have hsum_ge : (n : ℝ) * plGammaGap α c₀ ≤
        ∑ i : Fin M, eigenModeLrn lam δ (n : ℝ) i * (1 - eigenModeLrn lam δ (n : ℝ) i) := by
      calc (n : ℝ) * plGammaGap α c₀
          = ∑ _i ∈ S, plGammaGap α c₀ := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, eigenModeLrn lam δ (n : ℝ) i * (1 - eigenModeLrn lam δ (n : ℝ) i) :=
            Finset.sum_le_sum fun i hi => by
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              rw [eigenModeLrn_def]
              exact (pl_mid_mode_bounds hα hc₀ hn h1 h2 hκ_lo hκ_hi).2.2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
            mul_nonneg (eigenModeLrn_bounds hv i).1
              (sub_nonneg.mpr (eigenModeLrn_bounds hv i).2.1.le)
    have hδκ : 0 ≤ δ / eigenKappa lam δ (n : ℝ) := div_nonneg hδ0 (eigenKappa_pos hv).le
    rw [cbpGamma_def, div_le_iff₀ hn_r]
    linarith

/-! ### Shared bias-sum helpers for excess generalization error -/

private theorem pl_genErr_sandwich {γ gap B lo hi : ℝ} (hgap : 0 < gap) (hB : 0 ≤ B)
    (hγ_lo : gap ≤ 1 - γ) (hγ_le1 : 1 - γ ≤ 1) (hlo : lo ≤ B) (hhi : B ≤ hi) :
    lo ≤ (1 - γ)⁻¹ * B ∧ (1 - γ)⁻¹ * B ≤ gap⁻¹ * hi := by
  have h1γ_pos : 0 < 1 - γ := hgap.trans_le hγ_lo
  exact ⟨hlo.trans (le_mul_of_one_le_left hB ((one_le_inv₀ h1γ_pos).mpr hγ_le1)),
    mul_le_mul ((inv_le_inv₀ h1γ_pos hgap).mpr hγ_lo) hhi hB (inv_nonneg.mpr hgap.le)⟩

private theorem pl_source_tail_le {α β κ : ℝ} (hβ : 1 < β) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (M : ℕ) :
    ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < n),
        (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) ≤
      (β - 1)⁻¹ * (n : ℝ) ^ (-(β - 1)) := by
  have hfilt : (Finset.range M).filter (fun i => ¬ i < n) =
      (Finset.range M).filter (fun i => n ≤ i) :=
    Finset.filter_congr fun _ _ => not_lt
  rw [hfilt]
  calc _ ≤ ∑ i ∈ (Finset.range M).filter (fun i => n ≤ i), ((i + 1 : ℕ) : ℝ) ^ (-(1 + (β - 1))) :=
        Finset.sum_le_sum fun i _ => by
          have hli := powerLawEig_pos α i
          have hq : (κ / (powerLawEig α i + κ)) ^ 2 ≤ 1 :=
            pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
          rw [show -(1 + (β - 1)) = -β by ring]
          exact (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
            (one_mul _)
    _ ≤ (β - 1)⁻¹ * (n : ℝ) ^ (-(β - 1)) := pl_filter_tail_le (sub_pos.mpr hβ) hn

private theorem pl_source_head_pt {α β κ : ℝ} (hκ : 0 < κ) (i : ℕ) :
    (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) ≤
      κ ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) := by
  have hi_r : (0 : ℝ) < (i + 1 : ℕ) := by positivity
  have hq : κ / (powerLawEig α i + κ) ≤ κ / powerLawEig α i :=
    div_le_div_of_nonneg_left hκ.le (powerLawEig_pos α i) (by linarith)
  calc _ ≤ (κ / powerLawEig α i) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hκ.le (add_pos (powerLawEig_pos α i) hκ).le) hq 2)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = κ ^ 2 * (((powerLawEig α i)⁻¹) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β)) := by
        rw [div_eq_mul_inv, mul_pow]
        ring
    _ = κ ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) := by
        congr 1
        have hinv : (powerLawEig α i)⁻¹ = ((i + 1 : ℕ) : ℝ) ^ (1 + α) := by
          rw [powerLawEig_def, Real.rpow_neg hi_r.le, inv_inv]
        rw [hinv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hi_r.le, ← Real.rpow_add hi_r]
        congr 1
        push_cast
        ring

private theorem pl_kappa_sq_le {α c₀ κ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hκ : 0 < κ)
    (hκ_hi : κ ≤ plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) :
    κ ^ 2 ≤ plKappaHi α c₀ ^ 2 * (n : ℝ) ^ (-(2 * (1 + α))) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc κ ^ 2 ≤ (plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) ^ 2 := pow_le_pow_left₀ hκ.le hκ_hi 2
    _ = plKappaHi α c₀ ^ 2 * (n : ℝ) ^ (-(2 * (1 + α))) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 + α))) 2, ← Real.rpow_mul hn_r.le]
        congr 2
        push_cast
        ring

private theorem pl_genErr_eq_range {α δ : ℝ} {M n : ℕ}
    (hv : EigenValid (fun i : Fin M => powerLawEig α i) δ (n : ℝ)) {bsq : ℕ → ℝ}
    (wbar : Fin M → ℝ) (hw : ∀ i : Fin M, powerLawEig α i * (wbar i) ^ 2 = bsq i.val) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    let κ := eigenKappa lam δ (n : ℝ)
    cbpGenErr lam δ (n : ℝ) wbar 0 =
      (1 - cbpGamma lam δ (n : ℝ))⁻¹ *
        ∑ i ∈ Finset.range M, (κ / (powerLawEig α i + κ)) ^ 2 * bsq i := by
  intro lam κ
  have h := (cbpGenErr_eq_eigenTestMSE_sub_sq hv wbar 0).1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    one_div] at h
  rw [h, ← Fin.sum_univ_eq_sum_range (fun i => (κ / (powerLawEig α i + κ)) ^ 2 * bsq i) M]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(eigenModeLrn_bounds hv i).2.2, mul_pow, Real.sq_sqrt (powerLawEig_pos α i).le, hw i]

private theorem pl_source_wbar_sq {α β : ℝ} {M : ℕ} (i : Fin M) :
    powerLawEig α i * (√(((i.val + 1 : ℕ) : ℝ) ^ (-β) / powerLawEig α i)) ^ 2 =
      ((i.val + 1 : ℕ) : ℝ) ^ (-β) := by
  rw [Real.sq_sqrt (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (powerLawEig_pos α i).le), mul_div_cancel₀ _ (powerLawEig_pos α i).ne']

private theorem pl_mid_block_lower {α β c₀ κ : ℝ} (hα : 0 < α) (hc₀ : 0 ≤ c₀) (hβ : 0 ≤ β)
    {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (hκ_lo : plKappaLo α * (n : ℝ) ^ (-(1 + α)) ≤ κ)
    (hκ_hi : κ ≤ plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) :
    plGammaGap α c₀ * (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-(β - 1)) ≤
      ∑ i ∈ Finset.range M, (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : Finset.Ico n (2 * n) ⊆ Finset.range M := fun _ hi =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hM)
  calc plGammaGap α c₀ * (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-(β - 1))
      = ∑ _i ∈ Finset.Ico n (2 * n), (plGammaGap α c₀ * ((2 : ℝ) ^ (-β) * (n : ℝ) ^ (-β))) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul,
          ← pl_n_mul_rpow_neg hn β]
        ring
    _ ≤ ∑ i ∈ Finset.Ico n (2 * n),
          (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) :=
        Finset.sum_le_sum fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
          have hb : (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-β) ≤ ((i + 1 : ℕ) : ℝ) ^ (-β) := by
            rw [← Real.mul_rpow (by norm_num) hn_r.le]
            exact Real.rpow_le_rpow_of_nonpos (by positivity)
              (by exact_mod_cast (by omega : i + 1 ≤ 2 * n)) (by linarith)
          exact mul_le_mul (pl_mid_mode_bounds hα hc₀ hn h1 h2 hκ_lo hκ_hi).1 hb
            (by positivity) (sq_nonneg _)
    _ ≤ ∑ i ∈ Finset.range M, (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem pl_head_sum_le {α β κ : ℝ} (hκ : 0 < κ) (M n : ℕ) :
    ∑ i ∈ (Finset.range M).filter (fun i => i < n),
        (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) ≤
      κ ^ 2 * ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) := by
  calc _ ≤ ∑ i ∈ Finset.range n,
          (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ ≤ κ ^ 2 * ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => pl_source_head_pt hκ i

/-! ### Isotropic-teacher `E_g(n) ≍ n^{-α}` scaling -/

/-- **Isotropic-teacher power-law excess risk scaling**: for `λ_i = (i + 1)^{-(1 + α)}` (`α > 0`),
`w̄_i = 1` (so `b_i² = λ_i`), `0 ≤ δ ≤ c₀ n^{-α}`, `n ≥ 1`, and `M ≥ 2 n`, the noiseless
deterministic-equivalent curve satisfies
`plIsoLo α c₀ * n^{-α} ≤ cbpGenErr ≤ plIsoHi α c₀ * n^{-α}`. -/
theorem powerLaw_iso_detEq_genErr_bounds {α c₀ δ : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    plIsoLo α c₀ * (n : ℝ) ^ (-α) ≤ cbpGenErr lam δ (n : ℝ) (fun _ => 1) 0 ∧
      cbpGenErr lam δ (n : ℝ) (fun _ => 1) 0 ≤ plIsoHi α c₀ * (n : ℝ) ^ (-α) := by
  intro lam
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 ≤ c₀ := nonneg_of_mul_nonneg_left (hδ0.trans hδ) (Real.rpow_pos_of_pos hn_r (-α))
  obtain ⟨_, _, hgap, _, _⟩ := pl_consts_pos hα hc₀ 0
  have hv := powerLaw_eigenValid (α := α) hδ0 hn (by omega : n < M)
  set κ := eigenKappa lam δ (n : ℝ)
  have hκ_pos : 0 < κ := eigenKappa_pos hv
  obtain ⟨hκ_lo, hκ_hi, _, _⟩ := powerLaw_kappa_bounds hα hδ0 hn hM hδ
  obtain ⟨hγ_lo, hγ_hi⟩ := powerLaw_gamma_bounds hα hδ0 hn hM hδ
  let f : ℕ → ℝ := fun i => (κ / (powerLawEig α i + κ)) ^ 2 * powerLawEig α i
  have hf_nn : ∀ i, 0 ≤ f i := fun i => mul_nonneg (sq_nonneg _) (powerLawEig_pos α i).le
  have hbias_lo : plIsoLo α c₀ * (n : ℝ) ^ (-α) ≤ ∑ i ∈ Finset.range M, f i := by
    simpa only [f, plIsoLo_def, plKappaLo_def, add_sub_cancel_left, ← powerLawEig_def] using
      pl_mid_block_lower (α := α) (β := 1 + α) hα hc₀ (by linarith) hn hM hκ_lo hκ_hi
  have hbias_hi : ∑ i ∈ Finset.range M, f i ≤ (plKappaHi α c₀ + α⁻¹) * (n : ℝ) ^ (-α) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < n) f]
    have hhead : ∑ i ∈ (Finset.range M).filter (fun i => i < n), f i ≤
        plKappaHi α c₀ * (n : ℝ) ^ (-α) := by
      have hpt : ∀ i ∈ Finset.range n, f i ≤ κ := fun i _ => by
        have hli := powerLawEig_pos α i
        dsimp only [f]
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith))]
        nlinarith [sq_nonneg (powerLawEig α i - κ)]
      calc _ ≤ ∑ i ∈ Finset.range n, f i :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun i _ _ => hf_nn i)
        _ ≤ (n : ℝ) * κ := (Finset.sum_le_sum hpt).trans_eq (by simp)
        _ ≤ (n : ℝ) * (plKappaHi α c₀ * (n : ℝ) ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_left hκ_hi hn_r.le
        _ = plKappaHi α c₀ * (n : ℝ) ^ (-α) := by
            rw [mul_left_comm, pl_n_mul_rpow_neg hn (1 + α), add_sub_cancel_left]
    have htail : ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < n), f i ≤ α⁻¹ * (n : ℝ) ^ (-α) := by
      simpa only [f, add_sub_cancel_left, ← powerLawEig_def] using
        pl_source_tail_le (α := α) (β := 1 + α) (by linarith) hκ_pos hn M
    exact (add_le_add hhead htail).trans_eq (by ring)
  rw [pl_genErr_eq_range hv (fun _ => 1) (fun _ => by ring), plIsoHi_def, mul_assoc]
  exact pl_genErr_sandwich hgap (Finset.sum_nonneg fun i _ => hf_nn i)
    (by linarith) (by linarith) hbias_lo hbias_hi

/-! ### General source-condition scaling and saturation at `r = 2` -/

/-- **Unsaturated source-condition scaling (`1 < β < 2(1 + α) + 1`)**: for
`λ_i = (i + 1)^{-(1 + α)}` (`α > 0`), `b_i² = (i + 1)^{-β}`, `0 ≤ δ ≤ c₀ n^{-α}`, `n ≥ 1`,
and `M ≥ 2 n`, `cbpGenErr ≍ n^{-(β - 1)}`. -/
theorem powerLaw_source_unsaturated_genErr_bounds {α β c₀ δ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hlt : β < 2 * (1 + α) + 1) (hδ0 : 0 ≤ δ) {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    let wbar : Fin M → ℝ := fun i => √(((i.val + 1 : ℕ) : ℝ) ^ (-β) / powerLawEig α i)
    plSourceLo α β c₀ * (n : ℝ) ^ (-(β - 1)) ≤ cbpGenErr lam δ (n : ℝ) wbar 0 ∧
      cbpGenErr lam δ (n : ℝ) wbar 0 ≤ plSourceHi α β c₀ * (n : ℝ) ^ (-(β - 1)) := by
  intro lam wbar
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 ≤ c₀ := nonneg_of_mul_nonneg_left (hδ0.trans hδ) (Real.rpow_pos_of_pos hn_r (-α))
  obtain ⟨_, _, hgap, _, _⟩ := pl_consts_pos hα hc₀ β
  have hv := powerLaw_eigenValid (α := α) hδ0 hn (by omega : n < M)
  set κ := eigenKappa lam δ (n : ℝ)
  have hκ_pos : 0 < κ := eigenKappa_pos hv
  obtain ⟨hκ_lo, hκ_hi, _, _⟩ := powerLaw_kappa_bounds hα hδ0 hn hM hδ
  obtain ⟨hγ_lo, hγ_hi⟩ := powerLaw_gamma_bounds hα hδ0 hn hM hδ
  let f : ℕ → ℝ := fun i => (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β)
  have hbias_lo : plSourceLo α β c₀ * (n : ℝ) ^ (-(β - 1)) ≤ ∑ i ∈ Finset.range M, f i := by
    simp only [plSourceLo_def, hlt, ↓reduceIte]
    exact pl_mid_block_lower hα hc₀ (by linarith) hn hM hκ_lo hκ_hi
  have hbias_hi : ∑ i ∈ Finset.range M, f i ≤
      (plKappaHi α c₀ ^ 2 * (1 + (2 * (1 + α) - β + 1)⁻¹) + (β - 1)⁻¹) *
        (n : ℝ) ^ (-(β - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < n) f]
    have hhead : ∑ i ∈ (Finset.range M).filter (fun i => i < n), f i ≤
        plKappaHi α c₀ ^ 2 * (1 + (2 * (1 + α) - β + 1)⁻¹) * (n : ℝ) ^ (-(β - 1)) := by
      calc _ ≤ κ ^ 2 * ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) :=
            pl_head_sum_le hκ_pos M n
        _ ≤ (plKappaHi α c₀ ^ 2 * (n : ℝ) ^ (-(2 * (1 + α)))) *
              ((1 + (2 * (1 + α) - β + 1)⁻¹) * (n : ℝ) ^ (2 * (1 + α) - β + 1)) :=
            mul_le_mul (pl_kappa_sq_le hn hκ_pos hκ_hi)
              (Cslib.ForMathlib.Real.sum_range_rpow_le (p := 2 * (1 + α) - β) (by linarith) n)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = plKappaHi α c₀ ^ 2 * (1 + (2 * (1 + α) - β + 1)⁻¹) *
              ((n : ℝ) ^ (-(2 * (1 + α))) * (n : ℝ) ^ (2 * (1 + α) - β + 1)) := by ring
        _ = _ := by
            rw [← Real.rpow_add hn_r]
            congr 2
            ring
    exact (add_le_add hhead (pl_source_tail_le hβ hκ_pos hn M)).trans_eq (by ring)
  rw [pl_genErr_eq_range hv (bsq := fun i => ((i + 1 : ℕ) : ℝ) ^ (-β)) wbar
    (fun i => pl_source_wbar_sq (α := α) (β := β) i), plSourceHi_def, ite_eq_left hlt, mul_assoc]
  exact pl_genErr_sandwich hgap
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (by linarith) (by linarith) hbias_lo hbias_hi

/-- **Saturated source-condition scaling (`β > 2(1 + α) + 1`)**: for `λ_i = (i + 1)^{-(1 + α)}`
(`α > 0`), `b_i² = (i + 1)^{-β}`, `0 ≤ δ ≤ c₀ n^{-α}`, `n ≥ 1`, and `M ≥ 2 n`, the rate
saturates at `cbpGenErr ≍ n^{-2(1 + α)}`. -/
theorem powerLaw_source_saturated_genErr_bounds {α β c₀ δ : ℝ} (hα : 0 < α)
    (hgt : 2 * (1 + α) + 1 < β) (hδ0 : 0 ≤ δ) {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    let wbar : Fin M → ℝ := fun i => √(((i.val + 1 : ℕ) : ℝ) ^ (-β) / powerLawEig α i)
    plSourceLo α β c₀ * (n : ℝ) ^ (-(2 * (1 + α))) ≤ cbpGenErr lam δ (n : ℝ) wbar 0 ∧
      cbpGenErr lam δ (n : ℝ) wbar 0 ≤ plSourceHi α β c₀ * (n : ℝ) ^ (-(2 * (1 + α))) := by
  intro lam wbar
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnot : ¬ β < 2 * (1 + α) + 1 := not_lt.mpr hgt.le
  have hc₀ : 0 ≤ c₀ := nonneg_of_mul_nonneg_left (hδ0.trans hδ) (Real.rpow_pos_of_pos hn_r (-α))
  obtain ⟨_, hchi, hgap, _, _⟩ := pl_consts_pos hα hc₀ β
  have hv := powerLaw_eigenValid (α := α) hδ0 hn (by omega : n < M)
  set κ := eigenKappa lam δ (n : ℝ)
  have hκ_pos : 0 < κ := eigenKappa_pos hv
  obtain ⟨hκ_lo, hκ_hi, _, _⟩ := powerLaw_kappa_bounds hα hδ0 hn hM hδ
  obtain ⟨hγ_lo, hγ_hi⟩ := powerLaw_gamma_bounds hα hδ0 hn hM hδ
  let f : ℕ → ℝ := fun i => (κ / (powerLawEig α i + κ)) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-β)
  have hf_nn : ∀ i, 0 ≤ f i := fun _ =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbias_lo : plSourceLo α β c₀ * (n : ℝ) ^ (-(2 * (1 + α))) ≤ ∑ i ∈ Finset.range M, f i := by
    simp only [plSourceLo_def, hnot, ↓reduceIte]
    refine le_trans ?_
      (Finset.single_le_sum (fun i _ => hf_nn i) (Finset.mem_range.mpr (show 0 < M by omega)))
    have h0 : f 0 = (κ / (1 + κ)) ^ 2 := by simp [f, powerLawEig_def]
    have hκ_le : κ ≤ plKappaHi α c₀ :=
      hκ_hi.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)) hchi.le).trans_eq (mul_one _))
    have hq : plKappaLo α / (1 + plKappaHi α c₀) * (n : ℝ) ^ (-(1 + α)) ≤ κ / (1 + κ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ hκ_pos.le hκ_lo (by positivity) (by linarith)
    rw [h0]
    exact (le_of_eq (by
      rw [mul_pow, div_pow, ← plGammaGap_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_r.le]
      congr 2
      push_cast
      ring)).trans (pow_le_pow_left₀ (by positivity) hq 2)
  have hbias_hi : ∑ i ∈ Finset.range M, f i ≤
      (plKappaHi α c₀ ^ 2 * (1 + (β - 2 * (1 + α) - 1)⁻¹) + (β - 1)⁻¹) *
        (n : ℝ) ^ (-(2 * (1 + α))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < n) f]
    set q : ℝ := β - 2 * (1 + α) - 1
    have hq : 0 < q := by linarith
    have hsum_q : ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) ≤ 1 + q⁻¹ := by
      have heq : ∀ i, ((i + 1 : ℕ) : ℝ) ^ (2 * (1 + α) - β) = powerLawEig q i := fun i => by
        rw [powerLawEig_def]
        congr 1
        dsimp only [q]
        ring
      simp_rw [heq]
      exact pl_sum_range_le_one_add_inv hq n
    have hhead : ∑ i ∈ (Finset.range M).filter (fun i => i < n), f i ≤
        plKappaHi α c₀ ^ 2 * (1 + q⁻¹) * (n : ℝ) ^ (-(2 * (1 + α))) :=
      (pl_head_sum_le hκ_pos M n).trans
        ((mul_le_mul (pl_kappa_sq_le hn hκ_pos hκ_hi) hsum_q
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (by positivity)).trans_eq (by ring))
    have htail : ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < n), f i ≤
        (β - 1)⁻¹ * (n : ℝ) ^ (-(2 * (1 + α))) :=
      (pl_source_tail_le (α := α) (β := β) (by linarith) hκ_pos hn M).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (inv_nonneg.mpr (by linarith)))
    exact (add_le_add hhead htail).trans_eq (by ring)
  rw [pl_genErr_eq_range hv (bsq := fun i => ((i + 1 : ℕ) : ℝ) ^ (-β)) wbar
    (fun i => pl_source_wbar_sq (α := α) (β := β) i), plSourceHi_def, ite_eq_right hnot, mul_assoc]
  exact pl_genErr_sandwich hgap (Finset.sum_nonneg fun i _ => hf_nn i)
    (by linarith) (by linarith) hbias_lo hbias_hi

/-- **Unified source-condition scaling & saturation**: for `λ_i = (i + 1)^{-(1 + α)}` (`α > 0`),
`b_i² = (i + 1)^{-β}` (`β > 1`, `β ≠ 2(1 + α) + 1`), `0 ≤ δ ≤ c₀ n^{-α}`, `n ≥ 1`, and
`M ≥ 2 n`, `cbpGenErr ≍ n^{-min(β - 1, 2(1 + α))}`. -/
theorem powerLaw_source_detEq_genErr_bounds {α β c₀ δ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hne : β ≠ 2 * (1 + α) + 1) (hδ0 : 0 ≤ δ) {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    let wbar : Fin M → ℝ := fun i => √(((i.val + 1 : ℕ) : ℝ) ^ (-β) / powerLawEig α i)
    let e : ℝ := min (β - 1) (2 * (1 + α))
    plSourceLo α β c₀ * (n : ℝ) ^ (-e) ≤ cbpGenErr lam δ (n : ℝ) wbar 0 ∧
      cbpGenErr lam δ (n : ℝ) wbar 0 ≤ plSourceHi α β c₀ * (n : ℝ) ^ (-e) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : min (β - 1) (2 * (1 + α)) = β - 1 := min_eq_left (by linarith)
    simpa only [he] using powerLaw_source_unsaturated_genErr_bounds hα hβ hlt hδ0 hn hM hδ
  · have he : min (β - 1) (2 * (1 + α)) = 2 * (1 + α) := min_eq_right (by linarith)
    simpa only [he] using powerLaw_source_saturated_genErr_bounds hα hgt hδ0 hn hM hδ

/-- **Source-exponent `r` corollary**: for `b_i² = (i + 1)^{-(1 + r(1 + α))}` (`r > 0`, `r ≠ 2`),
`cbpGenErr ≍ n^{-min(r, 2) * (1 + α)}`, exhibiting KRR saturation at `r = 2`. -/
theorem powerLaw_source_r_bounds {α r c₀ δ : ℝ} (hα : 0 < α) (hr : 0 < r) (hr2 : r ≠ 2)
    (hδ0 : 0 ≤ δ) {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (hδ : δ ≤ c₀ * (n : ℝ) ^ (-α)) :
    let β : ℝ := 1 + r * (1 + α)
    let lam : Fin M → ℝ := fun i => powerLawEig α i
    let wbar : Fin M → ℝ := fun i => √(((i.val + 1 : ℕ) : ℝ) ^ (-β) / powerLawEig α i)
    plSourceLo α β c₀ * (n : ℝ) ^ (-(min r 2 * (1 + α))) ≤ cbpGenErr lam δ (n : ℝ) wbar 0 ∧
      cbpGenErr lam δ (n : ℝ) wbar 0 ≤ plSourceHi α β c₀ * (n : ℝ) ^ (-(min r 2 * (1 + α))) := by
  intro β lam wbar
  have hβ : 1 < β := by
    dsimp only [β]
    nlinarith
  have hne : β ≠ 2 * (1 + α) + 1 := by
    intro h
    apply hr2
    have : (r - 2) * (1 + α) = 0 := by
      dsimp only [β] at h
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith))
  have he : min (β - 1) (2 * (1 + α)) = min r 2 * (1 + α) := by
    dsimp only [β]
    rw [add_sub_cancel_left, ← min_mul_of_nonneg _ _ (by linarith : 0 ≤ 1 + α)]
  simpa only [he] using powerLaw_source_detEq_genErr_bounds hα hβ hne hδ0 hn hM hδ

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: at `α = 1`, `δ = 0`, `c₀ = 0`, `n = 1`, `M = 2`, the ridgeless power-law
scaling bounds apply with `plKappaLo 1 = 1 / 4`, `0 < cbpGamma < 1`, and
`0 < cbpGenErr ≤ plIsoHi 1 0`. -/
private example :
    let lam : Fin 2 → ℝ := fun i => powerLawEig 1 i
    plKappaLo 1 = 1 / 4 ∧
      plKappaLo 1 ≤ eigenKappa lam 0 1 ∧
      plGammaGap 1 0 ≤ cbpGamma lam 0 1 ∧
      cbpGamma lam 0 1 ≤ 1 - plGammaGap 1 0 ∧
      plIsoLo 1 0 ≤ cbpGenErr lam 0 1 (fun _ => 1) 0 ∧
      cbpGenErr lam 0 1 (fun _ => 1) 0 ≤ plIsoHi 1 0 := by
  intro lam
  have hlo : plKappaLo 1 = 1 / 4 := by
    rw [plKappaLo_def]
    norm_num
  have hδ : (0 : ℝ) ≤ 0 * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by norm_num
  have hκ := powerLaw_kappa_bounds (α := 1) (c₀ := 0) (δ := 0) (M := 2) (n := 1)
    one_pos le_rfl le_rfl (by omega) hδ
  have hγ := powerLaw_gamma_bounds (α := 1) (c₀ := 0) (δ := 0) (M := 2) (n := 1)
    one_pos le_rfl le_rfl (by omega) hδ
  have hE := powerLaw_iso_detEq_genErr_bounds (α := 1) (c₀ := 0) (δ := 0) (M := 2) (n := 1)
    one_pos le_rfl le_rfl (by omega) hδ
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hκ hγ hE
  exact ⟨hlo, hκ.1, hγ.1, hγ.2, hE.1, hE.2⟩

end

end Cslib.MachineLearning.Kernel.Scaling
