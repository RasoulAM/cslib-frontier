/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/SpecialFunctions/LogSumExp.lean)

public import CslibFrontier.Foundations.Analysis.Softmax
public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Log-sum-exp and calculus of softmax on finite types

Defines the log-sum-exp function `logSumExp z = log (∑ i, exp (z i))` and its temperature-scaled
smooth-maximum form `tempLogSumExp β z = β⁻¹ * logSumExp (β • z)` over an arbitrary finite index
type `ι`, building on `Cslib.ForMathlib.softmax` from `CslibFrontier.Foundations.Analysis.Softmax`.

Zero-case conventions:
* When `ι` is empty, both `logSumExp` and `tempLogSumExp β` are identically `0` (via
  `Real.log 0 = 0`), so smoothness, continuity, Fréchet derivatives, supporting-hyperplane
  inequalities, and convexity hold without `[Nonempty ι]`, whereas `exp_logSumExp`,
  `logSumExp_add_const`, and the `sup'` sandwich bounds require `[Nonempty ι]`.
* When `β = 0`, `tempLogSumExp 0` is identically `0` (via `0⁻¹ = 0`), whereas `logSumExp 0` on a
  nonempty `ι` is `log |ι|` (e.g. `log 2` for `|ι| = 2`). Hence `convexOn_tempLogSumExp` holds for
  `0 ≤ β` and `contDiff_tempLogSumExp` / `continuous_tempLogSumExp` hold for all `β`, while
  `hasFDerivAt_tempLogSumExp` and `tempLogSumExp_le_sup'_add` require `β ≠ 0` and
  `tempLogSumExp_add_sum_softmax_le` requires `0 < β`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.ForMathlib.logSumExp`: `log (∑ i, exp (z i))` on a finite type `ι`.
* `Cslib.ForMathlib.tempLogSumExp`: temperature-scaled `β⁻¹ * logSumExp (β • z)`.

## Main results

* `Cslib.ForMathlib.softmax_eq_exp_sub_logSumExp`: `softmax z i = exp (z i - logSumExp z)`.
* `Cslib.ForMathlib.one_sub_softmax_le_of_forall_le_sub`: exponential tail bound on
  `1 - softmax z i` from a uniform logit gap `c ≤ z i - z j` for `j ≠ i`.
* `Cslib.ForMathlib.le_tempLogSumExp`, `Cslib.ForMathlib.sup'_le_tempLogSumExp`,
  `Cslib.ForMathlib.tempLogSumExp_le_sup'_add`: sandwich bounds around the maximum coordinate.
* `Cslib.ForMathlib.hasFDerivAt_logSumExp`, `Cslib.ForMathlib.hasFDerivAt_tempLogSumExp`,
  `Cslib.ForMathlib.hasFDerivAt_softmax_apply`: Fréchet derivatives of `logSumExp`,
  `tempLogSumExp`, and each coordinate of `softmax`.
* `Cslib.ForMathlib.logSumExp_add_sum_softmax_le`,
  `Cslib.ForMathlib.tempLogSumExp_add_sum_softmax_le`,
  `Cslib.ForMathlib.convexOn_logSumExp`, `Cslib.ForMathlib.convexOn_tempLogSumExp`:
  first-order subgradient inequalities and global convexity on `ι → ℝ`.
-/

public noncomputable section

namespace Cslib.ForMathlib

open Real
open scoped BigOperators ENat

variable {ι : Type*} [Fintype ι]

/-- Log-sum-exp `log (∑ i, exp (z i))` of a real vector indexed by a finite type `ι`.
For empty `ι`, returns `0` via `Real.log 0 = 0`. -/
def logSumExp (z : ι → ℝ) : ℝ :=
  log (∑ i : ι, exp (z i))

/-- Temperature-scaled log-sum-exp (smooth maximum) `β⁻¹ * log (∑ i, exp (β * z i))` at inverse
temperature `β`. For `β = 0` or empty `ι`, returns `0` via `0⁻¹ = 0` and `Real.log 0 = 0`. -/
def tempLogSumExp (β : ℝ) (z : ι → ℝ) : ℝ :=
  β⁻¹ * logSumExp (β • z)

private theorem sum_exp_pos [Nonempty ι] (z : ι → ℝ) : 0 < ∑ i : ι, exp (z i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- Defining formula for `logSumExp`. -/
theorem logSumExp_def (z : ι → ℝ) : logSumExp z = log (∑ i : ι, exp (z i)) := by
  rw [logSumExp]

/-- `tempLogSumExp` in terms of `logSumExp`. -/
theorem tempLogSumExp_eq_inv_mul_logSumExp (β : ℝ) (z : ι → ℝ) :
    tempLogSumExp β z = β⁻¹ * logSumExp (β • z) := by
  rw [tempLogSumExp]

/-- Explicit formula for `tempLogSumExp`. -/
theorem tempLogSumExp_def (β : ℝ) (z : ι → ℝ) :
    tempLogSumExp β z = β⁻¹ * log (∑ i : ι, exp (β * z i)) := by
  simp only [tempLogSumExp, logSumExp, Pi.smul_apply, smul_eq_mul]

/-- At unit inverse temperature `β = 1`, `tempLogSumExp` reduces to `logSumExp`. -/
@[simp]
theorem tempLogSumExp_one (z : ι → ℝ) : tempLogSumExp 1 z = logSumExp z := by
  simp [tempLogSumExp]

/-- Exponentiating `logSumExp z` recovers the partition sum on any nonempty finite type. -/
@[simp]
theorem exp_logSumExp [Nonempty ι] (z : ι → ℝ) : exp (logSumExp z) = ∑ i : ι, exp (z i) :=
  exp_log (sum_exp_pos z)

/-- `softmax z i` expressed via `logSumExp z`. -/
theorem softmax_eq_exp_sub_logSumExp (z : ι → ℝ) (i : ι) :
    softmax z i = exp (z i - logSumExp z) := by
  have : Nonempty ι := ⟨i⟩
  rw [softmax, exp_sub, exp_logSumExp]

/-- Shift equivariance of `logSumExp`: adding a constant `c` to every coordinate adds `c`. -/
theorem logSumExp_add_const [Nonempty ι] (z : ι → ℝ) (c : ℝ) :
    logSumExp (fun i => z i + c) = logSumExp z + c := by
  simp only [logSumExp_def, exp_add, ← Finset.sum_mul]
  rw [log_mul (sum_exp_pos z).ne' (exp_pos c).ne', log_exp]

/-- Every coordinate `z i` is at most `logSumExp z`. -/
theorem le_logSumExp (z : ι → ℝ) (i : ι) : z i ≤ logSumExp z := by
  have h : exp (z i - logSumExp z) ≤ 1 :=
    softmax_eq_exp_sub_logSumExp z i ▸ softmax_apply_le_one z i
  linarith [exp_le_one_iff.mp h]

/-- Upper sandwich bound: `logSumExp z ≤ max_i z_i + log |ι|`. -/
theorem logSumExp_le_sup'_add [Nonempty ι] (z : ι → ℝ) :
    logSumExp z ≤ Finset.univ.sup' Finset.univ_nonempty z + log (Fintype.card ι : ℝ) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, exp (z i) ≤ (Fintype.card ι : ℝ) * exp M :=
    (Finset.sum_le_sum (g := fun _ => exp M) fun i _ =>
      exp_le_exp.mpr (Finset.le_sup' z (Finset.mem_univ i))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hlog := log_le_log (sum_exp_pos z) hsum
  rw [log_mul hcard.ne' (exp_pos M).ne', log_exp, add_comm] at hlog
  exact hlog

/-- Every coordinate `z i` is at most `tempLogSumExp β z` when `0 < β`. -/
theorem le_tempLogSumExp {β : ℝ} (hβ : 0 < β) (z : ι → ℝ) (i : ι) :
    z i ≤ tempLogSumExp β z := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, ← div_eq_inv_mul, le_div_iff₀ hβ, mul_comm]
  exact le_logSumExp (β • z) i

/-- Lower sandwich bound: `max_i z_i ≤ tempLogSumExp β z` when `0 < β`. -/
theorem sup'_le_tempLogSumExp [Nonempty ι] {β : ℝ} (hβ : 0 < β) (z : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z ≤ tempLogSumExp β z :=
  Finset.sup'_le _ _ fun i _ => le_tempLogSumExp hβ z i

/-- Upper sandwich bound: `tempLogSumExp β z ≤ max_i z_i + β⁻¹ * log |ι|` when `β ≠ 0`. -/
theorem tempLogSumExp_le_sup'_add [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (z : ι → ℝ) :
    tempLogSumExp β z ≤
      Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * log (Fintype.card ι : ℝ) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  rcases hβ.lt_or_gt with hneg | hpos
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (Fintype.card ι : ℝ) * exp (β * M) ≤ ∑ i : ι, exp (β * z i) :=
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        (Fintype.card ι : ℝ) * exp (β * M) = ∑ _i : ι, exp (β * M)).trans_le <|
        Finset.sum_le_sum fun i _ =>
          exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Finset.le_sup' z (Finset.mem_univ i)) hneg.le)
    have hlog := log_le_log (mul_pos hcard (exp_pos _)) hsum
    rw [log_mul hcard.ne' (exp_pos _).ne', log_exp] at hlog
    rw [tempLogSumExp_def]
    have h := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr hneg.le)
    rwa [mul_add, inv_mul_cancel_left₀ hβ, add_comm] at h
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (β • z) ≤ β * M :=
      Finset.sup'_le _ _ fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ i)) hpos.le
    have h : logSumExp (β • z) ≤ β * M + log (Fintype.card ι : ℝ) := by
      linarith [logSumExp_le_sup'_add (β • z)]
    rw [tempLogSumExp_eq_inv_mul_logSumExp]
    calc β⁻¹ * logSumExp (β • z)
        ≤ β⁻¹ * (β * M + log (Fintype.card ι : ℝ)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
      _ = M + β⁻¹ * log (Fintype.card ι : ℝ) := by
          rw [mul_add, inv_mul_cancel_left₀ hβ]

/-- Exponential upper bound on the residual softmax mass `1 - softmax z i` from a uniform lower
bound `c ≤ z i - z j` on the logit gap to every other index `j ≠ i`. -/
theorem one_sub_softmax_le_of_forall_le_sub (z : ι → ℝ) (i : ι) {c : ℝ}
    (hc : ∀ j : ι, j ≠ i → c ≤ z i - z j) :
    1 - softmax z i ≤ ((Fintype.card ι : ℝ) - 1) * exp (-c) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have h1p : 1 - softmax z i = ∑ j ∈ Finset.univ.erase i, softmax z j := by
    linarith [Finset.add_sum_erase Finset.univ (softmax z) (Finset.mem_univ i),
      sum_softmax_eq_one z]
  rw [h1p]
  calc ∑ j ∈ Finset.univ.erase i, softmax z j
      ≤ ∑ _j ∈ Finset.univ.erase i, exp (-c) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [softmax_eq_exp_sub_logSumExp]
        exact exp_le_exp.mpr (by linarith [hc j (Finset.ne_of_mem_erase hj), le_logSumExp z i])
    _ = ((Fintype.card ι : ℝ) - 1) * exp (-c) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- `logSumExp` is `C^n` on any finite index type (identically `0` when `ι` is empty). -/
@[fun_prop]
theorem contDiff_logSumExp {n : WithTop ℕ∞} : ContDiff ℝ n (logSumExp (ι := ι)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have h : logSumExp (ι := ι) = fun _ => 0 := funext fun z => by simp [logSumExp]
    rw [h]
    exact contDiff_const
  · exact (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : ι => ℝ) i).exp).log
      fun z => (sum_exp_pos z).ne'

/-- `tempLogSumExp β` is `C^n` on any finite index type for every `β`. -/
@[fun_prop]
theorem contDiff_tempLogSumExp {n : WithTop ℕ∞} (β : ℝ) :
    ContDiff ℝ n (tempLogSumExp (ι := ι) β) := by
  have h : tempLogSumExp (ι := ι) β = fun z => β⁻¹ * logSumExp (β • z) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_logSumExp.comp (contDiff_id.const_smul β))

/-- `logSumExp` is continuous on any finite index type. -/
@[fun_prop]
theorem continuous_logSumExp : Continuous (logSumExp (ι := ι)) :=
  (contDiff_logSumExp (n := 0)).continuous

/-- `tempLogSumExp β` is continuous on any finite index type for every `β`. -/
@[fun_prop]
theorem continuous_tempLogSumExp (β : ℝ) : Continuous (tempLogSumExp (ι := ι) β) :=
  (contDiff_tempLogSumExp (n := 0) β).continuous

/-- `softmax` is continuous as a map `(ι → ℝ) → (ι → ℝ)`. -/
@[fun_prop]
theorem continuous_softmax : Continuous (softmax (ι := ι)) := by
  refine continuous_pi fun i => ?_
  simp_rw [softmax_eq_exp_sub_logSumExp]
  exact ((continuous_apply i).sub continuous_logSumExp).rexp

/-- Fréchet derivative of `logSumExp` at `z`: `v ↦ ∑ i, softmax z i * v i`. -/
theorem hasFDerivAt_logSumExp (z : ι → ℝ) :
    HasFDerivAt (logSumExp (ι := ι))
      (∑ i : ι, softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have h : logSumExp (ι := ι) = fun _ => 0 := funext fun x => by simp [logSumExp]
    simpa [h] using hasFDerivAt_const (0 : ℝ) z
  · have hsum : HasFDerivAt (fun x : ι → ℝ => ∑ i : ι, exp (x i))
        (∑ i : ι, exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z :=
      HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i z).exp
    refine (hsum.log (sum_exp_pos z).ne').congr_fderiv ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, softmax, div_eq_inv_mul]

/-- Fréchet derivative of `tempLogSumExp β` at `z` for `β ≠ 0`:
`v ↦ ∑ i, softmax (β • z) i * v i`. -/
theorem hasFDerivAt_tempLogSumExp {β : ℝ} (hβ : β ≠ 0) (z : ι → ℝ) :
    HasFDerivAt (tempLogSumExp (ι := ι) β)
      (∑ i : ι, softmax (β • z) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z := by
  have hsmul : HasFDerivAt (fun x : ι → ℝ => β • x)
      (β • ContinuousLinearMap.id ℝ (ι → ℝ)) z :=
    (hasFDerivAt_id z).const_smul β
  refine (((hasFDerivAt_logSumExp (β • z)).comp z hsmul).const_mul β⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by field_simp [hβ]

/-- Fréchet derivative of the `i`-th coordinate `x ↦ softmax x i` at `z`:
`v ↦ softmax z i * (v i - ∑ j, softmax z j * v j)`. -/
theorem hasFDerivAt_softmax_apply (z : ι → ℝ) (i : ι) :
    HasFDerivAt (fun x : ι → ℝ => softmax x i)
      (softmax z i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
        ∑ j : ι, softmax z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)) z := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) i z).fun_sub (hasFDerivAt_logSumExp z)).exp
  rw [← softmax_eq_exp_sub_logSumExp z i] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
    softmax_eq_exp_sub_logSumExp x i)

/-- First-order convexity (subgradient) inequality for `logSumExp`. -/
theorem logSumExp_add_sum_softmax_le (x y : ι → ℝ) :
    logSumExp x + ∑ i : ι, softmax x i * (y i - x i) ≤ logSumExp y := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [logSumExp]
  · have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := softmax x) (p := fun i => y i - x i)
      (fun i _ => softmax_nonneg x i) (sum_softmax_eq_one x) (fun _ _ => Set.mem_univ _)
    have hrhs : ∑ i : ι, softmax x i * exp (y i - x i) = exp (logSumExp y - logSumExp x) := by
      rw [exp_sub, exp_logSumExp, exp_logSumExp, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [softmax, div_mul_eq_mul_div, ← exp_add, add_sub_cancel]
    simp only [smul_eq_mul] at hj
    rw [hrhs] at hj
    linarith [exp_le_exp.mp hj]

/-- First-order convexity (subgradient) inequality for `tempLogSumExp β` when `0 < β`. -/
theorem tempLogSumExp_add_sum_softmax_le {β : ℝ} (hβ : 0 < β) (x y : ι → ℝ) :
    tempLogSumExp β x + ∑ i : ι, softmax (β • x) i * (y i - x i) ≤ tempLogSumExp β y := by
  have h := logSumExp_add_sum_softmax_le (β • x) (β • y)
  have hmul : ∑ i : ι, softmax (β • x) i * ((β • y) i - (β • x) i) =
      β * ∑ i : ι, softmax (β • x) i * (y i - x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  rw [hmul] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
  rwa [mul_add, inv_mul_cancel_left₀ hβ.ne'] at h'

/-- `logSumExp` is convex on `ι → ℝ` for every finite type `ι`. -/
theorem convexOn_logSumExp : ConvexOn ℝ Set.univ (logSumExp (ι := ι)) :=
  convexOn_of_forall_add_le
    (g := fun x => ∑ i : ι, softmax x i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
    convex_univ fun x _ y _ => by
      simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul] using
        logSumExp_add_sum_softmax_le x y

/-- `tempLogSumExp β` is convex on `ι → ℝ` for every finite type `ι` and `0 ≤ β`. -/
theorem convexOn_tempLogSumExp {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (tempLogSumExp (ι := ι) β) := by
  rcases hβ.eq_or_lt with rfl | hpos
  · have h : tempLogSumExp (ι := ι) 0 = fun _ => 0 := funext fun x => by simp [tempLogSumExp]
    rw [h]
    exact convexOn_const 0 convex_univ
  · have h := ((convexOn_logSumExp (ι := ι)).comp_linearMap
      (β • LinearMap.id : (ι → ℝ) →ₗ[ℝ] ι → ℝ)).smul (inv_nonneg.mpr hpos.le)
    have heq : (fun x => β⁻¹ • (logSumExp ∘ ⇑(β • LinearMap.id : (ι → ℝ) →ₗ[ℝ] ι → ℝ)) x) =
        tempLogSumExp β := by
      ext x
      simp [tempLogSumExp_eq_inv_mul_logSumExp]
    rwa [Set.preimage_univ, heq] at h

end Cslib.ForMathlib
