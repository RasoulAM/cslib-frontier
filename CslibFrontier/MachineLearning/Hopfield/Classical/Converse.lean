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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.MachineLearning.Hopfield.Classical.Capacity
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp MPRV (1987) single-pattern stability converse (`C > 1/2`)

Formalizes the sharp single-pattern capacity converse of McEliece, Posner, Rodemich, and
Venkatesh [McEliece1987] for classical binary Hopfield networks under both zero-diagonal
(`hebbianZeroDiag`) and with-diagonal (`hebbianCoupling`) Hebbian couplings, in the sublinear-load
regime `M(N) / N → 0` with `C * N / log N ≤ M(N)` for any `C > 1/2`:

Splitting the `N` neurons into a probe set of size `K = ⌊N^{1 - δ}⌋₊` and a conditioning set
of size `L = N - K`, conditioning on the `L`-block overlaps (which concentrate around `m L` by
the fourth-moment Chebyshev bound and remain bounded by `O(√(N log N))` by the sub-Gaussian
tail), and applying independent exponential-tilting lower bounds
(`Cslib.BitString.expect_sum_mul_signVal_gt_ge_of_tilt`) across the `K` probe neurons proves
that a fixed pattern `ξ^{μ_N}` fails to be a fixed point with probability tending to `1`.

## Main results

* `Cslib.MachineLearning.Hopfield.Classical.mprv_single_stability_converse_tendsto_one`:
  sharp `C > 1/2` single-pattern stability converse ([McEliece1987]).

## References

* [R. J. McEliece, E. C. Posner, E. R. Rodemich, and S. S. Venkatesh, *The capacity of the
  Hopfield associative memory*][McEliece1987], IEEE Trans. Inform. Theory 33(4), 461–482.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Classical

open Cslib.BitString Cslib.ForMathlib.Fintype Cslib.ForMathlib.Real Filter Set
open scoped BigOperators Topology

/-! ### Exponential-tilting lower bound on good conditioning events -/

private theorem expect_sum_mul_signVal_gt_ge_of_good {m : ℕ} (a : Fin m → ℝ)
    {N ε V B : ℝ} (hN : 0 < N) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hVeq : ∑ ν : Fin m, a ν ^ 2 = V) (hVpos : 0 < V) (hVhi : V ≤ ε ^ 2 * N ^ 2 / 2)
    (hB : ∀ ν : Fin m, |a ν| ≤ B)
    (hlamB : ((1 + 4 * ε) * N / V) ^ 2 * B ^ 2 ≤ ε / 2) :
    (1 / 2 : ℝ) * Real.exp (-(1 / 2 + 9 * ε) * (N ^ 2 / V)) ≤
      𝔼 s : Fin m → Bool, if (1 + 2 * ε) * N < ∑ ν, a ν * signVal (s ν) then (1 : ℝ) else 0 := by
  set lam : ℝ := (1 + 4 * ε) * N / V
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  have hlamV : lam * V = (1 + 4 * ε) * N := by
    dsimp [lam]
    field_simp [hVpos.ne']
  have hmul_tanh (ν : Fin m) : a ν * Real.tanh (lam * a ν) = |a ν| * Real.tanh (lam * |a ν|) := by
    rcases le_or_gt 0 (a ν) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.tanh_neg, neg_mul_neg]
  have hμ_hi : ∑ ν : Fin m, a ν * Real.tanh (lam * a ν) ≤ (1 + 4 * ε) * N := by
    calc ∑ ν, a ν * Real.tanh (lam * a ν)
        ≤ ∑ ν, lam * a ν ^ 2 := Finset.sum_le_sum fun ν _ => by
          rw [hmul_tanh ν]
          have := mul_le_mul_of_nonneg_left
            (tanh_le_self (mul_nonneg hlam.le (abs_nonneg (a ν)))) (abs_nonneg (a ν))
          nlinarith [sq_abs (a ν)]
      _ = lam * V := by rw [← Finset.mul_sum, hVeq]
      _ = (1 + 4 * ε) * N := hlamV
  have hμ_lo : (1 + 2 * ε) * N + ε * N < ∑ ν : Fin m, a ν * Real.tanh (lam * a ν) := by
    have hsum_ge : lam * V * (1 - lam ^ 2 * B ^ 2 / 3) ≤
        ∑ ν, a ν * Real.tanh (lam * a ν) := by
      rw [← hVeq, show lam * (∑ ν, a ν ^ 2) * (1 - lam ^ 2 * B ^ 2 / 3) =
          ∑ ν, lam * a ν ^ 2 * (1 - lam ^ 2 * B ^ 2 / 3) by
        rw [Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [hmul_tanh ν]
      have hmul := mul_le_mul_of_nonneg_left
        (tanh_ge_sub_cube_div_three (mul_nonneg hlam.le (abs_nonneg (a ν)))) (abs_nonneg (a ν))
      have ha2 : a ν ^ 2 ≤ B ^ 2 := by
        have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB ν)
        nlinarith [sq_abs (a ν), hB ν, abs_nonneg (a ν)]
      have h4 : |a ν| * (lam * |a ν|) ^ 3 = lam ^ 3 * (a ν ^ 2 * a ν ^ 2) := by
        calc |a ν| * (lam * |a ν|) ^ 3 = lam ^ 3 * (|a ν| ^ 2 * |a ν| ^ 2) := by ring
          _ = lam ^ 3 * (a ν ^ 2 * a ν ^ 2) := by rw [sq_abs]
      have h2 : |a ν| * (lam * |a ν|) = lam * a ν ^ 2 := by
        calc |a ν| * (lam * |a ν|) = lam * |a ν| ^ 2 := by ring
          _ = lam * a ν ^ 2 := by rw [sq_abs]
      have h4le : lam ^ 3 * (a ν ^ 2 * a ν ^ 2) ≤ lam ^ 3 * (a ν ^ 2 * B ^ 2) := by
        have : 0 ≤ lam ^ 3 * a ν ^ 2 := by positivity
        nlinarith
      linarith
    rw [hlamV] at hsum_ge
    have hcoeff : 1 + 3 * ε < (1 + 4 * ε) * (1 - lam ^ 2 * B ^ 2 / 3) := by nlinarith
    linarith [mul_lt_mul_of_pos_right hcoeff hN]
  have htilt := expect_sum_mul_signVal_gt_ge_of_tilt a hlam.le (mul_pos hε0 hN) hμ_lo
    (by linarith : ∑ ν, a ν * Real.tanh (lam * a ν) + ε * N ≤ (1 + 5 * ε) * N)
    (by rw [hVeq]; linarith [show (ε * N) ^ 2 = ε ^ 2 * N ^ 2 by ring])
  refine le_trans ?_ htilt
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hZ : Real.exp (∑ ν : Fin m, Real.log (Real.cosh (lam * a ν))) =
      ∏ ν : Fin m, Real.cosh (lam * a ν) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun ν _ => Real.exp_log (Real.cosh_pos _)
  rw [← hZ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog_ge : lam ^ 2 * V / 2 * (1 - lam ^ 2 * B ^ 2 / 6) ≤
      ∑ ν : Fin m, Real.log (Real.cosh (lam * a ν)) := by
    rw [← hVeq, show lam ^ 2 * (∑ ν, a ν ^ 2) / 2 * (1 - lam ^ 2 * B ^ 2 / 6) =
        ∑ ν, (lam ^ 2 * a ν ^ 2 / 2 - lam ^ 4 * a ν ^ 2 * B ^ 2 / 12) by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    refine Finset.sum_le_sum fun ν _ => ?_
    have hq := log_cosh_ge_sq_div_two_sub_quartic (lam * a ν)
    have ha2 : a ν ^ 2 ≤ B ^ 2 := by
      have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB ν)
      nlinarith [sq_abs (a ν), hB ν, abs_nonneg (a ν)]
    have h4 : (lam * a ν) ^ 4 ≤ lam ^ 4 * a ν ^ 2 * B ^ 2 := by
      have : 0 ≤ lam ^ 4 * a ν ^ 2 := by positivity
      nlinarith [show (lam * a ν) ^ 4 = lam ^ 4 * a ν ^ 2 * a ν ^ 2 by ring]
    nlinarith [show (lam * a ν) ^ 2 = lam ^ 2 * a ν ^ 2 by ring]
  have hlam2V : lam ^ 2 * V = (1 + 4 * ε) ^ 2 * (N ^ 2 / V) := by
    dsimp [lam]
    field_simp [hVpos.ne']
  have hlamu : -lam * ((1 + 5 * ε) * N) = -((1 + 4 * ε) * (1 + 5 * ε)) * (N ^ 2 / V) := by
    dsimp [lam]
    field_simp [hVpos.ne']
  rw [hlam2V] at hlog_ge
  rw [hlamu]
  have hNV : 0 < N ^ 2 / V := by positivity
  have hbr : -(1 / 2 + 9 * ε) ≤
      (1 + 4 * ε) ^ 2 / 2 * (1 - lam ^ 2 * B ^ 2 / 6) - (1 + 4 * ε) * (1 + 5 * ε) := by
    nlinarith
  nlinarith

/-! ### Second-moment concentration and neuron-set decoupling -/

private theorem expect_row_sum_signVal_sq_dev_le {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    (𝔼 η : Fin m → Fin L → Bool,
      if δ * ((m : ℝ) * (L : ℝ)) ≤
          |(∑ ν : Fin m, (∑ l : Fin L, signVal (η ν l)) ^ 2) - (m : ℝ) * (L : ℝ)|
      then (1 : ℝ) else 0) ≤
      2 / (δ ^ 2 * (m : ℝ)) := by
  let d : (Fin L → Bool) → ℝ := fun x => (∑ l : Fin L, signVal (x l)) ^ 2 - (L : ℝ)
  have h2 : (𝔼 x : Fin L → Bool, (∑ l : Fin L, signVal (x l)) ^ 2) = (L : ℝ) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using expect_sq_sum_mul_signVal (fun _ : Fin L => (1 : ℝ))
  have h4 : (𝔼 x : Fin L → Bool, (∑ l : Fin L, signVal (x l)) ^ 4) ≤ 3 * (L : ℝ) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using expect_sum_mul_signVal_pow_four_le (fun _ : Fin L => (1 : ℝ))
  have hd_mean : (𝔼 x : Fin L → Bool, d x) = 0 := by
    simp [d, Finset.expect_sub_distrib, h2]
  have hd_sq : (𝔼 x : Fin L → Bool, d x ^ 2) ≤ 2 * (L : ℝ) ^ 2 := by
    have hexp (x : Fin L → Bool) : d x ^ 2 =
        (∑ l : Fin L, signVal (x l)) ^ 4 - 2 * (L : ℝ) * (∑ l : Fin L, signVal (x l)) ^ 2 +
          (L : ℝ) ^ 2 := by
      dsimp [d]
      ring
    simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty, h2]
    linarith
  have hpair (i j : Fin m) :
      (𝔼 η : Fin m → Fin L → Bool, d (η i) * d (η j)) =
        if i = j then 𝔼 x : Fin L → Bool, d x ^ 2 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sq]
      rw [← Fintype.expect_expect_update (fun η : Fin m → Fin L → Bool => d (η i) * d (η i)) i]
      simp [Function.update_self]
    · simp only [hij, ↓reduceIte]
      rw [Fintype.expect_apply_pair (fun x y => d x * d y) hij]
      simp [← Finset.mul_expect, hd_mean]
  have hvar : (𝔼 η : Fin m → Fin L → Bool, (∑ ν : Fin m, d (η ν)) ^ 2) ≤
      2 * (m : ℝ) * (L : ℝ) ^ 2 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    calc ∑ i : Fin m, 𝔼 η : Fin m → Fin L → Bool, ∑ j : Fin m, d (η i) * d (η j)
        = ∑ i : Fin m, ∑ j : Fin m, 𝔼 η : Fin m → Fin L → Bool, d (η i) * d (η j) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.expect_sum_comm]
      _ = ∑ _i : Fin m, 𝔼 x : Fin L → Bool, d x ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hpair]
          simp
      _ ≤ ∑ _i : Fin m, 2 * (L : ℝ) ^ 2 := Finset.sum_le_sum fun _ _ => hd_sq
      _ = 2 * (m : ℝ) * ((L : ℝ) * (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsum (η : Fin m → Fin L → Bool) :
      (∑ ν : Fin m, (∑ l : Fin L, signVal (η ν l)) ^ 2) - (m : ℝ) * (L : ℝ) =
        ∑ ν : Fin m, d (η ν) := by
    simp [d, Finset.sum_sub_distrib]
  simp_rw [hsum]
  rw [Fintype.expect_boole]
  calc (Finset.dens {η : Fin m → Fin L → Bool |
          δ * ((m : ℝ) * (L : ℝ)) ≤ |∑ ν : Fin m, d (η ν)|} : ℝ)
      ≤ (𝔼 η : Fin m → Fin L → Bool, (∑ ν : Fin m, d (η ν)) ^ 2) /
          (δ * ((m : ℝ) * (L : ℝ))) ^ 2 :=
        Fintype.dens_le_abs_le_expect_sq_div_sq _ (by positivity)
    _ ≤ (2 * (m : ℝ) * (L : ℝ) ^ 2) / (δ * ((m : ℝ) * (L : ℝ))) ^ 2 :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = 2 / (δ ^ 2 * (m : ℝ)) := by field_simp [hδ.ne', hmpos.ne', hLpos.ne']

private theorem mprv_converse_split_prob_le {m K L N : ℕ} (hKL : K + L = N)
    (hm : 0 < m) (hK : 2 ≤ K) (hL : 0 < L)
    {ε Vlo B q : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hVlo_pos : 0 < Vlo)
    (hVlo : Vlo ≤ (1 - ε / 2) * ((m : ℝ) * (L : ℝ)))
    (hVhi : (1 + ε / 2) * ((m : ℝ) * (L : ℝ)) ≤ ε ^ 2 * (N : ℝ) ^ 2 / 2)
    (hB_nn : 0 ≤ B)
    (hlamB : ((1 + 4 * ε) * (N : ℝ) / Vlo) ^ 2 * B ^ 2 ≤ ε / 2)
    (hq : q ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 + 9 * ε) * ((N : ℝ) ^ 2 / Vlo))) :
    (𝔼 η : Fin m → Fin N → Bool,
      if ∀ i : Fin N, crosstalk false (fun _ => false) i η ≤ (1 + ε) * (N : ℝ)
      then (1 : ℝ) else 0) ≤
      (K : ℝ) * Real.exp (-((ε * (N : ℝ)) ^ 2) / (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)))) +
        (8 / (ε ^ 2 * (m : ℝ)) +
          (m : ℝ) * (2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ))))) +
        Real.exp (-((K : ℝ) * q)) := by
  subst hKL
  set Nr : ℝ := ((K + L : ℕ) : ℝ)
  have hNpos : 0 < Nr := Nat.cast_pos.mpr (by omega)
  let badV (η : Fin m → Fin L → Bool) : Prop :=
    (ε / 2) * ((m : ℝ) * (L : ℝ)) ≤
      |(∑ ν : Fin m, (∑ l : Fin L, signVal (η ν l)) ^ 2) - (m : ℝ) * (L : ℝ)|
  let badB (η : Fin m → Fin L → Bool) : Prop :=
    ∃ ν : Fin m, B ≤ |∑ l : Fin L, signVal (η ν l)|
  let badR (ζ : Fin m → Fin K → Bool) : Prop :=
    ∃ i₀ : Fin K, ε * Nr ≤ crosstalk true (fun _ => false) i₀ ζ
  have hsplit_ct (η : Fin m → Fin L → Bool) (ζ : Fin m → Fin K → Bool) (i₀ : Fin K) :
      crosstalk false (fun _ => false) (Fin.castAdd L i₀)
          (fun ν => Fin.append (ζ ν) (η ν)) =
        (∑ ν : Fin m, (-(∑ l : Fin L, signVal (η ν l))) * signVal (ζ ν i₀)) -
          crosstalk true (fun _ => false) i₀ ζ := by
    rw [crosstalk_def, crosstalk_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hsum_all :
        (∑ j : Fin (K + L), signVal (Fin.append (ζ ν) (η ν) j)) =
        (∑ j : Fin K, signVal (ζ ν j)) + ∑ l : Fin L, signVal (η ν l) := by
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    have her1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (K + L) => signVal (Fin.append (ζ ν) (η ν) j))
      (Finset.mem_univ (Fin.castAdd L i₀))
    have her2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin K => signVal (ζ ν j)) (Finset.mem_univ i₀)
    simp only [Fin.append_left] at her1
    have her : (∑ j ∈ Finset.univ.erase (Fin.castAdd L i₀),
        signVal (Fin.append (ζ ν) (η ν) j)) =
        (∑ j ∈ Finset.univ.erase i₀, signVal (ζ ν j)) + ∑ l : Fin L, signVal (η ν l) := by
      linarith
    simp only [signVal_false, signVal_true, mul_one, Fin.append_left, her]
    ring
  have hbadR_le : (𝔼 ζ : Fin m → Fin K → Bool, if badR ζ then (1 : ℝ) else 0) ≤
      (K : ℝ) * Real.exp (-((ε * Nr) ^ 2) / (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)))) := by
    calc (𝔼 ζ : Fin m → Fin K → Bool, if badR ζ then (1 : ℝ) else 0)
        ≤ ∑ i₀ : Fin K, 𝔼 ζ : Fin m → Fin K → Bool,
            if ε * Nr ≤ crosstalk true (fun _ => false) i₀ ζ then (1 : ℝ) else 0 := by
          convert expect_boole_exists_le (𝕜 := ℝ)
            (fun i₀ (ζ : Fin m → Fin K → Bool) => ε * Nr ≤ crosstalk true (fun _ => false) i₀ ζ)
      _ ≤ ∑ _i₀ : Fin K,
            Real.exp (-((ε * Nr) ^ 2) / (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun i₀ _ =>
            expect_crosstalk_ge_le hm hK true (fun _ => false) i₀ (by positivity)
      _ = _ := by simp
  have hbadV_le : (𝔼 η : Fin m → Fin L → Bool, if badV η then (1 : ℝ) else 0) ≤
      8 / (ε ^ 2 * (m : ℝ)) := by
    refine (expect_row_sum_signVal_sq_dev_le hm hL (half_pos hε0)).trans_eq ?_
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hε0.ne', hmne]
    ring
  have hbadB_le : (𝔼 η : Fin m → Fin L → Bool, if badB η then (1 : ℝ) else 0) ≤
      (m : ℝ) * (2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ)))) := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hrow (ν : Fin m) :
        (𝔼 η : Fin m → Fin L → Bool,
          if B ≤ |∑ l : Fin L, signVal (η ν l)| then (1 : ℝ) else 0) ≤
          2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ))) := by
      rw [← Fintype.expect_expect_update (fun η : Fin m → Fin L → Bool =>
        if B ≤ |∑ l : Fin L, signVal (η ν l)| then (1 : ℝ) else 0) ν]
      simp only [Function.update_self, Finset.expect_const Finset.univ_nonempty,
        Fintype.expect_boole]
      have htail := dens_abs_sum_mul_signVal_ge_le (fun _ : Fin L => (1 : ℝ)) hLpos
        (by simp) hB_nn
      simpa only [one_mul] using htail
    calc (𝔼 η : Fin m → Fin L → Bool, if badB η then (1 : ℝ) else 0)
        ≤ ∑ ν : Fin m, 𝔼 η : Fin m → Fin L → Bool,
            if B ≤ |∑ l : Fin L, signVal (η ν l)| then (1 : ℝ) else 0 := by
          convert expect_boole_exists_le (𝕜 := ℝ)
            (fun ν (η : Fin m → Fin L → Bool) => B ≤ |∑ l : Fin L, signVal (η ν l)|)
      _ ≤ ∑ _ν : Fin m, 2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ))) :=
          Finset.sum_le_sum fun ν _ => hrow ν
      _ = _ := by simp
  have hcond (η : Fin m → Fin L → Bool) (hηV : ¬badV η) (hηB : ¬badB η) :
      (𝔼 ζ : Fin m → Fin K → Bool,
        if ∀ i₀ : Fin K,
            (∑ ν : Fin m, (-(∑ l : Fin L, signVal (η ν l))) * signVal (ζ ν i₀)) ≤ (1 + 2 * ε) * Nr
        then (1 : ℝ) else 0) ≤
        Real.exp (-((K : ℝ) * q)) := by
    let a : Fin m → ℝ := fun ν => -(∑ l : Fin L, signVal (η ν l))
    set V : ℝ := ∑ ν : Fin m, a ν ^ 2
    have hVeq : V = ∑ ν : Fin m, (∑ l : Fin L, signVal (η ν l)) ^ 2 := by
      simp [V, a]
    have hVdev : |V - (m : ℝ) * (L : ℝ)| < (ε / 2) * ((m : ℝ) * (L : ℝ)) := by
      rw [hVeq]
      exact lt_of_not_ge hηV
    have hV_ge : Vlo ≤ V := hVlo.trans (by linarith [(abs_lt.mp hVdev).1])
    have hV_le : V ≤ ε ^ 2 * Nr ^ 2 / 2 := le_trans (by linarith [(abs_lt.mp hVdev).2]) hVhi
    have hV_pos : 0 < V := lt_of_lt_of_le hVlo_pos hV_ge
    have haB (ν : Fin m) : |a ν| ≤ B := by
      dsimp [a]
      rw [abs_neg]
      exact le_of_not_ge fun h => hηB ⟨ν, h⟩
    have hlamB' : ((1 + 4 * ε) * Nr / V) ^ 2 * B ^ 2 ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hVlo_pos hV_ge) 2)
        (sq_nonneg B)) hlamB
    have htail := expect_sum_mul_signVal_gt_ge_of_good a hNpos hε0 hε1 rfl hV_pos hV_le haB hlamB'
    have hq_le : q ≤ 𝔼 s : Fin m → Bool,
        if (1 + 2 * ε) * Nr < ∑ ν, a ν * signVal (s ν) then (1 : ℝ) else 0 :=
      hq.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hdiv : Nr ^ 2 / V ≤ Nr ^ 2 / Vlo :=
          div_le_div_of_nonneg_left (sq_nonneg Nr) hVlo_pos hV_ge
        nlinarith)) (by norm_num)).trans htail)
    let f : (Fin m → Bool) → ℝ :=
      fun s => if ∑ ν, a ν * signVal (s ν) ≤ (1 + 2 * ε) * Nr then 1 else 0
    have hf_avg : (𝔼 s : Fin m → Bool, f s) ≤ Real.exp (-q) := by
      have hnot := expect_boole_not (𝕜 := ℝ)
        (fun s : Fin m → Bool => (1 + 2 * ε) * Nr < ∑ ν, a ν * signVal (s ν))
      simp only [not_lt] at hnot
      change (𝔼 s : Fin m → Bool,
        if ∑ ν, a ν * signVal (s ν) ≤ (1 + 2 * ε) * Nr then (1 : ℝ) else 0) ≤ _
      linarith [Real.add_one_le_exp (-q)]
    have hf_nn : 0 ≤ 𝔼 s : Fin m → Bool, f s := expect_boole_nonneg _
    change (𝔼 ζ : Fin m → Fin K → Bool,
        if ∀ i₀ : Fin K, ∑ ν, a ν * signVal (ζ ν i₀) ≤ (1 + 2 * ε) * Nr then (1 : ℝ) else 0) ≤ _
    have hprod_eq (ζ : Fin m → Fin K → Bool) :
        (if ∀ i₀ : Fin K, ∑ ν, a ν * signVal (ζ ν i₀) ≤ (1 + 2 * ε) * Nr then (1 : ℝ) else 0) =
        ∏ i₀ : Fin K,
          if ∑ ν, a ν * signVal (ζ ν i₀) ≤ (1 + 2 * ε) * Nr then (1 : ℝ) else 0 := by
      simpa using (Finset.prod_boole (s := Finset.univ)
        (p := fun i₀ : Fin K => ∑ ν, a ν * signVal (ζ ν i₀) ≤ (1 + 2 * ε) * Nr)
        (M₀ := ℝ)).symm
    simp_rw [hprod_eq]
    rw [expect_prod_coord_eq_pow f, Fintype.card_fin]
    calc (𝔼 s : Fin m → Bool, f s) ^ K ≤ (Real.exp (-q)) ^ K := pow_le_pow_left₀ hf_nn hf_avg K
      _ = Real.exp (-((K : ℝ) * q)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  let eSplit : ((Fin m → Fin L → Bool) × (Fin m → Fin K → Bool)) ≃
      (Fin m → Fin (K + L) → Bool) :=
    { toFun := fun p ν => Fin.append (p.2 ν) (p.1 ν)
      invFun := fun ξ =>
        (fun ν l => ξ ν (Fin.natAdd K l), fun ν k => ξ ν (Fin.castAdd L k))
      left_inv := fun ⟨η, ζ⟩ => by ext ν j <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ξ => by
        funext ν r
        refine Fin.addCases (fun k => ?_) (fun l => ?_) r <;>
          simp [Fin.append_left, Fin.append_right] }
  rw [← Fintype.expect_equiv eSplit
    (fun p => if ∀ i : Fin (K + L), crosstalk false (fun _ => false) i (eSplit p) ≤ (1 + ε) * Nr
      then (1 : ℝ) else 0)
    (fun η => if ∀ i : Fin (K + L), crosstalk false (fun _ => false) i η ≤ (1 + ε) * Nr
      then (1 : ℝ) else 0) (fun _ => rfl), Fintype.expect_prod_type]
  have hmain : (𝔼 η : Fin m → Fin L → Bool, 𝔼 ζ : Fin m → Fin K → Bool,
      if ∀ i : Fin (K + L), crosstalk false (fun _ => false) i (fun ν => Fin.append (ζ ν) (η ν)) ≤
          (1 + ε) * Nr then (1 : ℝ) else 0) ≤
      𝔼 η : Fin m → Fin L → Bool,
        ((𝔼 ζ : Fin m → Fin K → Bool, if badR ζ then (1 : ℝ) else 0) +
          ((if badV η then (1 : ℝ) else 0) + (if badB η then (1 : ℝ) else 0)) +
          Real.exp (-((K : ℝ) * q))) := by
    refine Finset.expect_le_expect fun η _ => ?_
    by_cases hbad : badV η ∨ badB η
    · have h1 : (𝔼 ζ : Fin m → Fin K → Bool,
          if ∀ i : Fin (K + L), crosstalk false (fun _ => false) i
              (fun ν => Fin.append (ζ ν) (η ν)) ≤ (1 + ε) * Nr then (1 : ℝ) else 0) ≤ 1 :=
        expect_boole_le_one _
      have hnn1 : 0 ≤ 𝔼 ζ : Fin m → Fin K → Bool, if badR ζ then (1 : ℝ) else 0 :=
        Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
      have hge1 : (1 : ℝ) ≤ (if badV η then 1 else 0) + (if badB η then 1 else 0) := by
        rcases hbad with hV | hB
        · simp only [hV, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hB, ↓reduceIte]
          split_ifs <;> norm_num
      linarith [Real.exp_pos (-((K : ℝ) * q))]
    · push Not at hbad
      obtain ⟨hηV, hηB⟩ := hbad
      simp only [hηV, hηB, ↓reduceIte, add_zero]
      have hpt (ζ : Fin m → Fin K → Bool) :
          (if ∀ i : Fin (K + L), crosstalk false (fun _ => false) i
              (fun ν => Fin.append (ζ ν) (η ν)) ≤ (1 + ε) * Nr then (1 : ℝ) else 0) ≤
          (if badR ζ then (1 : ℝ) else 0) +
            (if ∀ i₀ : Fin K,
                (∑ ν : Fin m, (-(∑ l : Fin L, signVal (η ν l))) * signVal (ζ ν i₀)) ≤
                  (1 + 2 * ε) * Nr then (1 : ℝ) else 0) := by
        by_cases hE : ∀ i : Fin (K + L), crosstalk false (fun _ => false) i
            (fun ν => Fin.append (ζ ν) (η ν)) ≤ (1 + ε) * Nr
        · rw [ite_eq_left hE]
          by_cases hR : badR ζ
          · rw [ite_eq_left hR]
            split_ifs <;> norm_num
          · rw [ite_eq_right hR, zero_add, ite_eq_left]
            intro i₀
            have hi := hE (Fin.castAdd L i₀)
            rw [hsplit_ct η ζ i₀] at hi
            have hRlt : crosstalk true (fun _ => false) i₀ ζ < ε * Nr :=
              lt_of_not_ge fun h => hR ⟨i₀, h⟩
            linarith
        · rw [ite_eq_right hE]
          split_ifs <;> norm_num
      exact (Finset.expect_le_expect fun ζ _ => hpt ζ).trans
        ((Finset.expect_add_distrib _ _ _).trans_le (add_le_add le_rfl (hcond η hηV hηB)))
  refine hmain.trans ?_
  simp only [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  linarith

private theorem mprv_converse_gauge_le {m M' N : ℕ} (hM' : M' = m + 1)
    (withDiag : Bool) (μ' : Fin M') {ε : ℝ} (hε0 : 0 ≤ ε) (hm_le : (m : ℝ) ≤ ε * (N : ℝ)) :
    (𝔼 ξ : Fin M' → Fin N → Bool,
      if ∀ i : Fin N,
          syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ μ') i = ξ μ' i then (1 : ℝ) else 0) ≤
    𝔼 η : Fin m → Fin N → Bool,
      if ∀ i : Fin N, crosstalk false (fun _ => false) i η ≤ (1 + ε) * (N : ℝ)
      then (1 : ℝ) else 0 := by
  subst hM'
  rw [Cslib.ForMathlib.Fin.expect_univ_insertNth μ']
  refine (Finset.expect_le_expect fun x _ => ?_).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)
  let eg : (Fin m → Fin N → Bool) ≃ (Fin m → Fin N → Bool) :=
    { toFun := fun η ν j => x j ^^ η ν j
      invFun := fun η ν j => x j ^^ η ν j
      left_inv := fun η => by funext ν j; dsimp only; cases x j <;> cases η ν j <;> rfl
      right_inv := fun η => by funext ν j; dsimp only; cases x j <;> cases η ν j <;> rfl }
  have hct_eq (η : Fin m → Fin N → Bool) (i : Fin N) :
      crosstalk (x i) x i (eg η) = crosstalk false (fun _ => false) i η := by
    rw [crosstalk_def, crosstalk_def]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have h1 : -signVal (x i) * signVal (eg η ν i) = -signVal false * signVal (η ν i) := by
      simp only [eg, Equiv.coe_fn_mk, signVal_xor, signVal_false]
      have hs := signVal_sq (x i)
      calc -signVal (x i) * (signVal (x i) * signVal (η ν i))
          = -(signVal (x i) ^ 2) * signVal (η ν i) := by ring
        _ = -1 * signVal (η ν i) := by rw [hs]
    have h2 : (∑ j ∈ Finset.univ.erase i, signVal (eg η ν j) * signVal (x j)) =
        ∑ j ∈ Finset.univ.erase i, signVal (η ν j) * signVal false := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [eg, Equiv.coe_fn_mk, signVal_xor, signVal_false, mul_one]
      have hs := signVal_sq (x j)
      calc signVal (x j) * signVal (η ν j) * signVal (x j)
          = signVal (x j) ^ 2 * signVal (η ν j) := by ring
        _ = signVal (η ν j) := by rw [hs, one_mul]
    rw [h1, h2]
  have hle : (𝔼 η : Fin m → Fin N → Bool,
      if ∀ i : Fin N, syncStep (if withDiag then hebbianCoupling (μ'.insertNth x η)
          else hebbianZeroDiag (μ'.insertNth x η)) 0
          ((μ'.insertNth x η : Fin (m + 1) → Fin N → Bool) μ') i =
          (μ'.insertNth x η : Fin (m + 1) → Fin N → Bool) μ' i then (1 : ℝ) else 0) ≤
      𝔼 η : Fin m → Fin N → Bool,
        if ∀ i : Fin N, crosstalk (x i) x i η ≤ (1 + ε) * (N : ℝ) then (1 : ℝ) else 0 := by
    refine Finset.expect_le_expect fun η _ => ?_
    by_cases hη : ∀ i : Fin N, syncStep (if withDiag then hebbianCoupling (μ'.insertNth x η)
        else hebbianZeroDiag (μ'.insertNth x η)) 0
        ((μ'.insertNth x η : Fin (m + 1) → Fin N → Bool) μ') i =
        (μ'.insertNth x η : Fin (m + 1) → Fin N → Bool) μ' i
    · rw [ite_eq_left hη, ite_eq_left]
      intro i
      have hi := hη i
      simp only [Fin.insertNth_apply_same, syncStep_apply, updateAt_def] at hi
      have hnn : 0 ≤ signVal (x i) *
          localField (if withDiag then hebbianCoupling (μ'.insertNth x η)
            else hebbianZeroDiag (μ'.insertNth x η)) x i := by
        by_contra hneg
        push Not at hneg
        simp only [Pi.zero_apply, sub_zero] at hi
        cases hxi : x i <;> simp [hxi, signRound] at hneg hi <;> linarith
      have hεN : 0 ≤ ε * (N : ℝ) := mul_nonneg hε0 (Nat.cast_nonneg N)
      cases withDiag
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnn
        rw [signVal_mul_localField_hebbianZeroDiag_insertNth] at hnn
        simp only [signVal_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hnn
        linarith
      · simp only [↓reduceIte] at hnn
        rw [signVal_mul_localField_hebbianCoupling_insertNth] at hnn
        simp only [signVal_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hnn
        linarith
    · rw [ite_eq_right hη]
      split_ifs <;> norm_num
  refine hle.trans_eq ?_
  rw [← Fintype.expect_equiv eg
    (fun η => if ∀ i : Fin N, crosstalk (x i) x i (eg η) ≤ (1 + ε) * (N : ℝ) then (1 : ℝ) else 0)
    (fun η => if ∀ i : Fin N, crosstalk (x i) x i η ≤ (1 + ε) * (N : ℝ) then (1 : ℝ) else 0)
    (fun _ => rfl)]
  simp_rw [hct_eq]

/-! ### Sharp `C > 1/2` MPRV single-pattern stability converse -/

private theorem tendsto_log_div_rpow_natCast {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem tendsto_converse_ub {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ =>
      Real.exp (-Real.log (N : ℝ)) +
        (8 / (ε ^ 2 * ((C / 2) * (N : ℝ) / Real.log (N : ℝ))) +
          2 * Real.exp (-2 * Real.log (N : ℝ))) +
        Real.exp (-(1 / 4 : ℝ) * (N : ℝ) ^ (2 * δ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun N : ℕ => Real.exp (-Real.log (N : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).congr
      fun N => by simp
  have t2 : Tendsto (fun N : ℕ =>
      8 / (ε ^ 2 * ((C / 2) * (N : ℝ) / Real.log (N : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        (16 / (ε ^ 2 * C)) * (Real.log (N : ℝ) / (N : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow_natCast one_pos).const_mul (16 / (ε ^ 2 * C))
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogne : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    rw [Real.rpow_one]
    field_simp [hε.ne', hC.ne', hNne, hlogne]
    ring
  have t3 : Tendsto (fun N : ℕ => 2 * Real.exp (-2 * Real.log (N : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (hlog.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul 2
  have t4 : Tendsto (fun N : ℕ => Real.exp (-(1 / 4 : ℝ) * (N : ℝ) ^ (2 * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_rpow_atTop (by positivity : 0 < 2 * δ)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by norm_num))
  simpa using (t1.add (t2.add t3)).add t4

private theorem converse_growth_eventually {C ε δ : ℝ} (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (h1δ : 0 < 1 - δ) {M : ℕ → ℕ}
    (hM_lo : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) / Real.log (N : ℝ) ≤ (M N : ℝ))
    (hM_hi : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ N ∧ C * (N : ℝ) / Real.log (N : ℝ) ≤ (M N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ∧ (M N : ℝ) / (N : ℝ) < ε ^ 2 / 4 ∧
      (4 : ℝ) ≤ (N : ℝ) ^ (1 - δ) ∧ (N : ℝ) ^ (-δ) < ε / 4 ∧
      Real.log (N : ℝ) / (N : ℝ) ^ δ < ε ^ 2 / 4 ∧
      Real.log (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) < min 1 (ε * ((1 - ε) * C) ^ 2 / 48) ∧
      Real.log (N : ℝ) / (N : ℝ) < C * ε / 8 := by
  have h1ε_pos : 0 < (1 - ε) * C := mul_pos (by linarith) hC
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN1 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < C * ε / 8 := by
    filter_upwards [(tendsto_log_div_rpow_natCast one_pos).eventually
      (gt_mem_nhds (by positivity : 0 < C * ε / 8))] with N hN
    simpa [Real.rpow_one] using hN
  filter_upwards [eventually_ge_atTop 4, hM_lo, hlog.eventually (eventually_ge_atTop 1),
    hM_hi.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4)),
    ((tendsto_rpow_atTop h1δ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4),
    ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    (tendsto_log_div_rpow_natCast hδ0).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4)),
    (tendsto_log_div_rpow_natCast (by norm_num : (0 : ℝ) < 1 / 3)).eventually
      (gt_mem_nhds (lt_min one_pos (by positivity : (0 : ℝ) < ε * ((1 - ε) * C) ^ 2 / 48))),
    hN1] with
    N h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Sublinear-load MPRV (1987) single-pattern stability converse (`C > 1/2`, [McEliece1987]):**
for any `C > 1/2`, any load sequence `M : ℕ → ℕ` with `C * N / log N ≤ M(N)` eventually and
`M(N) / N → 0`, and any pattern index sequence `μ : ∀ N, Fin (M N)`, a fixed pattern `ξ^{μ_N}`
fails to be a fixed point of the synchronous Hopfield update with probability tending to `1`,
for both zero-diagonal (`withDiag = false`) and with-diagonal (`withDiag = true`) Hebbian
couplings. -/
theorem mprv_single_stability_converse_tendsto_one {C : ℝ} (hC : 1 / 2 < C)
    (withDiag : Bool) {M : ℕ → ℕ}
    (hM_lo : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) / Real.log (N : ℝ) ≤ (M N : ℝ))
    (hM_hi : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (μ : ∀ N, Fin (M N)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ (μ N)) i ≠ ξ (μ N) i then (1 : ℝ) else 0) atTop (𝓝 1) := by
  have hCpos : 0 < C := by linarith
  set ε : ℝ := min (1 / 4) ((C - 1 / 2) / (2 * (9 + C)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_gap : (9 + C) * ε ≤ (C - 1 / 2) / 2 := by
    have hle : ε ≤ (C - 1 / 2) / (2 * (9 + C)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith : 0 < 2 * (9 + C))] at hle
    linarith
  have h1ε_pos : 0 < (1 - ε) * C := mul_pos (by linarith) hCpos
  set κ : ℝ := (1 / 2 + 9 * ε) / ((1 - ε) * C) with hκ_def
  have hκ_lt : κ < 1 := by
    rw [hκ_def, div_lt_one h1ε_pos]
    linarith
  set δ : ℝ := (1 - κ) / 3 with hδ_def
  have hδ_pos : 0 < δ := by linarith [hδ_def]
  have hκ_pos : 0 < κ := by
    rw [hκ_def]
    positivity
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ_def]
  suffices hzero : Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∀ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ (μ N)) i = ξ (μ N) i then (1 : ℝ) else 0) atTop (𝓝 0) by
    have hrew (N : ℕ) :
        (𝔼 ξ : Fin (M N) → Fin N → Bool,
          if ∃ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
              (ξ (μ N)) i ≠ ξ (μ N) i then (1 : ℝ) else 0) =
        1 - 𝔼 ξ : Fin (M N) → Fin N → Bool,
          if ∀ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
              (ξ (μ N)) i = ξ (μ N) i then (1 : ℝ) else 0 := by
      simpa only [not_forall] using expect_boole_not (𝕜 := ℝ)
        (fun ξ : Fin (M N) → Fin N → Bool =>
          ∀ i : Fin N, syncStep (if withDiag then hebbianCoupling ξ else hebbianZeroDiag ξ) 0
            (ξ (μ N)) i = ξ (μ N) i)
    simp_rw [hrew]
    simpa using tendsto_const_nhds.sub hzero
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num) ?_
    (tendsto_converse_ub hCpos hε0 hδ_pos)
  filter_upwards [converse_growth_eventually hCpos hε0 hε1 hδ_pos h1δ_pos hM_lo hM_hi] with
    N ⟨hN4, hMlo, hlog1, hMsm, hKbig, hKsm, hlogδ, hlog3, hlogN⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hM_ge_big : 8 / ε ≤ (M N : ℝ) := by
    have h1 : Real.log (N : ℝ) < C * ε / 8 * (N : ℝ) := (div_lt_iff₀ hNpos).mp hlogN
    refine le_trans ?_ hMlo
    rw [div_le_div_iff₀ hε0 hlog_pos]
    linarith only [h1]
  have hM_ge_2 : 2 ≤ M N := by
    have h2 : (2 : ℝ) ≤ 8 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    exact_mod_cast h2.trans hM_ge_big
  have hM_le_ε2 : (M N : ℝ) ≤ ε ^ 2 / 4 * (N : ℝ) := ((div_lt_iff₀ hNpos).mp hMsm).le
  have hM_le_εN : (M N : ℝ) ≤ ε * (N : ℝ) := by nlinarith only [hM_le_ε2, hε0, hε1, hNpos]
  have hM_le_N : (M N : ℝ) ≤ (N : ℝ) := by nlinarith only [hM_le_εN, hε1, hNpos]
  set m : ℕ := M N - 1
  have hm_pos : 0 < m := by omega
  have hm_cast : (m : ℝ) = (M N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_ge : (1 - ε / 4) * (M N : ℝ) ≤ (m : ℝ) := by
    rw [hm_cast]
    have : 4 / ε ≤ (M N : ℝ) :=
      (div_le_div_of_nonneg_right (by norm_num) hε0.le).trans hM_ge_big
    rw [div_le_iff₀ hε0] at this
    linarith
  have hm_ge_half : (C / 2) * (N : ℝ) / Real.log (N : ℝ) ≤ (m : ℝ) := by
    have : (1 / 2 : ℝ) * (M N : ℝ) ≤ (m : ℝ) := by
      nlinarith only [hm_ge, hε1, Nat.cast_nonneg (α := ℝ) (M N)]
    have h2 : (C / 2) * (N : ℝ) / Real.log (N : ℝ) =
        (1 / 2 : ℝ) * (C * (N : ℝ) / Real.log (N : ℝ)) := by ring
    linarith
  set K : ℕ := ⌊(N : ℝ) ^ (1 - δ)⌋₊
  have hK_le_rpow : (K : ℝ) ≤ (N : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
  have hK_ge_half : (N : ℝ) ^ (1 - δ) / 2 ≤ (K : ℝ) := by
    linarith [Nat.sub_one_lt_floor ((N : ℝ) ^ (1 - δ))]
  have hK_ge_2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hK_le_εN : (K : ℝ) ≤ (ε / 4) * (N : ℝ) := by
    calc (K : ℝ) ≤ (N : ℝ) ^ (1 - δ) := hK_le_rpow
      _ = (N : ℝ) * (N : ℝ) ^ (-δ) := by rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ (N : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hKsm.le hNpos.le
      _ = (ε / 4) * (N : ℝ) := mul_comm _ _
  have hK_le_N : K ≤ N := by
    have : (K : ℝ) ≤ (N : ℝ) := by nlinarith only [hK_le_εN, hε1, hNpos]
    exact_mod_cast this
  set L : ℕ := N - K
  have hKL : K + L = N := Nat.add_sub_of_le hK_le_N
  have hL_cast : (L : ℝ) = (N : ℝ) - (K : ℝ) := by rw [Nat.cast_sub hK_le_N]
  have hL_ge : (1 - ε / 4) * (N : ℝ) ≤ (L : ℝ) := by linarith
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < (L : ℝ) := by nlinarith only [hL_ge, hε1, hNpos]
    exact_mod_cast this
  have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hred := mprv_converse_gauge_le (N := N) (Nat.sub_add_cancel (by omega : 1 ≤ M N)).symm
    withDiag (μ N) hε0.le (by linarith)
  set Vlo : ℝ := (1 - ε) * C * (N : ℝ) ^ 2 / Real.log (N : ℝ) with hVlo_def
  set B : ℝ := Real.sqrt (6 * (N : ℝ) * Real.log (N : ℝ))
  set q : ℝ := (1 / 2 : ℝ) * (N : ℝ) ^ (-κ)
  have hVlo_pos : 0 < Vlo := by
    rw [hVlo_def]
    positivity
  have hVlo_le : Vlo ≤ (1 - ε / 2) * ((m : ℝ) * (L : ℝ)) := by
    have hprod : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 4) * (1 - ε / 4) := by
      have h1 : 1 - 3 * ε / 4 ≤ (1 - ε / 2) * (1 - ε / 4) := by nlinarith only [hε0]
      nlinarith only [h1, hε0, hε1]
    have hmL : (1 - ε / 4) * (C * (N : ℝ) / Real.log (N : ℝ)) * ((1 - ε / 4) * (N : ℝ)) ≤
        (m : ℝ) * (L : ℝ) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hMlo (by linarith)).trans hm_ge) hL_ge
        (mul_nonneg (by linarith only [hε1]) hNpos.le) (by positivity)
    calc Vlo = (1 - ε) * (C * (N : ℝ) ^ 2 / Real.log (N : ℝ)) := by
          rw [hVlo_def]
          ring
      _ ≤ ((1 - ε / 2) * (1 - ε / 4) * (1 - ε / 4)) * (C * (N : ℝ) ^ 2 / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (1 - ε / 2) *
            ((1 - ε / 4) * (C * (N : ℝ) / Real.log (N : ℝ)) * ((1 - ε / 4) * (N : ℝ))) := by ring
      _ ≤ (1 - ε / 2) * ((m : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_left hmL (by linarith)
  have hVhi_le : (1 + ε / 2) * ((m : ℝ) * (L : ℝ)) ≤ ε ^ 2 * (N : ℝ) ^ 2 / 2 := by
    have hm_le : (m : ℝ) ≤ (M N : ℝ) := by linarith
    have hmL : (m : ℝ) * (L : ℝ) ≤ (ε ^ 2 / 4 * (N : ℝ)) * (N : ℝ) :=
      mul_le_mul (hm_le.trans hM_le_ε2) hL_le_N (Nat.cast_nonneg L) (by positivity)
    have h1 := mul_le_mul (by linarith only [hε1] : 1 + ε / 2 ≤ 2) hmL (by positivity) (by norm_num)
    linarith only [h1]
  have hB_sq : B ^ 2 = 6 * (N : ℝ) * Real.log (N : ℝ) := Real.sq_sqrt (by positivity)
  have hlamB : ((1 + 4 * ε) * (N : ℝ) / Vlo) ^ 2 * B ^ 2 ≤ ε / 2 := by
    have h14 : (1 + 4 * ε) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
    have hcube : (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ≤ ε * ((1 - ε) * C) ^ 2 / 48 := by
      set u : ℝ := Real.log (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) with hu_def
      have hu_nn : 0 ≤ u := by
        rw [hu_def]
        positivity
      have hu_le1 : u ≤ 1 := (lt_of_lt_of_le hlog3 (min_le_left _ _)).le
      have hu_le : u ≤ ε * ((1 - ε) * C) ^ 2 / 48 :=
        (lt_of_lt_of_le hlog3 (min_le_right _ _)).le
      have hu3 : u ^ 3 = (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
        rw [hu_def, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hNpos.le]
        norm_num
      rw [← hu3]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu_nn, hu_le1]
      have : u ^ 3 ≤ u := by nlinarith only [hu_nn, hu2]
      exact this.trans hu_le
    rw [hB_sq]
    have heq : ((1 + 4 * ε) * (N : ℝ) / Vlo) ^ 2 * (6 * (N : ℝ) * Real.log (N : ℝ)) =
        (6 * (1 + 4 * ε) ^ 2 / ((1 - ε) * C) ^ 2) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
      rw [hVlo_def]
      field_simp [hNpos.ne', hlog_pos.ne', h1ε_pos.ne']
    rw [heq]
    calc (6 * (1 + 4 * ε) ^ 2 / ((1 - ε) * C) ^ 2) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))
        ≤ (24 / ((1 - ε) * C) ^ 2) * (ε * ((1 - ε) * C) ^ 2 / 48) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
            hcube (by positivity) (by positivity)
      _ = ε / 2 := by
          have h1ε : (1 - ε : ℝ) ≠ 0 := by linarith
          field_simp [h1ε, hCpos.ne']
          ring
  have hq_le : q ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 + 9 * ε) * ((N : ℝ) ^ 2 / Vlo)) := by
    dsimp [q]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    rw [hVlo_def, hκ_def]
    field_simp [hNpos.ne', hlog_pos.ne', h1ε_pos.ne']
  refine hred.trans ((mprv_converse_split_prob_le hKL hm_pos hK_ge_2 hL_pos
    hε0 hε1 hVlo_pos hVlo_le hVhi_le (Real.sqrt_nonneg _) hlamB hq_le).trans ?_)
  have hT1 : (K : ℝ) * Real.exp (-((ε * (N : ℝ)) ^ 2) /
        (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)))) ≤ Real.exp (-Real.log (N : ℝ)) := by
    have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) :=
      (by exact_mod_cast Nat.sub_le K 1 : ((K - 1 : ℕ) : ℝ) ≤ K).trans hK_le_rpow
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by linarith
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hden_le : 2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)) ≤ 2 * (N : ℝ) * (N : ℝ) ^ (1 - δ) := by
      linarith only [mul_le_mul hm_le_N hK1_le hK1_pos.le hNpos.le]
    have hexp_ge : 2 * Real.log (N : ℝ) ≤
        (ε * (N : ℝ)) ^ 2 / (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : Real.log (N : ℝ) ≤ ε ^ 2 / 4 * (N : ℝ) ^ δ :=
        ((div_lt_iff₀ (by positivity)).mp hlogδ).le
      have hpow : (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc 2 * Real.log (N : ℝ) * (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ)))
          ≤ 2 * (ε ^ 2 / 4 * (N : ℝ) ^ δ) * (2 * (N : ℝ) * (N : ℝ) ^ (1 - δ)) :=
            mul_le_mul (by linarith) hden_le (by positivity) (by positivity)
        _ = ε ^ 2 * (N : ℝ) * ((N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ)) := by ring
        _ = (ε * (N : ℝ)) ^ 2 := by
            rw [hpow]
            ring
    have hKN' : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK_le_N
    calc (K : ℝ) * Real.exp (-((ε * (N : ℝ)) ^ 2) / (2 * ((m : ℝ) * ((K - 1 : ℕ) : ℝ))))
        ≤ (N : ℝ) * Real.exp (-(2 * Real.log (N : ℝ))) :=
          mul_le_mul hKN' (Real.exp_le_exp.mpr (by
            rw [neg_div]
            linarith))
            (Real.exp_pos _).le hNpos.le
      _ = Real.exp (-Real.log (N : ℝ)) := by
          conv_lhs =>
            lhs
            rw [← Real.exp_log hNpos]
          rw [← Real.exp_add]
          congr 1
          ring
  have hT2 : 8 / (ε ^ 2 * (m : ℝ)) ≤
      8 / (ε ^ 2 * ((C / 2) * (N : ℝ) / Real.log (N : ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hm_ge_half (sq_nonneg ε))
  have hT3 : (m : ℝ) * (2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ)))) ≤
      2 * Real.exp (-2 * Real.log (N : ℝ)) := by
    have hLpos' : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have hdiv : 3 * Real.log (N : ℝ) ≤ B ^ 2 / (2 * (L : ℝ)) := by
      rw [hB_sq, le_div_iff₀ (by positivity)]
      nlinarith only [hL_le_N, hlog_pos]
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by linarith
    calc (m : ℝ) * (2 * Real.exp (-(B ^ 2) / (2 * (L : ℝ))))
        ≤ (N : ℝ) * (2 * Real.exp (-(3 * Real.log (N : ℝ)))) :=
          mul_le_mul hm_le_N
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by
                rw [neg_div]
                linarith)) (by norm_num))
            (by positivity) hNpos.le
      _ = 2 * Real.exp (-2 * Real.log (N : ℝ)) := by
          conv_lhs =>
            lhs
            rw [← Real.exp_log hNpos]
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hT4 : Real.exp (-((K : ℝ) * q)) ≤ Real.exp (-(1 / 4 : ℝ) * (N : ℝ) ^ (2 * δ)) := by
    apply Real.exp_le_exp.mpr
    have hKq : (1 / 4 : ℝ) * (N : ℝ) ^ (2 * δ) ≤ (K : ℝ) * q := by
      dsimp [q]
      calc (1 / 4 : ℝ) * (N : ℝ) ^ (2 * δ)
          = ((N : ℝ) ^ (1 - δ) / 2) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-κ)) := by
            have : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (-κ) = (N : ℝ) ^ (2 * δ) := by
              rw [← Real.rpow_add hNpos]
              congr 1
              rw [hδ_def]
              ring
            linarith
        _ ≤ (K : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-κ)) :=
            mul_le_mul_of_nonneg_right hK_ge_half (by positivity)
    linarith
  linarith

/-! ### Non-vacuity witness -/

/-- Witness: for `M(N) = max 1 ⌈N / log N⌉₊` (`C = 1 > 1/2`), a fixed pattern fails to be a
fixed point of the zero-diagonal Hopfield update with probability tending to `1`. -/
example :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (max 1 ⌈(N : ℝ) / Real.log (N : ℝ)⌉₊) → Fin N → Bool,
        if ∃ i : Fin N, syncStep (hebbianZeroDiag ξ) 0 (ξ ⟨0, by positivity⟩) i ≠
            ξ ⟨0, by positivity⟩ i then (1 : ℝ) else 0) atTop (𝓝 1) := by
  refine mprv_single_stability_converse_tendsto_one (C := 1) (by norm_num) false ?_ ?_
    (fun _ => ⟨0, by positivity⟩)
  · filter_upwards [eventually_ge_atTop 2] with N _
    have h1 : (N : ℝ) / Real.log (N : ℝ) ≤ (⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℝ) ≤
        (max 1 ⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℕ) := by
      exact_mod_cast le_max_right 1 _
    rw [one_mul]
    linarith
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (show Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹ + (N : ℝ)⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hmax : ((max 1 ⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℕ) : ℝ) ≤
        (N : ℝ) / Real.log (N : ℝ) + 1 := by
      have hceil : (⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1le : (1 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) + 1 := by
        have : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
        linarith
      rcases le_total 1 ⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ with h | h
      · rw [max_eq_right h]
        exact hceil
      · rw [max_eq_left h]
        simpa using h1le
    calc ((max 1 ⌈(N : ℝ) / Real.log (N : ℝ)⌉₊ : ℕ) : ℝ) / (N : ℝ)
        ≤ ((N : ℝ) / Real.log (N : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right hmax hNpos.le
      _ = (Real.log (N : ℝ))⁻¹ + (N : ℝ)⁻¹ := by
          field_simp [hNpos.ne', hlog.ne']

end Cslib.MachineLearning.Hopfield.Classical
