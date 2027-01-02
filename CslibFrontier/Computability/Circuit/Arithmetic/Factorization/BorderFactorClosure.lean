/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border

import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.BorderAlgebra
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ImplicitRootClosure
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.SymmetricRootFormula
import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Foundations.RingTheory.PowerSeries.BlowupFurstenberg
import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateHensel
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Exact-to-Border Polynomial Factorization Bound in Characteristic Zero

This module provides an original self-contained formalization of the exact-to-border multivariate
polynomial factorization bound in characteristic zero inside `namespace Cslib.Circuits.Arithmetic`,
tracking `#14351` and inspired by [BhattacharjeeEtAl2025], [Burgisser2004], and [Furstenberg1967]:
if a nonzero multivariate polynomial $f$ (of arbitrarily high degree) is computed within $s$
arithmetic circuit nodes over a field $\mathbb{F}$ of characteristic zero and $g \mid f$ has total
degree at most $d$, then $g$ is approximated within $\mathrm{poly}(s, d)$ arithmetic circuit nodes
in border complexity (`ApproximatedWithin`).

### Scope note

Internal theorem and page locators in [Burgisser2004], [BhattacharjeeEtAl2025], and
[Furstenberg1967] were not verified against the primary texts, `borderFactorCost s d =
(s + d + 6) ^ 80` is an original unoptimized explicit polynomial bound sufficient for polynomial
exact-to-border closure, and primary-source registration (together with remaining `#14351`
milestones) remains open on `#14351`.

## Main definitions

* `Cslib.Circuits.Arithmetic.borderFactorCost`: explicit polynomial node bound
  `(s + d + 6) ^ 80` for the exact-to-border factorization theorem in characteristic zero.

## Main results

* `Cslib.Circuits.Arithmetic.approximatedWithin_of_dvd`: exact-to-border polynomial factorization
  bound in characteristic zero (`ComputedWithin f s → ApproximatedWithin g (borderFactorCost s d)`).

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [S. Bhattacharjee, M. Kumar, S. S. Rai, V. Ramanathan, R. Saptharishi, and S. Saraf,
  *Closure under factorization from a result of Furstenberg*][BhattacharjeeEtAl2025].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open Cslib.ForMathlib.MvPolynomial (mapLinear coeff_mapLinear totalDegree_map_of_injective
  isUnit_iff_totalDegree_eq_zero_of_ne_zero)
open scoped LaurentSeries

universe u

/-- Explicit polynomial node bound for the exact-to-border polynomial factorization theorem
(`approximatedWithin_of_dvd`) in characteristic zero. -/
@[expose] def borderFactorCost (s d : ℕ) : ℕ :=
  (s + d + 6) ^ 80

section Helpers

private lemma six_pow_mul_le {R c a k : ℕ} (hR6 : 6 ≤ R) (hc : c ≤ 6 ^ k) :
    c * R ^ a ≤ R ^ (a + k) :=
  (Nat.mul_le_mul_right (R ^ a) (hc.trans (Nat.pow_le_pow_left hR6 k))).trans_eq
    (by rw [← pow_add, add_comm])

private lemma mul_pow_add_le {R m c d e a b k : ℕ} (hR6 : 6 ≤ R) (ha : 1 ≤ a)
    (hm : m ≤ R ^ b) (hd : d ≤ 6) (he : e ≤ 6) (hc : c + 2 ≤ 6 ^ k) :
    m * (c * R ^ a + d) + e ≤ R ^ (a + b + k) :=
  have hRa : 6 ≤ R ^ a := hR6.trans (Nat.le_self_pow (by omega) R)
  ((Nat.add_le_add
    (Nat.mul_le_mul hm ((Nat.add_le_add_left (hd.trans hRa) _).trans_eq
      (show c * R ^ a + R ^ a = (c + 1) * R ^ a by ring)))
    (he.trans (hRa.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))))).trans_eq
    (by rw [mul_left_comm, ← pow_add, add_comm b a, ← Nat.add_one_mul])).trans
    (six_pow_mul_le hR6 hc)

private lemma approximates_C_scalar {K σ : Type*} [CommRing K] (c : K) :
    Approximates (MvPolynomial.C (HahnSeries.C c) : MvPolynomial σ K⸨X⸩) (MvPolynomial.C c) := by
  simpa only [MvPolynomial.map_C] using approximates_map_C (MvPolynomial.C c : MvPolynomial σ K)

private theorem exists_active_fin_factor {F : Type*} [CommRing F] [IsDomain F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1)
      (g_fin : MvPolynomial (Fin n) F),
      n + c.size ≤ s ∧
      MvPolynomial.rename x (c.polynomial 0) = f ∧ MvPolynomial.rename x g_fin = g ∧
      c.polynomial 0 ≠ 0 ∧ g_fin ∣ c.polynomial 0 ∧ g_fin.totalDegree ≤ d := by
  classical
  obtain ⟨n₀, x₀, c₀, hn₀, hcf₀⟩ := hf
  let S_vars : Finset σ := univ.image x₀
  let eS : Fin #S_vars ≃ S_vars := S_vars.equivFin.symm
  let x : Fin #S_vars → σ := fun i => (eS i).val
  have hx_inj : Function.Injective x := fun _ _ h => eS.injective (Subtype.ext h)
  let c : Circuit (arithSignature F) #S_vars 1 :=
    c₀.mapInputs fun k => eS.symm ⟨x₀ k, mem_image_of_mem x₀ (mem_univ k)⟩
  have hren_f : MvPolynomial.rename x (c.polynomial 0) = f := by
    rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, rename_rename,
      show x ∘ _ = x₀ from funext fun _ => by simp [x], hcf₀]
  obtain ⟨g_fin, hren_g⟩ := exists_rename_eq_of_vars_subset_range g x hx_inj fun w hw => by
    obtain ⟨u, hfu⟩ := hdvd
    have hwf : w ∈ f.vars := by
      rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hw
      rw [mem_vars_iff_degreeOf_ne_zero, hfu, degreeOf_mul_eq (left_ne_zero_of_mul (hfu ▸ hf0))
        (right_ne_zero_of_mul (hfu ▸ hf0))]
      omega
    exact ⟨_, (mem_vars_rename x (c.polynomial 0) (hren_f.symm ▸ hwf)).choose_spec.2⟩
  exact ⟨#S_vars, x, c, g_fin,
    (Circuit.mapInputs_size _ _).symm ▸
      (Nat.add_le_add_right (card_image_le.trans (by simp)) _).trans hn₀,
    hren_f, hren_g, fun h0 => hf0 (by rw [← hren_f, h0, map_zero]),
    by simpa only [← hren_g, ← hren_f, killCompl_rename_app] using map_dvd (killCompl hx_inj) hdvd,
    le_trans (by
      rw [← hren_g, MvPolynomial.totalDegree, MvPolynomial.totalDegree,
        MvPolynomial.support_rename_of_injective hx_inj, Finset.sup_image]
      exact Finset.sup_le fun m hm => le_sup_of_le hm (Finsupp.degree_mapDomain x m).ge) hd⟩

end Helpers

section BorderClosureMain

private theorem computedWithin_preproc_and_deriv {F : Type*} [CommRing F] {n s : ℕ}
    (a b : Fin n → F) (c : Circuit (arithSignature F) n 1) (hs : n + c.size ≤ s) :
    ComputedWithin (preprocPoly a b (c.polynomial 0)) (26 * s + 3) ∧
    ComputedWithin (MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (c.polynomial 0)))
      (26 * s + 3) := by
  let U := MvPolynomial (Fin (n + 1)) F
  let I : Interpretation (arithSignature F) U := arithInterpretationWith F MvPolynomial.C
  let aff (i : Fin n) : (Fin (n + 1) → U) → U :=
    fun z => z i.castSucc + C (a i) * z (Fin.last n) + C (b i)
  let hconst (v : F) :=
    Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := inputs (n + 1)) v
  obtain ⟨d_pre, hd_comp, hd_size⟩ :=
    (Synthesis.family aff (fun _ => 5) fun i => (Synthesis.combine (result := aff i)
      (Synthesis.combine (result := fun z => z i.castSucc + C (a i) * z (Fin.last n))
        (Synthesis.of_mem (Set.mem_range_self i.castSucc))
        (Synthesis.combine (result := fun z => C (a i) * z (Fin.last n))
          (hconst (a i)) (Synthesis.of_mem (Set.mem_range_self (Fin.last n)))
          (Synthesis.arith_mul (Or.inl rfl) (Or.inr rfl)))
        (Synthesis.arith_add (Or.inl rfl) (Or.inr rfl)))
      (hconst (b i)) (Synthesis.arith_add (Or.inl rfl) (Or.inr rfl))).mono
      le_rfl le_rfl (by omega)).exists_circuit_outputs
  have hcPf_poly : (c.comp d_pre).polynomial 0 = preprocPoly a b (c.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_comp, hd_comp, ← Circuit.aeval_polynomial_mvPolynomial]
    rfl
  have hds : d_pre.size ≤ 5 * n := by simpa [mul_comm] using hd_size
  have : (c.comp d_pre).size ≤ 5 * s := (Circuit.size_comp c d_pre).le.trans (by omega)
  obtain ⟨c_grad, hcg_size, -, hcg0, hcg_der⟩ := (c.comp d_pre).exists_gradient 0
  let hcw (out : Fin (n + 2)) : ComputedWithin (c_grad.polynomial out) (26 * s + 3) :=
    ⟨n + 1, id, ⟨c_grad.program, fun _ => c_grad.outputs out⟩,
      (by omega : n + 1 + c_grad.size ≤ 26 * s + 3), AlgHom.congr_fun rename_id _⟩
  exact ⟨(hcg0.trans hcPf_poly) ▸ hcw 0,
    ((hcg_der (Fin.last n)).trans (congrArg _ hcPf_poly)) ▸ hcw (Fin.last n).succ⟩

private theorem evalLaurentLastTwo_blow_eq_affine {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] {n : ℕ} (α α_i β_j : E) (P : MvPolynomial (Fin (n + 1)) F) :
    evalLaurentLastTwo α_i β_j
      (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)) =
    aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k)
      (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)) P) := by
  have hhom :
      (evalLaurentLastTwo α_i β_j).comp
        ((blowPoly : MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
          (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E))).toRingHom) =
      (aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
          fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k) :
        MvPolynomial (Fin (n + 1)) E⸨X⸩ →ₐ[E⸨X⸩] _).toRingHom.comp
          (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E))) :=
    MvPolynomial.ringHom_ext (fun _ => by simp [MvPolynomial.shift]) fun k => Fin.lastCases
      (by simp [MvPolynomial.shift])
      (fun i => by
        simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_ofClass,
          Function.comp_apply, RingHom.coe_ofClass,
          MvPolynomial.shift_X, Fin.lastCases_castSucc, map_zero, add_zero, blowPoly_X_castSucc,
          map_mul, evalLaurentLastTwo_X_castSucc_castSucc, evalLaurentLastTwo_X_castSucc_last,
          evalLaurentLastTwo_X_last, MvPolynomial.map_X, aeval_X]
        rw [mul_assoc, ← MvPolynomial.C_mul, HahnSeries.single_mul_single, mul_comm (X i)]
        rfl) k
  exact RingHom.congr_fun hhom P

private theorem computedWithin_eval_blow_DN {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    {n s e : ℕ} {P_f : MvPolynomial (Fin (n + 1)) F}
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} {D_poly N_poly : MvPolynomial (Fin (n + 2)) E}
    (hD_poly : blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly)
    (hN_poly : MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
        blowPoly (MvPolynomial.pderiv (Fin.last n)
          (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f)) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly)
    (α_i β_j : E) (hβ : β_j ≠ 0) :
    ComputedWithin (evalLaurentLastTwo α_i β_j D_poly) (130 * s + 17) ∧
    ComputedWithin (evalLaurentLastTwo α_i β_j N_poly) (130 * s + 19) := by
  have heval_aff (P : MvPolynomial (Fin (n + 1)) F) (hP : ComputedWithin P (26 * s + 3)) :
      ComputedWithin (evalLaurentLastTwo α_i β_j
        (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)))
        (130 * s + 15) :=
    evalLaurentLastTwo_blow_eq_affine α α_i β_j P ▸
      (ComputedWithin.of_isAffineProjection (hP.map _) ⟨_, fun k => Fin.lastCases
        (Or.inl ⟨HahnSeries.single 1 β_j + HahnSeries.C α, Fin.lastCases_last⟩)
        (fun i => Or.inr ⟨i, HahnSeries.single 2 (α_i * β_j), 0, by simp⟩) k, rfl⟩).mono (by omega)
  have hy_eval (m : ℕ) : evalLaurentLastTwo α_i β_j
      (X (Fin.last (n + 1)) ^ m : MvPolynomial (Fin (n + 2)) E) =
      MvPolynomial.C (HahnSeries.single (m : ℤ) (β_j ^ m)) := by
    rw [map_pow, evalLaurentLastTwo_X_last, ← C_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_one]
  have hcancel (P : MvPolynomial (Fin (n + 2)) E) :
      evalLaurentLastTwo α_i β_j P =
        MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) *
          evalLaurentLastTwo α_i β_j (X (Fin.last (n + 1)) ^ e * P) := by
    rw [map_mul, hy_eval e, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel,
      inv_mul_cancel₀ (pow_ne_zero e hβ)]
    simp [HahnSeries.single_zero_one]
  exact ⟨((hcancel D_poly).trans (by rw [← hD_poly])) ▸
      ((computedWithin_C _).mul (heval_aff P_f hPf_cw)).mono (by omega), by
    rw [hcancel N_poly, ← hN_poly, map_mul, hy_eval 2, MvPolynomial.pderiv_shift, ← mul_assoc,
      ← map_mul]
    exact ((computedWithin_C _).mul (heval_aff (MvPolynomial.pderiv (Fin.last n) P_f) hdPf_cw)).mono
      (by omega)⟩

private lemma border_hterm_arith {s R : ℕ} (hsR : s ≤ R) (hR6 : 6 ≤ R) :
    1 + (1 + (130 * s + 19) + 1 + (2 * R * (2 * R * (130 * R + 1) + 2) + 1) + 1) + 1 ≤
      800 * R ^ 3 := by
  have : 2 * R * (2 * R * (130 * R + 1) + 2) = 520 * R ^ 3 + 4 * R ^ 2 + 4 * R := by ring
  linarith [Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 2 ≤ 3),
    Nat.le_self_pow (n := 3) (by decide) R]

private theorem border_approx_hensel_root {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} (hroot : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0) :
    ∃ Q_E : MvPolynomial (Fin n) E⸨X⸩,
      Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) ∧
      ComputedWithin Q_E ((s + d + 6) ^ 11) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨Q_ps, hψ0, _, hfac_ps⟩ := mvPoly_taylor_factor_pow hfac hsep hcop hroot
  set ψ : MvPowerSeries (Fin n) E := mvHenselRoot P_h α - MvPowerSeries.C α
  obtain ⟨D_poly, N_poly, hD_poly, hN_poly, hH_extract⟩ :=
    blowup_furstenberg_extract (Nat.cast_ne_zero.mpr (by omega) : (e : E) ≠ 0)
      (P_sh := MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) hψ0 hfac_ps.1
      ((show MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f =
          aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
            (MvPolynomial.map (algebraMap F E) P_f) from
          (MvPolynomial.shift_map ..).symm.trans (congrArg (aeval · _)
            (funext (Fin.lastCases (by simp) fun _ => by simp)))).symm ▸ hfac_ps.2)
  set γ : E := MvPowerSeries.constantCoeff Q_ps
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - C γ⁻¹ * D_poly
  let nodes₁ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨(·.val), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let nodes₂ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun j => j.val + 1, fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  let H_poly (r : ℕ) : MvPolynomial (Fin (n + 2)) E :=
    C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  refine ⟨C (HahnSeries.C α) + ∑ r ∈ Icc 1 d, ∑ ij : Fin (r + 1) × Fin (r + 1),
      C (HahnSeries.single (-(2 * r : ℤ))
        (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
      evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r), ?_, ?_⟩
  · suffices C α + ∑ r ∈ Icc 1 d, bivarLastCoeff r r (H_poly r) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α) from
      this ▸ (approximates_C_scalar α).add (Approximates.sum (Icc 1 d) fun r _ =>
        approximates_bivarBorderInterp (nodes₁ r) (nodes₂ r) (H_poly r))
    ext u
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C, MvPolynomial.coeff_sum,
      sum_congr rfl fun r _ => hH_extract r u, Finset.sum_ite_eq,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    rcases eq_or_ne u 0 with rfl | hu0
    · simpa using (sub_eq_zero.mp (by simpa [ψ] using hψ0)).symm
    · have hdeg_pos : 1 ≤ u.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff u).mp hu0)
      by_cases hud : u.degree ≤ d <;> simp [mem_Icc, hdeg_pos, hud, ψ, MvPowerSeries.coeff_C, hu0]
  · generalize hR_eq : s + d + 6 = R
    have hR6 : 6 ≤ R := by omega
    refine ((computedWithin_C _).add
      (ComputedWithin.sum (Icc 1 d) (s := R ^ 9) fun r hr => ?_)).mono <|
      (show 1 + (#(Icc 1 d) * (R ^ 9 + 1) + 1) + 1 = #(Icc 1 d) * (R ^ 9 + 1) + 3 by omega) ▸ by
        simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 3) (a := 9) (b := 1)
          (k := 1) hR6 (by omega)
          ((Nat.card_Icc 1 d).trans_le ((by omega : d + 1 - 1 ≤ R).trans_eq (pow_one R).symm))
          (by omega) (by omega) (by norm_num)
    have hrd : r ≤ d := (mem_Icc.mp hr).2
    refine (ComputedWithin.sum (s := 800 * R ^ 3) univ fun ij _ => ?_).mono ?_
    · let ev := evalLaurentLastTwo (n := n) (nodes₁ r ij.1) (nodes₂ r ij.2)
      obtain ⟨hD, hN⟩ := computedWithin_eval_blow_DN hPf_cw hdPf_cw hD_poly hN_poly
        (nodes₁ r ij.1) (nodes₂ r ij.2)
        (show (ij.2.val : E) + 1 ≠ 0 from by exact_mod_cast Nat.succ_ne_zero ij.2.val)
      have hR_ev : ComputedWithin (ev R_poly) (130 * R) :=
        (show ev R_poly = C 1 + C (HahnSeries.C (-γ⁻¹)) * ev D_poly by
          simp only [ev, R_poly, sub_eq_add_neg, map_add, map_one, map_neg, map_mul,
            evalLaurentLastTwo_C]
          ring).symm ▸
          ((computedWithin_C _).add ((computedWithin_C _).mul hD)).mono (by omega)
      have hsum_ev : ComputedWithin (∑ k ∈ range (2 * r + 1), ev R_poly ^ k)
          (2 * R * (2 * R * (130 * R + 1) + 2) + 1) :=
        (ComputedWithin.sum (range (2 * r + 1)) fun k hk => by
          simpa only [prod_const, card_range] using
            (ComputedWithin.prod (range k) (f := fun _ => ev R_poly) fun _ _ => hR_ev).mono <| by
              simpa only [card_range] using Nat.add_le_add_right (Nat.mul_le_mul_right _
                ((mem_range.mp hk).le.trans (by omega : 2 * r + 1 ≤ 2 * R))) 1).mono <| by
          simpa only [card_range] using
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ 2 * R)) 1
      change ComputedWithin (_ * ev (H_poly r)) (800 * R ^ 3)
      rw [show ev (H_poly r) = C (HahnSeries.C ((e : E) * γ)⁻¹) * ev N_poly *
          ∑ k ∈ range (2 * r + 1), ev R_poly ^ k by
            simp only [ev, H_poly, map_mul, map_sum, map_pow, evalLaurentLastTwo_C]]
      exact ((computedWithin_C _).mul (((computedWithin_C _).mul hN).mul hsum_ev)).mono
        (border_hterm_arith (by omega) hR6)
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact mul_pow_add_le (b := 2) (k := 4) hR6 (by omega)
        ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq R).symm) (by omega) (by omega)
        (by norm_num)

private theorem exists_fin_roots_of_monic_map {F L : Type*} [CommRing F] [Field L]
    [IsAlgClosed L] [Algebra F L] {μ : Polynomial F} (hμ_mon : μ.Monic) :
    ∃ β : Fin μ.natDegree → L,
      μ.map (algebraMap F L) =
        ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) := by
  have hsplit : Polynomial.Splits (μ.map (algebraMap F L)) := IsAlgClosed.splits _
  let rootsList := (μ.map (algebraMap F L)).roots.toList
  have hlen : rootsList.length = μ.natDegree := by
    rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsplit,
      hμ_mon.natDegree_map (algebraMap F L)]
  refine ⟨fun i => rootsList.get (Fin.cast hlen.symm i), ?_⟩
  rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit (hμ_mon.map _),
    show (μ.map (algebraMap F L)).roots = ↑rootsList from (Multiset.coe_toList _).symm,
    Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get rootsList, List.map_ofFn, Fin.prod_ofFn]
  exact Finset.prod_equiv (finCongr hlen) (fun _ => by simp) fun _ _ => rfl

private theorem aw_prod_truncTotal_mvHenselRoot {F L : Type u} [Field F] [CharZero F]
    [Field L] [Algebra F L] {n d : ℕ}
    {P_h : MvPolynomial (Fin (n + 1)) F}
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (β : Fin μ.natDegree → L)
    (hμ_split : μ.map (algebraMap F L) =
      ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i))) :
    haveI : Fact (Irreducible μ) := ⟨hμ_irr⟩
    let E := AdjoinRoot μ
    let d_u := μ.natDegree
    let B : Module.Basis (Fin d_u) F E :=
      (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
    let P_E : MvPolynomial (Fin n) E :=
      MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))
    let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      if hs : s_idx.val < d_u then mapLinear (B.coord ⟨s_idx.val, hs⟩) P_E else 0
    let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.val)
    let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      MvPolynomial.C (if s_idx.val = 0 then (1 : F) else 0)
    let hchar_aw : CharZeroOrGt F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u)) :=
      CharZeroOrGt.of_charZero F _
    MvPolynomial.map (algebraMap F L)
      (aeval (awInputs a_P g_P h_P) (awUniversalFormula d_u d_u hchar_aw d_u).polynomial) =
      ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  intro E d_u B P_E g_P a_P h_P hchar_aw
  let α : E := AdjoinRoot.root μ
  let φ := MvPolynomial.mapAlgHom (σ := Fin n) (Algebra.ofId F L)
  let a_fn (r : ℕ) := if hr : r < d_u + 1 then a_P ⟨r, hr⟩ else 0
  let g_fn (s : ℕ) := if hs : s < d_u + 1 then g_P ⟨s, hs⟩ else 0
  let h_fn (s : ℕ) := if hs : s < d_u + 1 then h_P ⟨s, hs⟩ else 0
  rw [aeval_awInputs_awUniversal]
  have hprod_C : (∏ i : Fin d_u, (Polynomial.X - Polynomial.C (C (β i)) :
      Polynomial (MvPolynomial (Fin n) L))) = Polynomial.map C (μ.map (algebraMap F L)) :=
    (prod_congr rfl fun _ _ => by simp).trans (hμ_split ▸ (Polynomial.map_prod _ _ _).symm)
  have ha_top : φ (a_fn d_u) = 1 := by
    simp [φ, a_fn, a_P, show μ.coeff d_u = 1 from hμ_mon.coeff_natDegree]
  have hu_cond (i : Fin d_u) : ∑ s ∈ range (d_u + 1), φ (h_fn s) * C (β i) ^ s = 1 :=
    (Finset.sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun _ _ hs0 => by
      simp [φ, h_fn, h_P, hs0]).trans (by simp [φ, h_fn, h_P])
  have haw := (coeff_awPhiPoly_map F φ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d_u))
    (a := a_fn) (g := g_fn) (h := h_fn) (fun i => C (β i)) (fun _ => 1)
    (fun r hr => by
      simp only [a_fn, dite_eq_left (Nat.lt_succ_of_le hr), ha_top, φ, a_P,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, map_one, one_mul, hprod_C,
        Polynomial.coeff_map]
      rfl)
    fun i => by rw [mul_one, hu_cond i]).2 d_u
  change φ _ = _
  rw [haw, show φ (a_fn d_u) ^ (d_u * d_u) *
      ∏ i : Fin d_u, ∑ s ∈ range (d_u + 1), φ (h_fn s) * C (β i) ^ s = 1 by
        simpa only [ha_top, one_pow, one_mul] using prod_eq_one fun i _ => hu_cond i,
    one_mul, Finset.esymm_map_val, show powersetCard d_u (univ : Finset (Fin d_u)) = {univ} by
      simpa only [card_univ, Fintype.card_fin] using powersetCard_self (univ : Finset (Fin d_u)),
    sum_singleton]
  refine prod_congr rfl fun i _ => ?_
  let lift_i : E →ₐ[F] L := AdjoinRoot.liftAlgHom μ (Algebra.ofId F L) (β i) (by
    rw [← Polynomial.eval_map, show (Algebra.ofId F L : F →+* L) = algebraMap F L from rfl,
      hμ_split, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp))
  have hlift_α : lift_i α = β i := AdjoinRoot.liftAlgHom_root (p := μ) (Algebra.ofId F L) (β i) _
  rw [mul_one, ← hlift_α, ← mvHenselRoot_map_algHom P_h lift_i α]
  ext u
  rw [MvPolynomial.coeff_sum, Finset.sum_range_succ, show g_fn d_u = 0 by simp [g_fn, g_P],
    map_zero, zero_mul, AddMonoidAlgebra.coeff_zero, zero_apply, add_zero,
    ← Fin.sum_univ_eq_sum_range, MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_map,
    AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, ← map_zero lift_i, ← apply_ite lift_i,
    ← MvPowerSeries.coeff_truncTotal_eq_ite, ← B.sum_repr (P_E.coeff u), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, Algebra.smul_def, show B j = α ^ (j : ℕ) by simp [B, α, AdjoinRoot.powerBasis'_gen],
    map_pow, hlift_α, ← C_pow, mul_comm, coeff_C_mul, mul_comm]
  simp only [φ, g_fn, g_P, MvPolynomial.mapAlgHom_apply, dite_eq_left (Nat.lt_succ_of_lt j.isLt),
    dite_eq_left j.isLt, MvPolynomial.coeff_map, coeff_mapLinear]
  rfl

private theorem border_approx_irred_factor_of_mu {F : Type u} [Field F] [CharZero F]
    {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (hμ_dvd : μ ∣ specZeroPoly P_h) (hμ_deg : μ.natDegree ≤ d) :
    let d_u := μ.natDegree
    ∃ (Q_u : MvPolynomial (Fin n) F⸨X⸩) (Φ_u : MvPolynomial (Fin n) F),
      Approximates Q_u Φ_u ∧
      ComputedWithin Q_u ((s + d + 6) ^ 47) ∧
      Φ_u.totalDegree ≤ d_u * d ∧
      ∀ (L : Type u) [Field L] [Algebra F L] (β : Fin d_u → L),
        μ.map (algebraMap F L) =
          ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
        MvPolynomial.map (algebraMap F L) Φ_u =
          ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  let E := AdjoinRoot μ
  let d_u := μ.natDegree
  let B : Module.Basis (Fin d_u) F E :=
    (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
  obtain ⟨Q_E, hQ_E_approx, hQ_E_cw⟩ :=
    border_approx_hensel_root (E := E) (α := AdjoinRoot.root μ) he1 hfac hsep hcop hPf_cw hdPf_cw
      (let ⟨_, hv⟩ := hμ_dvd
       by rw [hv, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_map,
           ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])
  let g_Q (s : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    if hs : s.val < d_u then
      mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord ⟨_, hs⟩)) Q_E
    else 0
  let g_P (s : Fin (d_u + 1)) := if hs : s.val < d_u then
    mapLinear (B.coord ⟨_, hs⟩)
      (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))) else 0
  let hchar_aw := CharZeroOrGt.of_charZero F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u))
  let F_aw := awUniversalFormula d_u d_u hchar_aw d_u
  refine ⟨aeval (awInputs (fun r => C (HahnSeries.C (μ.coeff r.val))) g_Q
        (fun s => C (HahnSeries.C (if s.val = 0 then (1 : F) else 0))))
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) F_aw.polynomial),
    aeval (awInputs (fun r => C (μ.coeff r.val)) g_P
        (fun s => C (if s.val = 0 then (1 : F) else 0))) F_aw.polynomial,
    (approximates_map_C F_aw.polynomial).aeval <|
      Fin.addCases (Fin.addCases (fun _ => by simpa using approximates_C_scalar _) fun s => by
          simp only [awInputs_left_right, g_Q, g_P]
          split_ifs
          · exact approximates_mapMvLinear _ hQ_E_approx
          · simpa using approximates_C_scalar (σ := Fin n) (0 : F))
        fun s => by
          simpa only [awInputs_right] using
            approximates_C_scalar (if s.val = 0 then (1 : F) else 0),
    ?_, ?_, fun _ _ _ β => aw_prod_truncTotal_mvHenselRoot hμ_mon hμ_irr β⟩
  · generalize hR_eq : s + d + 6 = R
    have ⟨hR6, hdu_R⟩ : 6 ≤ R ∧ d_u ≤ R := by omega
    have hC16 (c : F⸨X⸩) : ComputedWithin (C c : MvPolynomial (Fin n) F⸨X⸩) (R ^ 16) :=
      (computedWithin_C c).mono (Nat.one_le_pow 16 R (by omega))
    refine (computedWithin_aeval_spFormula (HahnSeries.C : F →+* F⸨X⸩) F_aw _
      (Fin.addCases (Fin.addCases (fun _ => by simpa only [awInputs_left_left] using hC16 _)
        fun s_idx => by
          simp only [awInputs_left_right, g_Q]
          split_ifs with hs
          · exact (computedWithin_coord_descent B (hR_eq ▸ hQ_E_cw) ⟨s_idx.val, hs⟩).mono <|
              (Nat.mul_le_mul_left _ <| (Nat.add_le_add_right (Nat.mul_le_mul_left d_u
                (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hdu_R 2)) 2))
                1).trans <| mul_pow_add_le (a := 2) (b := 1) (k := 2) hR6 (by omega)
                  (by simpa using hdu_R) (by omega) (by omega) (by norm_num)).trans_eq
                (pow_add R 11 5).symm
          · simpa using hC16 0)
        fun _ => by simpa only [awInputs_right] using hC16 _)).mono <| (Nat.sub_le _ _).trans <| by
      simpa using mul_pow_add_le (c := 1) (d := 1) (e := 0) (a := 16) (b := 27) (k := 4)
        hR6 (by omega)
        (((Nat.mul_le_mul_left 5 (nodeCount_awUniversalFormula_le d_u d_u hchar_aw d_u)).trans <|
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 4
            (Nat.pow_le_pow_left (by omega) 18))).trans <|
          (show 5 * (4 * (2 * R) ^ 18) = (5 * 4 * 2 ^ 18) * R ^ 18 by
            rw [mul_pow, ← mul_assoc, ← mul_assoc]).trans_le <|
            six_pow_mul_le (k := 9) hR6 (by norm_num))
        (by omega) (by omega) (by norm_num)
  · obtain ⟨β, hμ_prod⟩ := exists_fin_roots_of_monic_map (L := AlgebraicClosure F) hμ_mon
    rw [← totalDegree_map_of_injective (algebraMap F (AlgebraicClosure F)).injective,
      aw_prod_truncTotal_mvHenselRoot hμ_mon hμ_irr β hμ_prod]
    exact (MvPolynomial.totalDegree_finsetProd_le_card_mul (s := univ) fun _ _ =>
      Nat.lt_succ_iff.mp (MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero d))).trans_eq
      (by simp)

private theorem exists_monic_irred_factorization {F : Type*} [Field F]
    {p : Polynomial F} (hp_mon : p.Monic) :
    ∃ (r_fac : ℕ) (μ : Fin r_fac → Polynomial F),
      r_fac ≤ p.natDegree ∧ p = ∏ u : Fin r_fac, μ u ∧
      ∀ u : Fin r_fac, (μ u).Monic ∧ Irreducible (μ u) ∧ (μ u).natDegree ≤ p.natDegree := by
  classical
  set L_fac := (UniqueFactorizationMonoid.normalizedFactors p).toList
  have hμ (u : Fin L_fac.length) : (L_fac.get u).Monic ∧ Irreducible (L_fac.get u) :=
    have hmem := Multiset.mem_toList.mp (List.get_mem L_fac u)
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hmem
    ⟨(UniqueFactorizationMonoid.normalize_normalized_factor _ hmem) ▸
      Polynomial.monic_normalize hirr.ne_zero, hirr⟩
  have hprod_eq : p = ∏ u : Fin L_fac.length, L_fac.get u :=
    Polynomial.eq_of_monic_of_associated hp_mon
      (Polynomial.monic_prod_of_monic _ _ fun u _ => (hμ u).1)
      ((by
        have hfacs := UniqueFactorizationMonoid.prod_normalizedFactors hp_mon.ne_zero
        rwa [← Multiset.coe_toList (UniqueFactorizationMonoid.normalizedFactors p),
          Multiset.prod_coe, ← List.ofFn_get (UniqueFactorizationMonoid.normalizedFactors p).toList,
          Fin.prod_ofFn] at hfacs : Associated (∏ u : Fin L_fac.length, L_fac.get u) p).symm)
  exact ⟨L_fac.length, L_fac.get, (by simp : L_fac.length = ∑ _u : Fin L_fac.length, 1).trans_le <|
      (sum_le_sum fun u _ => (hμ u).2.natDegree_pos).trans_eq <|
        (Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ u).1).symm.trans
          (congrArg Polynomial.natDegree hprod_eq.symm),
    hprod_eq, fun u => ⟨(hμ u).1, (hμ u).2,
      hprod_eq.symm ▸ Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (mem_univ u))
        (hprod_eq ▸ hp_mon.ne_zero)⟩⟩

private theorem reconstruct_irred_from_mu_prod {F : Type u} [Field F]
    {n d r_fac : ℕ} {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    {h : MvPolynomial (Fin n) F} (hmd : h.totalDegree ≤ d)
    (hPh_mon : (lastVariableEquiv F n (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree =
      h.totalDegree)
    (hspec_sep : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Separable)
    {μ : Fin r_fac → Polynomial F}
    (hspec_prod : specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) = ∏ u : Fin r_fac, μ u)
    (hμ_mon : ∀ u : Fin r_fac, (μ u).Monic)
    {Φ_u : Fin r_fac → MvPolynomial (Fin n) F}
    (hΦu_spec : ∀ (u : Fin r_fac) (L : Type u) [Field L] [Algebra F L]
      (β : Fin (μ u).natDegree → L),
      (μ u).map (algebraMap F L) =
        ∏ i : Fin (μ u).natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) (Φ_u u) =
        ∏ i : Fin (μ u).natDegree, MvPowerSeries.truncTotal (d + 1)
          (mvHenselRoot (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) (β i))) :
    (MvPolynomial.shift (-b))
      (MvPolynomial.C ((-1 : F) ^ h.totalDegree * c_m) *
        truncateTotalDegree d (∏ u : Fin r_fac, Φ_u u)) = h := by
  classical
  set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  simpa only [inv_one, mul_one] using shift_neg_truncateTotalDegree_of_map_eq_prod_mvHenselRoot
    (L := L) hmd hc_m one_ne_zero hPh_mon hspec_sep hspec_deg (by
      choose β_u hβ_u using fun u => exists_fin_roots_of_monic_map (L := L) (hμ_mon u)
      have hroots_eq : ((specZeroPoly P_h).map ι).roots =
          ∑ u : Fin r_fac, ∑ i : Fin (μ u).natDegree, ({β_u u i} : Multiset L) := by
        rw [show (specZeroPoly P_h).map ι = ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
            ((Polynomial.X : Polynomial L) - Polynomial.C (β_u u i)) from
            (hspec_prod ▸ Polynomial.map_prod _ _ _).trans (prod_congr rfl fun u _ => hβ_u u),
          Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ =>
            Polynomial.X_sub_C_ne_zero _)]
        exact sum_congr rfl fun u _ => (Polynomial.roots_prod _ _
          (prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)).trans
          (sum_congr rfl fun i _ => Polynomial.roots_X_sub_C _)
      rw [map_one, map_one, one_mul, map_prod,
        prod_congr rfl fun u _ => hΦu_spec u L (β_u u) (hβ_u u)]
      symm
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hspec_sep.map)]
      change (Multiset.mapAddMonoidHom _ ((specZeroPoly P_h).map ι).roots).prod = _
      rw [hroots_eq, map_sum, Multiset.prod_sum]
      exact prod_congr rfl fun u _ => by simp [map_sum, Multiset.prod_sum, P_h])

private theorem border_approx_irred_factor {F : Type u} [Field F] [CharZero F]
    {n s d : ℕ} {c_fin : Circuit (arithSignature F) n 1}
    {h : MvPolynomial (Fin n) F} (hs_fin : n + c_fin.size ≤ s)
    (hf_fin0 : c_fin.polynomial 0 ≠ 0)
    (hh_irr : Irreducible h) (hmd : h.totalDegree ≤ d)
    (hh_dvd_f : h ∣ c_fin.polynomial 0) :
    ApproximatedWithin h ((s + d + 6) ^ 76) := by
  classical
  have _ : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  have hm1 : 1 ≤ h.totalDegree := Nat.pos_of_ne_zero <|
    (isUnit_iff_totalDegree_eq_zero_of_ne_zero hh_irr.ne_zero).not.mp hh_irr.not_isUnit
  generalize hR_eq : s + d + 6 = R
  have hR6 : 6 ≤ R := by omega
  obtain ⟨e, q, he1, -, -, hndvd, hf_fac⟩ :=
    exists_pow_mul_not_dvd_of_irreducible hh_irr hf_fin0 hh_dvd_f
  obtain ⟨a, b, c_m, _, hc_m, hPh_mon, _, _, hspec_mon, hspec_deg, hspec_sep, _, hcop⟩ :=
    exists_valid_preproc_infinite hh_irr hndvd
      (exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun _ hk1 _ => Nat.cast_ne_zero.mpr (by omega))
  set P_h := C c_m⁻¹ * preprocPoly a b h
  set P_q := C (c_m ^ e) * preprocPoly a b q
  have hP_fac : preprocPoly a b (c_fin.polynomial 0) = P_h ^ e * P_q := by
    dsimp only [P_h, P_q]
    rw [hf_fac, map_mul, map_pow, mul_pow, ← C_pow, ← mul_assoc, mul_right_comm (C (c_m⁻¹ ^ e)),
      ← C_mul, ← mul_pow, inv_mul_cancel₀ hc_m, one_pow, map_one, one_mul]
  have hcop_Pq : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) :=
    (show specZeroPoly P_q = Polynomial.C (c_m ^ e) * specZeroPoly (preprocPoly a b q) by
      simp [P_q, specZeroPoly]) ▸ (isCoprime_mul_unit_left_right
        (Polynomial.isUnit_C.mpr (pow_ne_zero e hc_m).isUnit) _ _).mpr hcop
  obtain ⟨hPf_cw, hdPf_cw⟩ := computedWithin_preproc_and_deriv a b c_fin hs_fin
  obtain ⟨r_fac, μ, hr_le, hspec_prod, hμ_props⟩ := exists_monic_irred_factorization hspec_mon
  choose Q_u Φ_u hQu_approx hQu_cw hΦu_deg hΦu_spec using fun u : Fin r_fac =>
    border_approx_irred_factor_of_mu he1 hP_fac hspec_sep hcop_Pq hPf_cw hdPf_cw (hμ_props u).1
      (hμ_props u).2.1 (hspec_prod ▸ Finset.dvd_prod_of_mem μ (mem_univ u))
      ((hspec_deg ▸ (hμ_props u).2.2).trans hmd)
  have hQall_cw : ComputedWithin (∏ u : Fin r_fac, Q_u u) (R ^ 49) :=
    (ComputedWithin.prod univ fun u _ => hR_eq ▸ hQu_cw u).mono <| by
      rw [card_univ, Fintype.card_fin]
      simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 1) (a := 47) (b := 1)
        (k := 1) hR6 (by omega) ((by omega : r_fac ≤ R).trans_eq (pow_one R).symm) (by omega)
        (by omega) (by norm_num)
  have hΦall_deg : (∏ u : Fin r_fac, Φ_u u).totalDegree ≤ d ^ 2 :=
    ((MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (sum_le_sum fun u _ => hΦu_deg u).trans_eq <| by
        rw [← Finset.sum_mul, ← Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_props u).1,
          ← hspec_prod, hspec_deg]).trans (sq d ▸ Nat.mul_le_mul_right d hmd)
  let nodes_tr : Fin (d ^ 2 + 1) ↪ F :=
    ⟨(·.val), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  refine (ApproximatedWithin.of_isAffineProjection
    ⟨C (HahnSeries.C ((-1 : F) ^ h.totalDegree * c_m)) * ∑ k : Fin (d ^ 2 + 1),
        C (HahnSeries.C (∑ r ∈ range (d + 1), (Lagrange.basis univ nodes_tr k).coeff r)) *
          aeval (fun i : Fin n => C (HahnSeries.C (nodes_tr k)) * X i) (∏ u, Q_u u),
      (approximates_C_scalar _).mul (by
        have htr_eq := subsetLowPart_eq_sum_lagrange_scale nodes_tr univ (fun s hs =>
          (subsetDegree_univ s).trans_le ((le_totalDegree hs).trans hΦall_deg)) d
        simp only [subsetLowPart_univ, mem_univ, ↓reduceIte] at htr_eq
        exact htr_eq.symm ▸ Approximates.sum univ fun k _ => (approximates_C_scalar _).mul <|
          (Approximates.prod univ fun u _ => hQu_approx u).aeval fun i =>
            (approximates_C_scalar _).mul <| by
              simpa only [MvPolynomial.map_X] using
                approximates_map_C (X i : MvPolynomial (Fin n) F)),
      ((computedWithin_C _).mul ((ComputedWithin.sum univ fun k _ => ((computedWithin_C _).mul
        (ComputedWithin.of_isAffineProjection hQall_cw
          ⟨_, fun i => Or.inr ⟨i, (HahnSeries.C (nodes_tr k) : F⸨X⸩), 0, by simp⟩, rfl⟩)).mono
        (by omega : 1 + 5 * R ^ 49 + 1 ≤ 5 * R ^ 49 + 2)).mono <| by
        rw [card_univ, Fintype.card_fin]
        exact mul_pow_add_le (c := 5) (d := 3) (e := 1) (a := 49) (b := 2) (k := 2) hR6 (by omega)
          ((Nat.add_le_add_left (by omega : 1 ≤ 2 * d + 1) (d ^ 2)).trans
            ((show d ^ 2 + (2 * d + 1) = (d + 1) ^ 2 by ring) ▸ Nat.pow_le_pow_left (by omega) 2))
          (by omega) (by omega) (by norm_num))).mono <|
        (by
          have := (by omega : 2 ≤ R).trans (Nat.le_self_pow (n := 53) (by decide) R)
          omega : 1 + R ^ 53 + 1 ≤ 2 * R ^ 53).trans (six_pow_mul_le (k := 1) hR6 (by norm_num))⟩
    ⟨fun i => X i + C (-b i), fun i => Or.inr ⟨i, 1, -b i, by simp⟩,
      reconstruct_irred_from_mu_prod hc_m hmd hPh_mon hspec_deg hspec_sep hspec_prod
        (fun u => (hμ_props u).1) hΦu_spec⟩).mono
    ((six_pow_mul_le (k := 1) hR6 (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 55 ≤ 76)))

/-- **Exact-to-border polynomial factorization bound in characteristic zero.**
If `f ≠ 0` is computed within `s` arithmetic circuit nodes over a characteristic-zero field `F`
(with arbitrarily high degree) and `g ∣ f` has `g.totalDegree ≤ d`, then `g` is approximated within
`borderFactorCost s d = (s + d + 6) ^ 80` nodes in border complexity (`ApproximatedWithin`) over
`F`. -/
theorem approximatedWithin_of_dvd {F : Type u} [Field F] [CharZero F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ApproximatedWithin g (borderFactorCost s d) := by
  classical
  obtain ⟨n, x, c_fin, g_fin, hs_fin, -, hren_g, hf_fin0, hdvd_fin, hg_fin_deg⟩ :=
    exists_active_fin_factor hf0 hd hdvd hf
  have hg_fin0 : g_fin ≠ 0 := fun h0 => hf_fin0 (zero_dvd_iff.mp (h0 ▸ hdvd_fin))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg_fin0
  have hk_d : k_irr ≤ d := hk_le.trans hg_fin_deg
  choose Q_j hQj_approx hQj_cw using fun j : Fin k_irr =>
    border_approx_irred_factor hs_fin hf_fin0 (hhs j).1
      ((MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hhs j).2.2 hg_fin0).trans hg_fin_deg)
      ((hhs j).2.2.trans hdvd_fin)
  exact ⟨MvPolynomial.rename x (C (HahnSeries.C c_g) * ∏ j : Fin k_irr, Q_j j), by
      rw [← hren_g, MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]
      exact (hg_eq ▸ (approximates_C_scalar c_g).mul (Approximates.prod univ fun j _ =>
        hQj_approx j)).aeval fun i => by
          simpa only [Function.comp_apply, MvPolynomial.map_X] using
            approximates_map_C (X (x i) : MvPolynomial σ F),
    (by
      rw [borderFactorCost]
      generalize hR_eq : s + d + 6 = R
      refine ((computedWithin_C _).mul (ComputedWithin.prod univ fun j _ =>
        hR_eq ▸ hQj_cw j)).mono ?_
      rw [card_univ, Fintype.card_fin]
      exact (show 1 + (k_irr * (R ^ 76 + 1) + 1) + 1 = k_irr * (R ^ 76 + 1) + 3 by omega) ▸ by
        simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 3) (a := 76) (b := 1)
          (k := 3) (by omega) (by omega) ((by omega : k_irr ≤ R).trans_eq (pow_one R).symm)
          (by omega) (by omega) (by norm_num) :
      ComputedWithin (C (HahnSeries.C c_g) * ∏ j : Fin k_irr, Q_j j)
        (borderFactorCost s d)).rename x⟩

end BorderClosureMain

section SanityChecks

private lemma computedWithin_X0_sub_X1 :
    ComputedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 5 :=
  (show (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.X 0 + MvPolynomial.C (-1) * MvPolynomial.X 1 by
    simp only [map_neg, map_one, neg_one_mul, sub_eq_add_neg]).symm ▸
    ((computedWithin_X 0).add ((computedWithin_C (-1)).mul (computedWithin_X 1))).mono (by omega)

/-- Concrete ground witness: simple factor `g = X 0 - X 1` of `f = (X 0 - X 1) * (X 0 + X 1)` over
`ℚ`, where `f` is computed within `9` nodes. -/
private example :
    ApproximatedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (borderFactorCost 9 1) :=
  approximatedWithin_of_dvd
    (mul_ne_zero (fun h0 => by simpa using congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0)
      (fun h0 => by simpa using congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0))
    (by total_degree) (dvd_mul_right _ _)
    ((computedWithin_X0_sub_X1.mul ((computedWithin_X 0).add (computedWithin_X 1))).mono (by omega))

/-- Concrete multiplicity-`2` ground witness: repeated factor `g = X 0 - X 1` of
`f = (X 0 - X 1) ^ 2` over `ℚ`, where `f` is computed within `11` nodes. -/
private example :
    ApproximatedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (borderFactorCost 11 1) :=
  approximatedWithin_of_dvd
    (pow_ne_zero 2 fun h0 => by simpa using congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0)
    (by total_degree) (dvd_pow_self _ two_ne_zero)
    (sq (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ▸
      (computedWithin_X0_sub_X1.mul computedWithin_X0_sub_X1).mono (by omega))

end SanityChecks

end Cslib.Circuits.Arithmetic
