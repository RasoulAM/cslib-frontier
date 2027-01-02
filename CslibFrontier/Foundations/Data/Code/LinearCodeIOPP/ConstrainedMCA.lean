/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Field.ZMod

/-!
# Interleaved Johnson List Bound and Constrained Curve MCA

Proves the alphabet-independent interleaved Johnson list-size bound (Proposition 3) by reusing
`Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le`, and combines it with weighted curve MCA
(`weighted_mca_curve_linear`) to establish linearly constrained / out-of-domain curve mutual
correlated agreement (Theorem 4) for linear constraint maps `Φ : (ι → F) →ₗ[F] V`.

## Main results

* `Cslib.Code.LinearCodeIOPP.interleaved_johnson_list_bound`: alphabet-independent Johnson
  list-size bound `|T| ≤ johnsonListBound n d e` for interleaved linear codes.
* `Cslib.Code.LinearCodeIOPP.constrained_mca_curve_linear`: out-of-domain / linearly constrained
  degree-`r` curve mutual correlated agreement with additive exception overhead
  `r * johnsonListBound`.

## References

* [S. M. Johnson, *A new upper bound for error-correcting codes*][Johnson1962]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- A strict `(r + 2)`-th power proximity gap `(1 - e/n)^(r + 2) > 1 - d/n` implies the quadratic
Johnson gap `(1 - e/n)^2 > 1 - d/n`. -/
private lemma sq_gap_of_pow_gap {n d e r : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ (r + 2) - (1 - (d : ℝ) / n)) :
    0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1me_nn : 0 ≤ 1 - (e : ℝ) / n := by
    have : (e : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr he)
    linarith
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ (r + 2) ≤ (1 - (e : ℝ) / n) ^ 2 := by
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h1me_nn h1me_le1)
  linarith

/-- **Proposition 3 (Alphabet-Independent Interleaved Johnson List-Size Bound).**
For every linear code `C` with `d ≤ minDist C` and every `e ≤ n` strictly inside the Johnson
bound `(1 - e/n)^2 > 1 - d/n`, any finite family `T` of distinct `κ`-tuples of codewords in `C`
having correlated agreement within `e` of `u : κ → ι → F` has size at most
`johnsonListBound n d e`. -/
theorem interleaved_johnson_list_bound
    {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη₂ : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 2 - (1 - (d : ℝ) / Fintype.card ι))
    (u : κ → ι → F) (T : Finset (κ → ι → F))
    (hT : ∀ v ∈ T, IsCorrAgree C e u v) :
    (T.card : ℝ) ≤ johnsonListBound (Fintype.card ι) d e := by
  classical
  have _ := hd
  set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let agreeSet : (κ → ι → F) → Finset ι := fun v => Finset.univ.filter (fun i => ∀ j, u j i = v j i)
  have ha : ∀ v ∈ T, n - e ≤ (agreeSet v).card := by
    intro v hv
    have hcompl : (agreeSet v).card +
        (Finset.univ.filter (fun i : ι => ∃ j : κ, u j i ≠ v j i)).card = n := by
      convert card_disagree_add_agree u v
    have hdis : (Finset.univ.filter (fun i : ι => ∃ j : κ, u j i ≠ v j i)).card ≤ e := by
      convert (hT v hv).2
    omega
  have ht : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (agreeSet v ∩ agreeSet w).card ≤ n - d := by
    intro v hv w hw hvw
    have hex : ∃ j, v j ≠ w j := by
      by_contra hall
      push Not at hall
      exact hvw (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hd_le : d ≤ hammingDist (v j₀ - w j₀) 0 :=
      le_hammingDist_zero_of_le_minDist hmin (C.sub_mem ((hT v hv).1 j₀) ((hT w hw).1 j₀))
        (sub_ne_zero.mpr hj₀)
    have hsub : agreeSet v ∩ agreeSet w ⊆
        Finset.univ.filter (fun i : ι => (v j₀ - w j₀) i = (0 : ι → F) i) := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiv, hiw⟩
      have hv_eq := (Finset.mem_filter.mp hiv).2 j₀
      have hw_eq := (Finset.mem_filter.mp hiw).2 j₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Pi.sub_apply, Pi.zero_apply, ← hv_eq, ← hw_eq, sub_self]⟩
    have hcompl := card_filter_eq_add_hammingDist (v j₀ - w j₀) 0
    have hle := Finset.card_le_card hsub
    omega
  have hnat := card_mul_sub_le_of_le_card_of_card_inter_le T agreeSet ha ht
  have hgap_nat : n * (n - d) ≤ (n - e) ^ 2 := by
    have h1 : (n : ℝ) * ((n : ℝ) - (d : ℝ)) < ((n : ℝ) - (e : ℝ)) ^ 2 := by
      have hmul := mul_pos hη₂ (sq_pos_of_pos hn_pos)
      have hident : ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 =
          ((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    have h2 : ((n * (n - d) : ℕ) : ℝ) < (((n - e) ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hdn, Nat.cast_sub he]
      exact h1
    exact le_of_lt (Nat.cast_lt.mp h2)
  have hreal : (T.card : ℝ) * (((n - e : ℕ) : ℝ) ^ 2 - (n : ℝ) * ((n - d : ℕ) : ℝ)) ≤
      (n : ℝ) * ((n - e - (n - d) : ℕ) : ℝ) := by
    have hcast : ((T.card * ((n - e) ^ 2 - n * (n - d)) : ℕ) : ℝ) ≤
        ((n * ((n - e) - (n - d)) : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub hgap_nat, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul] at hcast
  have hmul_le : (T.card : ℝ) * (((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ))) ≤
      (n : ℝ) * (d : ℝ) := by
    rw [Nat.cast_sub he, Nat.cast_sub hdn] at hreal
    have hnd_le : (n : ℝ) * ((n - e - (n - d) : ℕ) : ℝ) ≤ (n : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n - e - (n - d) ≤ d)) hn_pos.le
    linarith
  unfold johnsonListBound
  rw [le_div_iff₀ hη₂]
  have hdiv : (T.card : ℝ) * ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 ≤
      ((d : ℝ) / n) * (n : ℝ) ^ 2 := by
    have hL : (T.card : ℝ) * ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 =
        (T.card : ℝ) * (((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ))) := by
      field_simp [hn_pos.ne']
    have hR : ((d : ℝ) / n) * (n : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hdiv (sq_pos_of_pos hn_pos)

/-- **Theorem 4 (Linearly Constrained / Out-of-Domain Curve Mutual Correlated Agreement).**
For any linear constraint map `Φ : (ι → F) →ₗ[F] V` and target tuple `y : Fin (r + 1) → V`,
under `(1 - e/n)^(r + 2) > 1 - d/n`, every finite set `S ⊆ F` of challenges `β` admitting
`c ∈ C` within `e` of `curveEval u β` with `Φ c = ∑ β^j • y j` that is unexplained by any
constrained correlated tuple `v` (`IsCorrAgree C e u v` and `∀ j, Φ (v j) = y j`) has cardinality
at most `curveMcaBound n d r 1 (n - e) + r * johnsonListBound n d e`. -/
theorem constrained_mca_curve_linear
    {F ι V : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [AddCommGroup V] [Module F V]
    {C : Submodule F (ι → F)} {d e r : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (Φ : (ι → F) →ₗ[F] V) (u : Fin (r + 1) → ι → F) (y : Fin (r + 1) → V)
    (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      Φ c = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j ∧
      ∀ v : Fin (r + 1) → ι → F, IsCorrAgree C e u v → (∀ j, Φ (v j) = y j) →
        c ≠ curveEval v β) :
    (S.card : ℝ) ≤
      curveMcaBound (Fintype.card ι) d r 1 (Fintype.card ι - e) +
        (r : ℝ) * johnsonListBound (Fintype.card ι) d e := by
  classical
  let S_exp := S.filter (fun β => ∃ v : Fin (r + 1) → ι → F,
    IsCorrAgree C e u v ∧ (∃ j, Φ (v j) ≠ y j) ∧
      Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)
  let S_unexp := S \ S_exp
  have hS_split : S.card = S_unexp.card + S_exp.card := by
    have hsub : S_exp ⊆ S := Finset.filter_subset _ _
    have hle : S_exp.card ≤ S.card := Finset.card_le_card hsub
    have hsd : S_unexp.card = S.card - S_exp.card := Finset.card_sdiff_of_subset hsub
    omega
  have hUnexp_le : (S_unexp.card : ℝ) ≤
      curveMcaBound (Fintype.card ι) d r 1 (Fintype.card ι - e) := by
    have hη' : 0 < (((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι)) ^ (r + 2) -
        (1 - (d : ℝ) / Fintype.card ι) := by
      rw [unitWeight_gap_eq hn he]
      exact hη
    refine weighted_mca_curve_linear hn hd hdn hr one_pos (by omega) hmin
      (fun _ => 1) (fun _ => le_rfl) hη' u S_unexp (fun β hβ => ?_)
    obtain ⟨hβS, hβnot⟩ := Finset.mem_sdiff.mp hβ
    rcases hS β hβS with ⟨c, hcC, hdist, hΦc, hunexp⟩
    refine ⟨c, hcC, ?_, fun v hv hceq => ?_⟩
    · have hcompl := wtAgree_one_add_hammingDist (curveEval u β) c
      omega
    · have hcorr := isCorrAgree_of_wt_one he hv
      by_cases hall : ∀ j, Φ (v j) = y j
      · exact hunexp v hcorr hall hceq
      · push Not at hall
        exact hβnot (Finset.mem_filter.mpr ⟨hβS, v, hcorr, hall, hceq ▸ hΦc⟩)
  choose v_wit hv_corr hv_ne hv_Φ using fun β (hβ : β ∈ S_exp) => (Finset.mem_filter.mp hβ).2
  let T : Finset (Fin (r + 1) → ι → F) := S_exp.attach.image (fun p => v_wit p.val p.property)
  have hT_corr : ∀ v ∈ T, IsCorrAgree C e u v := fun v hv =>
    let ⟨⟨β, hβ⟩, _, heq⟩ := Finset.mem_image.mp hv
    heq ▸ hv_corr β hβ
  have hfiber_le : ∀ v ∈ T,
      (S_exp.filter (fun β =>
        Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)).card ≤ r := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β₀, hβ₀⟩, _, rfl⟩
    rcases hv_ne β₀ hβ₀ with ⟨j₀, hj₀⟩
    let b := Module.Basis.ofVectorSpace F V
    have hex_idx : ∃ idx, b.repr (Φ (v_wit β₀ hβ₀ j₀) - y j₀) idx ≠ 0 := by
      by_contra h
      push Not at h
      exact sub_ne_zero.mpr hj₀ (b.repr.injective (by simpa only [map_zero] using Finsupp.ext h))
    rcases hex_idx with ⟨idx, hidx⟩
    let ψ : V →ₗ[F] F := b.coord idx
    let uψ : Fin (r + 1) → Unit → F := fun j _ => ψ (Φ (v_wit β₀ hβ₀ j))
    let vψ : Fin (r + 1) → Unit → F := fun j _ => ψ (y j)
    have hneψ : ∃ j, uψ j () ≠ vψ j () :=
      ⟨j₀, fun heq => hidx ((map_sub ψ _ _).trans (sub_eq_zero.mpr heq))⟩
    have hsub : S_exp.filter
        (fun β => Φ (curveEval (v_wit β₀ hβ₀) β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j) ⊆
        S_exp.filter (fun β => curveEval uψ β () = curveEval vψ β ()) := by
      intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβS, hβeq⟩
      refine Finset.mem_filter.mpr ⟨hβS, ?_⟩
      have hcv : curveEval (v_wit β₀ hβ₀) β = ∑ j : Fin (r + 1), β ^ (j : ℕ) • v_wit β₀ hβ₀ j := by
        ext i
        simp only [curveEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hL : ψ (Φ (curveEval (v_wit β₀ hβ₀) β)) = curveEval uψ β () := by
        rw [hcv, map_sum, map_sum]
        exact Finset.sum_congr rfl (fun _ _ => by rw [map_smul, map_smul, smul_eq_mul])
      have hR : ψ (∑ j : Fin (r + 1), β ^ (j : ℕ) • y j) = curveEval vψ β () := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun _ _ => by rw [map_smul, smul_eq_mul])
      rw [← hL, ← hR, hβeq]
    exact (Finset.card_le_card hsub).trans (card_agree_at_disagree_coord_le uψ vψ () hneψ S_exp)
  have hS_exp_le : S_exp.card ≤ T.card * r :=
    Finset.card_le_card_mul_of_forall_exists
      (fun v => S_exp.filter (fun β => Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j))
      (fun β hβ => ⟨v_wit β hβ,
        Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨hβ, hv_Φ β hβ⟩⟩)
      hfiber_le
  have hT_le := interleaved_johnson_list_bound hn hd hdn he hmin (sq_gap_of_pow_gap hn he hη)
    u T hT_corr
  have hS_exp_real : (S_exp.card : ℝ) ≤ (r : ℝ) * johnsonListBound (Fintype.card ι) d e := by
    have hnat : (S_exp.card : ℝ) ≤ (T.card : ℝ) * (r : ℝ) := by exact_mod_cast hS_exp_le
    rw [mul_comm] at hnat
    exact hnat.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg r))
  have hS_real : (S.card : ℝ) = (S_unexp.card : ℝ) + (S_exp.card : ℝ) := by exact_mod_cast hS_split
  linarith

/-! ### Non-Vacuity & Negative Control Witnesses -/

section Witnesses

open Finset Polynomial

private def pts9 : Fin 9 → ZMod 11 := fun i => (i.val : ZMod 11)

private theorem pts9_inj : Function.Injective pts9 := by decide

private def phi0 : (Fin 9 → ZMod 11) →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.proj (0 : Fin 9)

private def uMca : Fin 2 → Fin 9 → ZMod 11 :=
  ![![0, 1, 2, 3, 4, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 0, 0]]

private def c1Mca : Fin 9 → ZMod 11 := fun i => pts9 i

private theorem c1Mca_mem_rs :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    c1Mca ∈ reedSolomon pts9 2 := by
  intro _
  have h := eval_mem_reedSolomon pts9 (p := (X : (ZMod 11)[X])) (k := 2)
    (degree_X.trans_lt (by decide))
  change (fun i => pts9 i) ∈ reedSolomon pts9 2
  simpa only [eval_X] using h

private theorem c1Mca_unexplained :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∀ v : Fin 2 → Fin 9 → ZMod 11,
      IsCorrAgree (reedSolomon pts9 2) 4 uMca v → (∀ j, phi0 (v j) = 0) →
        c1Mca ≠ curveEval v 0 := by
  intro _ v hv _ hce
  have hv0 : v 0 = c1Mca := funext fun i => by
    simpa [curveEval, Fin.sum_univ_two] using congrFun hce.symm i
  have hdis_sub : ({5, 6, 7, 8} : Finset (Fin 9)) ⊆
      univ.filter (fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i) := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ⟨0, ?_⟩⟩
    rw [hv0]
    revert hi
    fin_cases i <;> decide
  have hcard4 : ({5, 6, 7, 8} : Finset (Fin 9)).card = 4 := by decide
  have hv2 : (univ.filter fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i).card ≤ 4 := by
    convert hv.2
  have hdis_eq : univ.filter (fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i) =
      ({5, 6, 7, 8} : Finset (Fin 9)) :=
    (Finset.eq_of_subset_of_card_le hdis_sub (hv2.trans hcard4.symm.le)).symm
  have hag : ∀ i ∈ ({0, 1, 2} : Finset (Fin 9)), uMca 1 i = v 1 i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ ({5, 6, 7, 8} : Finset (Fin 9)) :=
      hdis_eq ▸ mem_filter.2 ⟨mem_univ _, ⟨1, hne⟩⟩
    revert hi hmem
    fin_cases i <;> decide
  obtain ⟨P, hPdeg, hPeq⟩ := mem_reedSolomon.1 (hv.1 1)
  have hP0 : P.eval (0 : ZMod 11) = 0 := by
    have := hag 0 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 0).trans this.symm
  have hP1 : P.eval (1 : ZMod 11) = 1 := by
    have := hag 1 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 1).trans this.symm
  have hP2 : P.eval (2 : ZMod 11) = 1 := by
    have := hag 2 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 2).trans this.symm
  have hP_lin : P = C (P.coeff 0) + C (P.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      simp [coeff_eq_zero_of_degree_lt (hPdeg.trans_le (by exact_mod_cast (by omega : 2 ≤ k + 2)))]
  rw [hP_lin] at hP0 hP1 hP2
  have hc0 : P.coeff 0 = 0 := by simpa using hP0
  have hc1 : P.coeff 1 = 1 := by simpa [hc0] using hP1
  have h2eq : (2 : ZMod 11) = 1 := by simpa [hc0, hc1] using hP2
  exact absurd (congrArg ZMod.val h2eq) (by decide)

-- True MCA positive witness: `v = ![0, 0]` is a valid constrained correlated tuple, yet `c1Mca` is
-- a second close constrained codeword unexplained at `β = 0`, and `constrained_mca_curve_linear`
-- bounds `{0}` directly.
private example :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (∃ v : Fin 2 → Fin 9 → ZMod 11,
      IsCorrAgree (reedSolomon pts9 2) 4 uMca v ∧ ∀ j, phi0 (v j) = 0) ∧
    ((({0} : Finset (ZMod 11)).card : ℝ) ≤
      curveMcaBound (Fintype.card (Fin 9)) 8 1 1 (Fintype.card (Fin 9) - 4) +
        (1 : ℝ) * johnsonListBound (Fintype.card (Fin 9)) 8 4) := by
  have hcard : (univ.filter fun i : Fin 9 =>
      ∃ j : Fin 2, uMca j i ≠ (![0, 0] : Fin 2 → Fin 9 → ZMod 11) j i).card ≤ 4 := by
    decide
  intro _
  have hcorr0 : IsCorrAgree (reedSolomon pts9 2) 4 uMca ![0, 0] := by
    refine ⟨fun j => by fin_cases j <;> exact Submodule.zero_mem _, ?_⟩
    convert hcard
  refine ⟨⟨![0, 0], hcorr0, fun j => by fin_cases j <;> rfl⟩, ?_⟩
  have hmin : ((8 : ℕ) : ℕ∞) ≤ minDist (reedSolomon pts9 2 : Set (Fin 9 → ZMod 11)) := by
    rw [minDist_reedSolomon pts9_inj (by decide) (by decide)]
    decide
  have hη : 0 < (1 - (4 : ℝ) / Fintype.card (Fin 9)) ^ (1 + 2) -
      (1 - (8 : ℝ) / Fintype.card (Fin 9)) := by
    rw [Fintype.card_fin]
    norm_num
  have hbound := constrained_mca_curve_linear (F := ZMod 11) (ι := Fin 9) (V := ZMod 11)
    (C := reedSolomon pts9 2) (d := 8) (e := 4) (r := 1)
    (by decide) (by decide) (by decide) le_rfl (by decide) hmin hη phi0 uMca (fun _ => 0) {0}
    (fun β hβ => by
      have hβ0 : β = 0 := Finset.mem_singleton.1 hβ
      subst hβ0
      refine ⟨c1Mca, c1Mca_mem_rs, ?_, by simp [phi0, c1Mca, pts9], c1Mca_unexplained⟩
      have hdist : hammingDist (curveEval uMca 0) c1Mca = 4 := by
        have heval : curveEval uMca 0 = uMca 0 := funext fun i => by
          simp [curveEval, Fin.sum_univ_two]
        rw [heval]
        decide
      omega)
  simpa only [Nat.cast_one] using hbound

-- Failing-constraint negative control: `cBad = 1` is an exact codeword of `reedSolomon pts9 2`
-- violating `phi0 cBad = 0`, and no codeword satisfying `phi0 c = 0` lies within distance `4` of
-- `1`.
private example :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let cBad : Fin 9 → ZMod 11 := fun _ => 1
    cBad ∈ reedSolomon pts9 2 ∧
    phi0 cBad ≠ 0 ∧
    ∀ c ∈ reedSolomon pts9 2, phi0 c = 0 → 4 < hammingDist cBad c := by
  intro _ cBad
  have hmem : cBad ∈ reedSolomon pts9 2 := by
    have h := eval_mem_reedSolomon pts9 (p := (1 : (ZMod 11)[X])) (k := 2)
      (degree_one.trans_lt (by decide))
    simpa only [eval_one] using h
  refine ⟨hmem, by decide, fun c hc hphi => ?_⟩
  obtain ⟨P, hPdeg, rfl⟩ := mem_reedSolomon.1 hc
  have hP0 : P.eval (0 : ZMod 11) = 0 := by simpa [phi0, pts9] using hphi
  have hdiff_ne : P - 1 ≠ 0 := fun h0 => by
    have h1 := congrArg (eval (0 : ZMod 11)) h0
    simp [hP0] at h1
  have hdeg_le : (P - 1).natDegree ≤ 1 := by
    have hlt : (P - 1).degree < (2 : ℕ) :=
      (degree_sub_le P 1).trans_lt (max_lt hPdeg (degree_one.trans_lt (by decide)))
    exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hdiff_ne).2 hlt)
  have hagree_le : (univ.filter fun i : Fin 9 => P.eval (pts9 i) = 1).card ≤ 1 :=
    (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hdiff_ne pts9_inj.injOn fun i hi => by
      simp [(mem_filter.1 hi).2]).trans hdeg_le
  have hsum := card_filter_eq_add_hammingDist cBad (fun i => P.eval (pts9 i))
  have hfilt : (univ.filter fun i : Fin 9 => cBad i = P.eval (pts9 i)) =
      univ.filter fun i : Fin 9 => P.eval (pts9 i) = 1 := by
    ext i
    simp [cBad, eq_comm]
  rw [hfilt, Fintype.card_fin] at hsum
  omega

end Witnesses

end Cslib.Code.LinearCodeIOPP
