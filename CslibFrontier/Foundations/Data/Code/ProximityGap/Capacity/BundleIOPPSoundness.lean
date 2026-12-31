/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GeneralizedSingleton
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity
import CslibFrontier.Tactic.NatDegree

/-!
# Capacity-Regime Soundness Building Blocks and Bad-Challenge Bounds for FRI, STIR, and WHIR

Algebraic pullback, bad-challenge density, query consistency-tree, out-of-domain unique
list-collapse, multipoint quotient, degree correction, and WHIR monomial multilinear constraint
bounds for capacity-regime Folded Reed-Solomon IOPPs, building directly on
`CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity`,
`CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GeneralizedSingleton`, and
`CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding`
[BenSassonBentovHoreshRiabzev2018], [BenSassonChiesaSpooner2016],
[BenSassonCarmonIshaiKoppartySaraf2020], [ArnonChiesaFenziYogev2025].

This module provides algebraic step lemmas, bad-challenge density bounds, and query-tree bounds
rather than a complete compiled IOPP protocol specification or state-restoration theorem.

## Main definitions

* `Cslib.Code.Capacity.bundleLift`: `m`-ary polynomial lift
  `∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)`.
* `Cslib.Code.Capacity.frsMutualErrorNum`: per-round Folded Reed-Solomon mutual-bijection error
  numerator combining `min (errIKS ...) (errPts ...)` with the generalized-Singleton collision and
  agreement-preservation terms.
* `Cslib.Code.Capacity.friTreeWeight`: inductive fold-consistency weight `μ^{(r)}` along an
  `r`-round `m`-ary FRI transcript.
* `Cslib.Code.Capacity.whirEval`, `Cslib.Code.Capacity.whirEvalLinear`: WHIR monomial multilinear
  evaluation functional `f̂(w) = ∑_b f_{∑_j b_j 2^j} ∏_{b_j = true} w_j` on univariate polynomials
  `F[X]`.

## Main results

* `Cslib.Code.Capacity.bundleLift_mem_degreeLT`,
  `Cslib.Code.Capacity.bundleFRI_pullback_weightedAgree`: `m`-ary bundle-preserving FRI degree
  preservation and exact weight-averaging pullback.
* `Cslib.Code.Capacity.bundleFRI_commit_rbr_badSet_le`,
  `Cslib.Code.Capacity.bundleFRI_multiRound_commit_rbr_sum_le`: single-round and `R`-round
  capacity-regime Folded Reed-Solomon commit bad-challenge bounds composing
  `frs_mutual_list_bijection` and `frs_canonical_list_card_bound` with adversarial-oracle
  consistency masking.
* `Cslib.Code.Capacity.friTreeWeight_avg_eq_pass_fraction`,
  `Cslib.Code.Capacity.bundleFRI_final_query_soundness`: exact query consistency-tree probability
  identity and multi-query acceptance bound for an `R`-round `FRSParams` folding transcript
  enforcing the final-round codeword check `g_final ∈ foldedRS`.
* `Cslib.Code.Capacity.stir_ood_unique_collapse_bound`,
  `Cslib.Code.Capacity.stir_quotient_pullback`, `Cslib.Code.Capacity.stir_shift_query_bound`,
  `Cslib.Code.Capacity.stir_degree_correction_pullback`: algebraic building blocks for the four
  STIR iteration stages (capacity list-size OOD collapse, multipoint quotient pullback, shift query
  cardinality bound, and degree-correction correlated-agreement pullback).
* `Cslib.Code.Capacity.whirEval_fold_decomp`,
  `Cslib.Code.Capacity.whirEval_pow_two_eq_eval`,
  `Cslib.Code.Capacity.whir_constraint_badSet_card_le`,
  `Cslib.Code.Capacity.whir_constrained_sumcheck_badSet_le`: WHIR monomial multilinear evaluation
  bridge `f̂(ζ, ζ^2, ..., ζ^{2^{d-1}}) = f(ζ)`, exact monomial fold decomposition, and
  `p`-independent multi-constraint bad-challenge bound composing `frs_mutual_list_bijection`,
  `frs_canonical_list_card_bound`, and `whir_constraint_badSet_card_le`.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, A. Chiesa, N. Spooner,
  *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025 / ePrint 2024/1586, locator not
  verified).
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Polynomial Finset Cslib.Code Cslib.Code.FoldedRSProximityGaps

/-! ### Section 1: Bundle-Preserving `m`-ary FRI Pullback, Commit Bad-Sets, and Query Soundness -/

section BundleFRI

variable {F : Type*} [Field F]

/-- `m`-ary polynomial lift `v ↦ ∑ c : Fin m, X ^ c * (v c)(X ^ m)`. -/
noncomputable def bundleLift (m : ℕ) (v : Fin m → F[X]) : F[X] :=
  ∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)

/-- Evaluation of `bundleLift m v` at `x` with `x ^ m = y`. -/
theorem bundleLift_eval {m : ℕ} (v : Fin m → F[X]) {x y : F} (hxy : x ^ m = y) :
    (bundleLift m v).eval x = ∑ c : Fin m, x ^ c.val * (v c).eval y := by
  simp only [bundleLift, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, hxy]

/-- `bundleLift m` maps tuples in `(degreeLT F k₁)^m` into `degreeLT F (m * k₁)`. -/
theorem bundleLift_mem_degreeLT {m k₁ : ℕ} (v : Fin m → F[X])
    (hv : ∀ c : Fin m, v c ∈ Polynomial.degreeLT F k₁) :
    bundleLift m v ∈ Polynomial.degreeLT F (m * k₁) := by
  refine Submodule.sum_mem _ fun c _ => Polynomial.mem_degreeLT.2 ?_
  rcases eq_or_ne (v c) 0 with h0 | h0
  · simp only [h0, Polynomial.zero_comp, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hvc_lt : (v c).natDegree < k₁ :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 (hv c))
    have hmul : (X ^ c.val * (v c).comp (X ^ m)).natDegree ≤ c.val + (v c).natDegree * m :=
      Polynomial.natDegree_mul_le.trans <| by
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have : (v c).natDegree * m + m ≤ m * k₁ := by nlinarith
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.2 (by omega : (X ^ c.val * (v c).comp (X ^ m)).natDegree < m * k₁))

/-- **Exact Weight-Averaging Pullback Identity:**
for arity `m = p + 1`, if `f_c` is the local `m`-ary bundle decomposition of oracle `g` along an
injective sibling map `sib : P₁.D × Fin (p + 1) → P₀.D` with `(γ₀^j * sib u c)^(p+1) = γ₁^j * u`,
then any tuple `v` lifts to `bundleLift (p + 1) v` whose `μ₀`-weight of agreement with `g` is at
least `(p + 1)` times the averaged `μ₁`-weight of `corrAgreeSet P₁ f_c v`. -/
theorem bundleFRI_pullback_weightedAgree [DecidableEq F] {p : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀ : ∀ α, 0 ≤ μ₀ α)
    (v : Fin (p + 1) → F[X]) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
    ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u ≤
      ∑ α ∈ frsAgreeSet P₀ g (bundleLift (p + 1) v), μ₀ α := by
  intro μ₁
  let img : Finset P₀.D := (corrAgreeSet P₁ f_c v ×ˢ (univ : Finset (Fin (p + 1)))).image
    fun q => sib q.1 q.2
  have himg_sub : img ⊆ frsAgreeSet P₀ g (bundleLift (p + 1) v) := fun α hα => by
    obtain ⟨⟨u, c⟩, huc, rfl⟩ := mem_image.1 hα
    refine mem_filter.2 ⟨mem_univ _, funext fun j₀ => ?_⟩
    have hdec := hdecomp u c (j₀.cast hs)
    rw [show (j₀.cast hs).cast hs.symm = j₀ from Fin.ext rfl] at hdec
    rw [frsEval, show j₀.val = (j₀.cast hs).val from rfl,
      bundleLift_eval v (hsib_pow u c (j₀.cast hs)), hdec]
    exact Finset.sum_congr rfl fun c' _ => by
      rw [← congrFun ((mem_filter.1 (mem_product.1 huc).1).2 c') (j₀.cast hs), frsEval]
  have hmul : ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u = ∑ α ∈ img, μ₀ α := by
    rw [Finset.sum_image (fun _ _ _ _ h => hsib_inj h), Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ (by positivity)
  exact hmul ▸ Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun α _ _ => hμ₀ α

omit [Field F] in
/-- Averaging weights bounded by `1` across `m` siblings remains bounded by `1`. -/
private theorem avg_sib_le_one {α β : Type*} {m : ℕ}
    (sib : α → Fin m → β) {μ : β → ℝ} (hμ : ∀ b, μ b ≤ 1) (u : α) :
    (∑ c : Fin m, μ (sib u c)) / (m : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.2 hm)]
    exact (Finset.sum_le_sum fun _ _ => hμ _).trans (by simp)

/-- Consistency masking against an arbitrary adversarial oracle `g₁` cannot increase weighted
agreement beyond the honest folded target `folded`. -/
private theorem frsWeightedAgr_masked_le [DecidableEq F] (P₁ : FRSParams F)
    (g₁ folded : P₁.D → Fin P₁.s → F) {μ : P₁.D → ℝ} (hμ : ∀ u, 0 ≤ μ u) (w : F[X]) :
    frsWeightedAgr P₁ (fun u => if g₁ u = folded u then μ u else 0) g₁ w ≤
      frsWeightedAgr P₁ μ folded w := by
  rw [frsWeightedAgr, frsWeightedAgr, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hμ u)
  obtain ⟨hu_agr, hmatch⟩ := mem_filter.1 hu
  exact mem_filter.2 ⟨mem_univ u, (mem_filter.1 hu_agr).2.trans hmatch⟩

/-- Explicit per-round capacity-regime Folded Reed-Solomon mutual-bijection error numerator
combining `min (errIKS ...) (errPts ...)` with the collision and agreement-preservation terms
evaluated at the generalized-Singleton canonical list-size bound. -/
noncomputable def frsMutualErrorNum (n k s r t Δ m : ℕ) : ℝ :=
  let L : ℕ := ⌊((n : ℝ) - MStar k s (gwDMax k r)) / ((t : ℝ) - MStar k s (gwDMax k r))⌋₊
  min (errIKS n k s r t Δ m) (errPts n k s r t Δ) +
    (Δ * (L.choose 2 + L * (n - t)) : ℝ)

/-- Shared bridge combining `frs_canonical_list_card_bound` and `frs_mutual_list_bijection` into
a canonical finset `Lfin` bounded by the generalized-Singleton floor `L_bound` and a bad-challenge
set `B ⊆ Fintype.piFinset A` with explicit `frsMutualErrorNum / qA` density bound. -/
private theorem frs_mutual_bijection_with_bound [DecidableEq F] {ℓ p Δ r t m_iks qA : ℕ}
    (P₁ : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hrs : r ≤ P₁.s)
    (htlo : gwD0 P₁.D.card P₁.k P₁.s r ≤ (P₁.s - r + 1) * t) (hthi : t ≤ P₁.D.card)
    (hm : (gwDMax P₁.k r : ℝ) * (MStar P₁.k P₁.s (gwDMax P₁.k r)) ^ m_iks < (t : ℝ) ^ m_iks)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F) :
    ∃ (Lfin : Finset (Fin (p + 1) → F[X])) (B : Finset (Fin ℓ → F)),
      (∀ v ∈ Lfin, ∀ b, v b ∈ Polynomial.degreeLT F P₁.k) ∧
      Lfin.card ≤
        ⌊((P₁.D.card : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r)) /
          ((t : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r))⌋₊ ∧
      B ⊆ Fintype.piFinset A ∧
      (B.card : ℝ) / ((Fintype.piFinset A).card : ℝ) ≤
        frsMutualErrorNum P₁.D.card P₁.k P₁.s r t Δ m_iks / (qA : ℝ) ∧
      ∀ z ∈ Fintype.piFinset A \ B,
        Set.BijOn (fun v => evalPolyTuple Φ v z) (Lfin : Set _)
          (frsList P₁ (evalWordFamily P₁ Φ f_c z) t) ∧
        ∀ v ∈ Lfin,
          frsAgreeSet P₁ (evalWordFamily P₁ Φ f_c z) (evalPolyTuple Φ v z) =
            corrAgreeSet P₁ f_c v := by
  have htn : (P₁.s - r + 1) * t ≤ P₁.D.card * (P₁.s - r + 1) :=
    (Nat.mul_le_mul_left _ hthi).trans_eq (mul_comm _ _)
  have hkn : P₁.k - 1 ≤ P₁.D.card * (P₁.s - r + 1) := by
    have hd1 : 1 ≤ gwD1 P₁.D.card P₁.k P₁.s r := Nat.succ_le_succ (Nat.zero_le _)
    have h0 := htlo.trans htn
    unfold gwD0 at h0
    omega
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hle : gwD0 P₁.D.card P₁.k P₁.s 0 ≤ P₁.D.card * (P₁.s + 1) := by
      simpa only [Nat.sub_zero] using htlo.trans htn
    simp only [gwD0, gwD1, Nat.sub_zero, zero_add, Nat.div_one] at hle
    omega
  obtain ⟨Lfin, hLfin, hLcard⟩ := frs_canonical_list_card_bound P₁ Φ hr1 hrs hkn htlo hthi f_c
  have hLfloor : Lfin.card ≤
      ⌊((P₁.D.card : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r)) /
        ((t : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r))⌋₊ := Nat.le_floor hLcard
  obtain ⟨B, hBsub, hBcard, hBgood⟩ :=
    frs_mutual_list_bijection P₁ Φ hr1 hrs hkn htlo hthi hm A hq1 hq f_c Lfin hLfin
  have hApos : (0 : ℝ) < ((Fintype.piFinset A).card : ℝ) := by
    rw [Fintype.card_piFinset]
    exact_mod_cast Finset.prod_pos fun i _ => lt_of_lt_of_le (by omega) (hq i)
  have hqpos : (0 : ℝ) < (qA : ℝ) := Nat.cast_pos.2 hq1
  have hmono : (Δ * (Lfin.card.choose 2 + Lfin.card * (P₁.D.card - t)) : ℝ) ≤
      (Δ * (⌊((P₁.D.card : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r)) /
        ((t : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r))⌋₊.choose 2 +
        ⌊((P₁.D.card : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r)) /
          ((t : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r))⌋₊ * (P₁.D.card - t)) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left Δ
      (Nat.add_le_add (Nat.choose_le_choose 2 hLfloor) (Nat.mul_le_mul_right _ hLfloor))
  have hBfrac : (B.card : ℝ) / ((Fintype.piFinset A).card : ℝ) ≤
      frsMutualErrorNum P₁.D.card P₁.k P₁.s r t Δ m_iks / (qA : ℝ) := by
    rw [div_le_div_iff₀ hApos hqpos]
    have h1 : (qA * B.card : ℝ) ≤
        frsMutualErrorNum P₁.D.card P₁.k P₁.s r t Δ m_iks * ((Fintype.piFinset A).card : ℝ) := by
      refine hBcard.trans (mul_le_mul_of_nonneg_right ?_ hApos.le)
      unfold frsMutualErrorNum
      linarith
    linarith
  exact ⟨Lfin, B, fun v hv => (hLfin ▸ mem_coe.2 hv).1, hLfloor, hBsub, hBfrac, hBgood⟩

/-- **Single-Round Bundle-Preserving FRI Commit RBR Bad-Challenge Bound:**
composes `frs_canonical_list_card_bound`, `frs_mutual_list_bijection`, and
`bundleFRI_pullback_weightedAgree` with adversarial-oracle consistency masking. Realizing the
multiplicative sibling hypotheses `(hsib_inj, hsib_pow)` requires `char F ∤ p + 1` and
`(p + 1)`-th roots of unity.

Outside a bad challenge set `B ⊆ Fintype.piFinset A` of density at most
`frsMutualErrorNum P₁.D.card P₁.k P₁.s r t Δ m_iks / qA`, every adversarial next-round oracle `g₁`
preserves `< τ` consistency-masked weighted agreement against all `w ∈ degreeLT F P₁.k`. -/
theorem bundleFRI_commit_rbr_badSet_le [DecidableEq F] {ℓ p Δ r t m_iks qA : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F ℓ p Δ)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F ((p + 1) * P₁.k),
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < ((p + 1 : ℕ) : ℝ) * τ)
    (hrs : r ≤ P₁.s)
    (htlo : gwD0 P₁.D.card P₁.k P₁.s r ≤ (P₁.s - r + 1) * t) (hthi : t ≤ P₁.D.card)
    (hm : (gwDMax P₁.k r : ℝ) * (MStar P₁.k P₁.s (gwDMax P₁.k r)) ^ m_iks < (t : ℝ) ^ m_iks)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card) :
    ∃ B : Finset (Fin ℓ → F), B ⊆ Fintype.piFinset A ∧
      (B.card : ℝ) / ((Fintype.piFinset A).card : ℝ) ≤
        frsMutualErrorNum P₁.D.card P₁.k P₁.s r t Δ m_iks / (qA : ℝ) ∧
      ∀ z ∈ Fintype.piFinset A \ B, ∀ g₁ : P₁.D → Fin P₁.s → F,
        let μ₁ : P₁.D → ℝ := fun u =>
          if g₁ u = evalWordFamily P₁ Φ f_c z u then
            (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
          else 0
        ∀ w ∈ Polynomial.degreeLT F P₁.k, frsWeightedAgr P₁ μ₁ g₁ w < τ := by
  obtain ⟨Lfin, B, hLdeg, _, hBsub, hBfrac, hBgood⟩ :=
    frs_mutual_bijection_with_bound P₁ Φ hrs htlo hthi hm A hq1 hq f_c
  refine ⟨B, hBsub, hBfrac, fun z hz g₁ w hw => ?_⟩
  let μ₁_avg : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
  have hμ₁_nn : ∀ u, 0 ≤ μ₁_avg u := fun u =>
    div_nonneg (Finset.sum_nonneg fun _ _ => hμ₀_nn _) (by positivity)
  refine (frsWeightedAgr_masked_le P₁ g₁ (evalWordFamily P₁ Φ f_c z) hμ₁_nn w).trans_lt ?_
  by_contra! hnot
  obtain ⟨v, ⟨hvL, _, hv_agr⟩, _⟩ :=
    frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c z Lfin (hBgood z hz).1 (hBgood z hz).2 μ₁_avg
      (avg_sib_le_one sib hμ₀_le) hτ w hw hnot
  have hpull := bundleFRI_pullback_weightedAgree P₀ P₁ hs sib hsib_inj hsib_pow g f_c hdecomp
    μ₀ hμ₀_nn v
  have hlt := hstate0 (bundleLift (p + 1) v) (bundleLift_mem_degreeLT v (hLdeg v hvL))
  nlinarith [show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity]

/-- **Multi-Round Bundle-Preserving FRI Commit RBR Sum Bound:**
given an `R`-round folding schedule `P : Fin (R + 1) → FRSParams F`, sums the proved single-round
Folded Reed-Solomon bad-challenge densities from `bundleFRI_commit_rbr_badSet_le` across all `R`
commit rounds. -/
theorem bundleFRI_multiRound_commit_rbr_sum_le [DecidableEq F] {R : ℕ}
    (P : Fin (R + 1) → FRSParams F) (hs : ∀ i : Fin R, (P i.castSucc).s = (P i.succ).s)
    (ℓ p Δ r t m_iks qA : Fin R → ℕ)
    (Φ : ∀ i : Fin R, PolyFamily F (ℓ i) (p i) (Δ i))
    (sib : ∀ i : Fin R, (P i.succ).D → Fin (p i + 1) → (P i.castSucc).D)
    (hsib_inj : ∀ i : Fin R,
      Function.Injective (fun q : (P i.succ).D × Fin (p i + 1) => sib i q.1 q.2))
    (hsib_pow : ∀ (i : Fin R) (u : (P i.succ).D) (c : Fin (p i + 1)) (j : Fin (P i.succ).s),
      ((P i.castSucc).γ ^ j.val * (sib i u c : F)) ^ (p i + 1) = (P i.succ).γ ^ j.val * (u : F))
    (g : ∀ i : Fin R, (P i.castSucc).D → Fin (P i.castSucc).s → F)
    (f_c : ∀ i : Fin R, Fin (p i + 1) → (P i.succ).D → Fin (P i.succ).s → F)
    (hdecomp : ∀ (i : Fin R) (u : (P i.succ).D) (c : Fin (p i + 1)) (j : Fin (P i.succ).s),
      g i (sib i u c) (j.cast (hs i).symm) =
        ∑ c' : Fin (p i + 1), ((P i.castSucc).γ ^ j.val * (sib i u c : F)) ^ c'.val * f_c i c' u j)
    (μ : ∀ i : Fin R, (P i.castSucc).D → ℝ)
    (hμ_nn : ∀ i α, 0 ≤ μ i α) (hμ_le : ∀ i α, μ i α ≤ 1)
    (τ : Fin R → ℝ) (hτ : ∀ i, Nat.ceil (τ i) = t i)
    (hstate0 : ∀ i, ∀ V ∈ Polynomial.degreeLT F ((p i + 1) * (P i.succ).k),
      ∑ α ∈ frsAgreeSet (P i.castSucc) (g i) V, μ i α < ((p i + 1 : ℕ) : ℝ) * τ i)
    (hrs : ∀ i, r i ≤ (P i.succ).s)
    (htlo : ∀ i, gwD0 (P i.succ).D.card (P i.succ).k (P i.succ).s (r i) ≤
      ((P i.succ).s - r i + 1) * t i)
    (hthi : ∀ i, t i ≤ (P i.succ).D.card)
    (hm : ∀ i, (gwDMax (P i.succ).k (r i) : ℝ) *
      (MStar (P i.succ).k (P i.succ).s (gwDMax (P i.succ).k (r i))) ^ (m_iks i) <
        (t i : ℝ) ^ (m_iks i))
    (A : ∀ i : Fin R, Fin (ℓ i) → Finset F)
    (hq1 : ∀ i, 1 ≤ qA i) (hq : ∀ i j, qA i ≤ (A i j).card) :
    ∃ B : ∀ i : Fin R, Finset (Fin (ℓ i) → F),
      (∀ i, B i ⊆ Fintype.piFinset (A i)) ∧
      (∀ (i : Fin R) (z : Fin (ℓ i) → F), z ∈ Fintype.piFinset (A i) \ B i →
        ∀ g₁ : (P i.succ).D → Fin (P i.succ).s → F,
          let μ₁ : (P i.succ).D → ℝ := fun u =>
            if g₁ u = evalWordFamily (P i.succ) (Φ i) (f_c i) z u then
              (∑ c : Fin (p i + 1), μ i (sib i u c)) / ((p i + 1 : ℕ) : ℝ)
            else 0
          ∀ w ∈ Polynomial.degreeLT F (P i.succ).k, frsWeightedAgr (P i.succ) μ₁ g₁ w < τ i) ∧
      ∑ i : Fin R, ((B i).card : ℝ) / ((Fintype.piFinset (A i)).card : ℝ) ≤
        ∑ i : Fin R, frsMutualErrorNum (P i.succ).D.card (P i.succ).k (P i.succ).s
          (r i) (t i) (Δ i) (m_iks i) / (qA i : ℝ) := by
  have hstep (i : Fin R) :=
    bundleFRI_commit_rbr_badSet_le (P i.castSucc) (P i.succ) (hs i) (Φ i) (sib i)
      (hsib_inj i) (hsib_pow i) (g i) (f_c i) (hdecomp i) (μ i) (hμ_nn i) (hμ_le i)
      (hτ i) (hstate0 i) (hrs i) (htlo i) (hthi i) (hm i) (A i) (hq1 i) (hq i)
  choose B hBsub hBfrac hBgood using hstep
  exact ⟨B, hBsub, hBgood, Finset.sum_le_sum fun i _ => hBfrac i⟩

/-- Inductive fold-consistency weight `μ^{(r)}` on a regular `m`-ary folding tree of depth `r`
with output domain size `K`, where `pass i` checks consistency at coarseness `m ^ i * K`. -/
noncomputable def friTreeWeight (m : ℕ) :
    ∀ (r K : ℕ), (∀ i : Fin r, Fin (m ^ i.val * K) → Bool) → Fin K → ℝ
  | 0, _, _, _ => 1
  | r + 1, K, pass, u =>
    if pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) then
      (∑ c : Fin m, friTreeWeight m r (m * K)
        (fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc])))
        ⟨u.val + c.val * K, by
          have hu := u.isLt; have hc := c.isLt
          have h1 : c.val * K + K ≤ m * K := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
          omega⟩) / (m : ℝ)
    else 0

/-- Helper: `u + c * K < m * K` for `u < K` and `c < m`. -/
private theorem add_mul_lt_mul {u c K m : ℕ} (hu : u < K) (hc : c < m) : u + c * K < m * K := by
  have h1 : c * K + K ≤ m * K := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
  omega

/-- Helper: splitting a sum over `Fin (m * K)` into remainder `u : Fin K` and quotient `c : Fin m`.
-/
private theorem sum_fin_mul_split {m K : ℕ} (f : Fin (m * K) → ℝ) :
    ∑ x : Fin (m * K), f x =
      ∑ u : Fin K, ∑ c : Fin m, f ⟨u.val + c.val * K, add_mul_lt_mul u.isLt c.isLt⟩ := by
  rw [← Fintype.sum_equiv ((Equiv.prodComm (Fin K) (Fin m)).trans finProdFinEquiv)
    (fun p => f ⟨p.1.val + p.2.val * K, add_mul_lt_mul p.1.isLt p.2.isLt⟩) f
    (fun ⟨u, c⟩ => congrArg f (Fin.ext (by simp [finProdFinEquiv, mul_comm]))),
    Fintype.sum_prod_type]

/-- Helper: pointwise conditional-probability identity
`m ^ r * friTreeWeight m r K pass u = #{q < m^r | all checks pass on u + q * K}`. -/
private theorem friTreeWeight_eq_leaf_count (m : ℕ) (hm : 1 ≤ m) :
    ∀ (r K : ℕ) (pass : ∀ i : Fin r, Fin (m ^ i.val * K) → Bool) (u : Fin K),
      (m : ℝ) ^ r * friTreeWeight m r K pass u =
        ∑ q : Fin (m ^ r),
          if ∀ i : Fin r,
            pass i ⟨(u.val + q.val * K) % (m ^ i.val * K),
              Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) (Nat.zero_lt_of_lt u.isLt))⟩ = true
          then (1 : ℝ) else 0 := by
  intro r
  induction r with
  | zero =>
    intro K pass u
    simp only [friTreeWeight, pow_zero, mul_one, IsEmpty.forall_iff, ite_true, Finset.sum_const,
      card_univ, Fintype.card_fin, one_smul]
  | succ r ih =>
    intro K pass u
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hmod0 (t : ℕ) : (u.val + t * K) % (m ^ 0 * K) = u.val := by
      rw [pow_zero, one_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    simp only [friTreeWeight]
    by_cases htop : pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) = true
    · rw [ite_eq_left htop, pow_succ, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hm_ne,
        Finset.mul_sum, Finset.sum_congr rfl fun c _ => ih (m * K)
          (fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc]))) _]
      conv_rhs =>
        rw [← Equiv.sum_comp (finCongr (pow_succ m r).symm), sum_fin_mul_split]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q' _ =>
        ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [Fin.forall_fin_succ]
      simp only [finCongr_apply, Fin.val_cast]
      rw [iff_true_intro ((congrArg (pass 0) (Fin.ext (hmod0 _))).trans htop), true_and]
      exact forall_congr' fun i => iff_of_eq <| congrArg (· = true) <| congrArg (pass i.succ) <|
        Fin.ext <| by
          simp only [Fin.val_cast, Fin.val_succ, pow_succ, mul_assoc]
          exact congrArg (· % _) (by ring)
    · rw [ite_eq_right htop, mul_zero]
      exact (Finset.sum_eq_zero fun q _ => ite_eq_right fun hall =>
        htop ((congrArg (pass 0) (Fin.ext (hmod0 q.val).symm)).trans (hall 0))).symm

/-- **Exact FRI Query Consistency-Tree Probability Identity:**
the average of `friTreeWeight m R nR pass` over the `nR` roots equals the exact fraction of leaves
`x : Fin (m ^ R * nR)` whose ancestral path passes all `R` fold-consistency checks. -/
theorem friTreeWeight_avg_eq_pass_fraction (m nR R : ℕ) (hm : 1 ≤ m) (hnR : 1 ≤ nR)
    (pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hnR)
        pass i ⟨x.val % (m ^ i.val * nR), hi⟩ = true
    (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) =
      (∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) / ((m ^ R * nR : ℕ) : ℝ) := by
  intro allPass
  have hsum : (m : ℝ) ^ R * ∑ u : Fin nR, friTreeWeight m R nR pass u =
      ∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun u _ => friTreeWeight_eq_leaf_count m hm R nR pass u,
      sum_fin_mul_split (f := fun x => if allPass x then (1 : ℝ) else 0)]
  have hmR_ne : ((m : ℝ) ^ R) ≠ 0 := pow_ne_zero R (Nat.cast_ne_zero.2 (by omega))
  have hnR_ne : (nR : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_mul, Nat.cast_pow, div_eq_div_iff hnR_ne (mul_ne_zero hmR_ne hnR_ne)]
  linear_combination (nR : ℝ) * hsum

/-- **FRS Multi-Query Soundness with Final-Codeword Check:**
for an `R`-round (`R ≥ 1`) folded-oracle transcript `g` indexed from coarsest (`0`, final round) to
finest (`R - 1`) with sibling-tree domain equivalences `e i : Fin (m ^ i * nR) ≃ (P i).D` and
expected folded words `folded`, if the final committed oracle passes the codeword check
`g ⟨0, hR⟩ ∈ foldedRS (P ⟨0, hR⟩)` while every degree-`< (P ⟨0, hR⟩).k` polynomial has final
consistency-tree weighted agreement `< τ`, then the `q_qry`-query independent pass probability over
leaves `x : Fin (m ^ R * nR)` whose ancestral path satisfies `g i = folded i` at every round is
strictly less than `(τ / nR) ^ q_qry`. -/
theorem bundleFRI_final_query_soundness [DecidableEq F] {m nR R q_qry : ℕ}
    (hm : 1 ≤ m) (hR : 1 ≤ R) (hq : 1 ≤ q_qry)
    (P : Fin R → FRSParams F) (e : ∀ i : Fin R, Fin (m ^ i.val * nR) ≃ (P i).D)
    (g folded : ∀ i : Fin R, (P i).D → Fin (P i).s → F)
    (hg_final : g ⟨0, hR⟩ ∈ foldedRS (P ⟨0, hR⟩))
    {τ : ℝ}
    (hdoomed :
      let pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool := fun i x =>
        decide (g i (e i x) = folded i (e i x))
      let e₀ : Fin nR ≃ (P ⟨0, hR⟩).D := (finCongr (by simp)).trans (e ⟨0, hR⟩)
      ∀ w ∈ Polynomial.degreeLT F (P ⟨0, hR⟩).k,
        frsWeightedAgr (P ⟨0, hR⟩) (fun α => friTreeWeight m R nR pass (e₀.symm α))
          (g ⟨0, hR⟩) w < τ) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (by
            have hcard : m ^ i.val * nR = (P i).D.card := by
              simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr (e i)
            exact hcard ▸ (P i).hD.card_pos)
        g i (e i ⟨x.val % (m ^ i.val * nR), hi⟩) = folded i (e i ⟨x.val % (m ^ i.val * nR), hi⟩)
    ((∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) /
        ((m ^ R * nR : ℕ) : ℝ)) ^ q_qry < (τ / (nR : ℝ)) ^ q_qry := by
  intro allPass
  let pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool := fun i x =>
    decide (g i (e i x) = folded i (e i x))
  let e₀ : Fin nR ≃ (P ⟨0, hR⟩).D := (finCongr (by simp)).trans (e ⟨0, hR⟩)
  have hnR : 1 ≤ nR := by
    have hcard : nR = (P ⟨0, hR⟩).D.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e₀
    exact hcard ▸ (P ⟨0, hR⟩).hD.card_pos
  obtain ⟨w, hwdeg, hwev⟩ := (mem_foldedRS_iff (P ⟨0, hR⟩) (g ⟨0, hR⟩)).1 hg_final
  have hagr_univ : frsAgreeSet (P ⟨0, hR⟩) (g ⟨0, hR⟩) w = Finset.univ := by
    ext α
    simp only [frsAgreeSet, mem_filter, mem_univ, true_and, iff_true]
    exact congrFun hwev α
  have hsum_lt : ∑ u : Fin nR, friTreeWeight m R nR pass u < τ := by
    have hrew : ∑ u : Fin nR, friTreeWeight m R nR pass u =
        frsWeightedAgr (P ⟨0, hR⟩) (fun α => friTreeWeight m R nR pass (e₀.symm α))
          (g ⟨0, hR⟩) w := by
      rw [frsWeightedAgr, hagr_univ]
      exact Fintype.sum_equiv e₀ _ _ fun u => by simp only [Equiv.symm_apply_apply]
    exact hrew ▸ hdoomed w hwdeg
  have hlt : (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) < τ / (nR : ℝ) :=
    div_lt_div_of_pos_right hsum_lt (Nat.cast_pos.2 hnR)
  rw [friTreeWeight_avg_eq_pass_fraction m nR R hm hnR pass] at hlt
  have hpow := pow_lt_pow_left₀ (n := q_qry) hlt
    (div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    (by omega)
  simpa only [pass, decide_eq_true_iff] using hpow

end BundleFRI

/-! ### Section 2: Algebraic STIR Iteration Building Blocks -/

section STIRIteration

variable {F : Type*} [Field F]

/-- **STIR Capacity-Regime OOD Unique List-Collapse Bound:**
combining our `O(1/ε²)` Folded-RS list-size bound (`card_weightedList_foldedRS_le`) with
`frs_ood_unique_collapse` bounds the number of out-of-domain collision points `ζ ∈ U` by
`C(1 + ⌊4/ε²⌋, 2) * (k - 1)` unconditionally for all `s` above the Guruswami–Wang threshold. -/
theorem stir_ood_unique_collapse_bound [DecidableEq F] (P : FRSParams F)
    (g : P.D → Fin P.s → F) {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s)
    (Lcw : Finset F[X])
    (hLcw : ∀ f ∈ Lcw, f ∈ Polynomial.degreeLT F P.k ∧
      ((P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε) * (P.D.card : ℝ) ≤
        ((frsAgreeSet P g f).card : ℝ))
    (U : Finset F) :
    (U.filter fun ζ => ∃ f ∈ Lcw, ∃ h ∈ Lcw, f ≠ h ∧ f.eval ζ = h.eval ζ).card ≤
      (1 + ⌊4 / ε ^ 2⌋₊).choose 2 * (P.k - 1) := by
  let gSub (f : {f : F[X] // f ∈ Lcw}) : Polynomial.degreeLT F P.k :=
    ⟨f.val, (hLcw f.val f.property).1⟩
  have hLcard : Lcw.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ := by
    rw [← Finset.card_attach (s := Lcw), ← Finset.card_image_of_injective Lcw.attach (f := gSub)
      fun _ _ h => Subtype.ext (congrArg (fun x : Polynomial.degreeLT F P.k => x.val) h)]
    refine card_weightedList_foldedRS_le P hksn hε0 hρε hs g
      (fun _ => zero_le_one) (fun _ => le_rfl) _ fun f hf => ?_
    obtain ⟨⟨fp, hfp⟩, _, rfl⟩ := mem_image.1 hf
    simp only [weightedAgree, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe]
    exact (le_div_iff₀ (Nat.cast_pos.2 P.hD.card_pos)).2 (hLcw fp hfp).2
  exact (frs_ood_unique_collapse Lcw (fun f hf => (hLcw f hf).1) U).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hLcard))

/-- **STIR Multipoint Quotient Pullback:**
if `S_chk` is disjoint from the folded evaluation points of `P₁`, `I` has degree `< |S_chk|`,
`Z = ∏_{a ∈ S_chk} (X - a)`, and `q(x) = (g(x) - I(x)) / Z(x)` is the virtual quotient oracle, then
every `q_f ∈ degreeLT F (P₁.k - |S_chk|)` lifts to `f := Z * q_f + I ∈ degreeLT F P₁.k` agreeing
with `I` on `S_chk` and having exact agreement set `frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f`. -/
theorem stir_quotient_pullback [DecidableEq F] (P₁ : FRSParams F) (S_chk : Finset F)
    (hc : S_chk.card ≤ P₁.k)
    (hdisj : ∀ (α : P₁.D) (j : Fin P₁.s), P₁.γ ^ j.val * (α : F) ∉ S_chk)
    (I : F[X]) (hIdeg : I ∈ Polynomial.degreeLT F S_chk.card)
    (g : P₁.D → Fin P₁.s → F)
    (q_f : F[X]) (hqf : q_f ∈ Polynomial.degreeLT F (P₁.k - S_chk.card)) :
    let Z : F[X] := ∏ a ∈ S_chk, (X - C a)
    let q : P₁.D → Fin P₁.s → F := fun α j =>
      (g α j - I.eval (P₁.γ ^ j.val * (α : F))) / Z.eval (P₁.γ ^ j.val * (α : F))
    let f : F[X] := Z * q_f + I
    f ∈ Polynomial.degreeLT F P₁.k ∧
    (∀ a ∈ S_chk, f.eval a = I.eval a) ∧
    frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f := by
  intro Z q f
  have hZdeg : Z.natDegree = S_chk.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hZ_ne (α : P₁.D) (j : Fin P₁.s) : Z.eval (P₁.γ ^ j.val * (α : F)) ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => hdisj α j (heq ▸ ha)
  refine ⟨?_, fun a ha => by simp [f, Z, Polynomial.eval_prod, Finset.prod_eq_zero ha], ?_⟩
  · refine (Polynomial.degreeLT F P₁.k).add_mem (Polynomial.mem_degreeLT.2 ?_)
      (Polynomial.mem_degreeLT.2
        ((Polynomial.mem_degreeLT.1 hIdeg).trans_le (by exact_mod_cast hc)))
    rcases eq_or_ne q_f 0 with rfl | h0
    · simp
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 hqf)
      have : (Z * q_f).natDegree ≤ Z.natDegree + q_f.natDegree := Polynomial.natDegree_mul_le
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.2 (by omega : (Z * q_f).natDegree < P₁.k))
  · refine Finset.filter_congr fun α _ => ?_
    simp only [funext_iff, frsEval, q, f, Polynomial.eval_add, Polynomial.eval_mul]
    exact forall_congr' fun j => by
      rw [eq_div_iff (hZ_ne α j)]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- **STIR Shift-Query Tuple Cardinality Bound (Building Block):**
this is a per-candidate tuple counting step (not a full composed STIR soundness theorem). If a
fixed candidate `f_star` agrees with `u_lam` on strictly fewer than `α * |D|` blocks, then
strictly fewer than `(α * |D|)^τ` query tuples `i : Fin τ → D` hit `frsAgreeSet P u_lam f_star` at
every coordinate. -/
theorem stir_shift_query_bound [DecidableEq F] (P : FRSParams F) (u_lam : P.D → Fin P.s → F)
    (f_star : F[X]) {α : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hfar : ((frsAgreeSet P u_lam f_star).card : ℝ) < α * (P.D.card : ℝ)) :
    (#{i : Fin τ → P.D | ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star} : ℝ) <
      (α * (P.D.card : ℝ)) ^ τ := by
  have heq : (univ.filter fun i : Fin τ → P.D => ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star) =
      Fintype.piFinset fun _ : Fin τ => frsAgreeSet P u_lam f_star := by
    ext i
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  exact pow_lt_pow_left₀ hfar (Nat.cast_nonneg _) (by omega)

/-- **STIR Degree-Correction Correlated-Agreement Pullback:**
if the shifted quotient family `j ↦ X^j * q` (`0 ≤ j ≤ c`) has correlated agreement with polynomials
`v : Fin (c + 1) → degreeLT F P₁.k` on a bundle set `T ⊆ P₁.D` with `P₁.k + 1 ≤ P₁.s * T.card`,
then `v (j + 1) = X * v j` identically for every `j < c`, hence `v c = X^c * v 0` and
`v 0 ∈ degreeLT F (P₁.k - c)`. -/
theorem stir_degree_correction_pullback (P₁ : FRSParams F) {c : ℕ} (hc : c ≤ P₁.k)
    (q : P₁.D → Fin P₁.s → F) (v : Fin (c + 1) → F[X])
    (hvdeg : ∀ j : Fin (c + 1), v j ∈ Polynomial.degreeLT F P₁.k)
    (T : Finset P₁.D) (hTcard : P₁.k + 1 ≤ P₁.s * T.card)
    (hagree : ∀ α ∈ T, ∀ (j : Fin (c + 1)) (l : Fin P₁.s),
      (v j).eval (P₁.γ ^ l.val * (α : F)) = (P₁.γ ^ l.val * (α : F)) ^ j.val * q α l) :
    (∀ j : Fin c, v j.succ = X * v j.castSucc) ∧
    v (Fin.last c) = X ^ c * v 0 ∧
    v 0 ∈ Polynomial.degreeLT F (P₁.k - c) := by
  classical
  have hstep (j : Fin c) : v j.succ = X * v j.castSucc := by
    by_contra hne
    have hdeg_le : (X * v j.castSucc - v j.succ).natDegree ≤ P₁.k := by
      have := Polynomial.mem_degreeLT.1 (hvdeg j.castSucc)
      have := Polynomial.mem_degreeLT.1 (hvdeg j.succ)
      have := P₁.hk
      nat_degree
    have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (sub_ne_zero.2 (Ne.symm hne))
      P₁.horb.injOn (s := T ×ˢ (univ : Finset (Fin P₁.s))) fun ⟨α, l⟩ hαl => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          hagree α (mem_product.1 hαl).1 j.castSucc l, hagree α (mem_product.1 hαl).1 j.succ l,
          Fin.val_castSucc, Fin.val_succ, pow_succ']
        ring
    rw [Finset.card_product, card_univ, Fintype.card_fin, mul_comm] at hle
    omega
  have hpow (r : ℕ) (hr : r ≤ c) : v ⟨r, by omega⟩ = X ^ r * v 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show v ⟨r + 1, by omega⟩ = X * v ⟨r, by omega⟩ from hstep ⟨r, by omega⟩,
        ih (by omega), pow_succ', mul_assoc]
  have hlast : v (Fin.last c) = X ^ c * v 0 := hpow c le_rfl
  refine ⟨hstep, hlast, Polynomial.mem_degreeLT.2 ?_⟩
  by_cases h0 : v 0 = 0
  · simp [h0]
  · have hXc_ne : (X ^ c : F[X]) ≠ 0 := pow_ne_zero c Polynomial.X_ne_zero
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt (hlast ▸ mul_ne_zero hXc_ne h0)).2
      (Polynomial.mem_degreeLT.1 (hvdeg (Fin.last c)))
    rw [hlast, Polynomial.natDegree_mul hXc_ne h0, Polynomial.natDegree_X_pow] at hlt
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.2 (by omega : (v 0).natDegree < P₁.k - c))

end STIRIteration

/-! ### Section 3: WHIR Monomial Multilinear Evaluation and Multi-Constraint Bad-Set Bounds -/

section WHIRMonomialEval

variable {R : Type*} [CommSemiring R]

/-- WHIR monomial multilinear evaluation functional on `R[X]` at `w : Fin d → R`
([ArnonChiesaFenziYogev2025], locator not verified):
`f̂(w) = ∑_{b ∈ {0,1}^d} f_{∑_j b_j 2^j} ∏_{b_j = true} w_j`, matching the univariate monomial
isomorphism `f(ζ) = f̂(ζ, ζ^2, ..., ζ^{2^{d-1}})` and linear folding `v₀ + z v₁`. -/
def whirEval (d : ℕ) (f : R[X]) (w : Fin d → R) : R :=
  ∑ b : Fin d → Bool,
    f.coeff (∑ j : Fin d, if b j then 2 ^ j.val else 0) *
      ∏ j : Fin d, if b j then w j else 1

/-- Bundled `R`-linear map `f ↦ whirEval d f w`. -/
def whirEvalLinear (d : ℕ) (w : Fin d → R) : R[X] →ₗ[R] R where
  toFun f := whirEval d f w
  map_add' f g := by
    simp only [whirEval, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [whirEval, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Helper: even and odd coefficients of `f₀(X^2) + X * f₁(X^2)`. -/
private theorem coeff_even_odd_decomp (f₀ f₁ : R[X]) (e : ℕ) (b : Bool) :
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e + if b then 1 else 0) =
      if b then f₁.coeff e else f₀.coeff e := by
  have hcomp (g : R[X]) (k : ℕ) :
      (g.comp (X ^ 2)).coeff k = if k % 2 = 0 then g.coeff (k / 2) else 0 := by
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand two_pos]
    simp only [Nat.dvd_iff_mod_eq_zero]
  cases b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, add_zero,
      Polynomial.coeff_add, hcomp, ite_eq_left (by omega), Nat.mul_div_cancel_left _ two_pos]
    cases e with
    | zero => simp
    | succ e' =>
      rw [show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega, Polynomial.coeff_X_mul, hcomp,
        ite_eq_right (by omega), add_zero]
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, Polynomial.coeff_add, hcomp, ite_eq_right (by omega),
      zero_add, Polynomial.coeff_X_mul, hcomp, ite_eq_left (by omega),
      Nat.mul_div_cancel_left _ two_pos]

/-- **WHIR Exact Monomial Multilinear Fold Decomposition:**
for any `d`, `f₀ f₁ : R[X]`, and `w : Fin (d + 1) → R`,
`whirEval (d + 1) (f₀(X^2) + X * f₁(X^2)) w = whirEval d f₀ (w ∘ succ) + w 0 * whirEval d f₁ ...` -/
theorem whirEval_fold_decomp (d : ℕ) (f₀ f₁ : R[X]) (w : Fin (d + 1) → R) :
    whirEval (d + 1) (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) w =
      whirEval d f₀ (w ∘ Fin.succ) + w 0 * whirEval d f₁ (w ∘ Fin.succ) := by
  unfold whirEval
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Bool)
    (fun p => (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff
        (∑ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) p.1 p.2 j then 2 ^ j.val else 0) *
      ∏ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) p.1 p.2 j then w j else 1)
    _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hidx (b0 : Bool) (b' : Fin d → Bool) :
      (∑ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) b0 b' j then 2 ^ j.val else 0) =
        2 * (∑ j : Fin d, if b' j then 2 ^ j.val else 0) + (if b0 then 1 else 0) := by
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by
      simp only [Fin.cons_succ, Fin.val_succ, pow_succ']
      split_ifs <;> ring)
  congr 1
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hidx false b', Fin.prod_univ_succ, coeff_even_odd_decomp]
    simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hidx true b', Fin.prod_univ_succ, coeff_even_odd_decomp]
    simp [mul_left_comm]

/-- **WHIR Univariate-to-Multilinear Bridge:**
for every `f : R[X]` with `f.degree < 2 ^ d` and every `ζ : R`, evaluating `whirEval d f` at the
power tuple `(ζ, ζ^2, ..., ζ^{2^{d-1}})` equals univariate evaluation `f.eval ζ`. -/
theorem whirEval_pow_two_eq_eval (d : ℕ) {f : R[X]} (hf : f.degree < (2 ^ d : ℕ)) (ζ : R) :
    whirEval d f (fun j => ζ ^ (2 ^ j.val)) = f.eval ζ := by
  have hsum : ∀ (m : ℕ) (g : ℕ → R),
      (∑ b : Fin m → Bool, g (∑ j : Fin m, if b j then 2 ^ j.val else 0)) =
        ∑ k ∈ Finset.range (2 ^ m), g k := by
    intro m
    induction m with
    | zero =>
      intro g
      simp
    | succ m ih =>
      intro g
      rw [pow_succ, mul_two, Finset.sum_range_add, ← ih g, ← ih (fun k => g (2 ^ m + k)),
        ← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (m + 1) => Bool)
          (fun p => g (∑ j : Fin (m + 1),
            if Fin.snoc (α := fun _ => Bool) p.2 p.1 j then 2 ^ j.val else 0))
          _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun b' _ => congrArg g ?_
      · simp [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      · simp [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_comm]
  have hnat : f.natDegree < 2 ^ d := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf
  rw [Polynomial.eval_eq_sum_range' hnat, ← hsum d fun k => f.coeff k * ζ ^ k, whirEval]
  refine Finset.sum_congr rfl fun b _ => congrArg (f.coeff _ * ·) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by cases b j <;> simp

end WHIRMonomialEval

section WHIRSumcheck

variable {F : Type*} [Field F]

/-- **Zero-Overhead Multi-Constraint Bad-Set Bound (independent of `p`):**
for ANY number `p ≥ 1` of linear constraints `(Λ_t, a_{t,0}, a_{t,1})` and any finite canonical list
`Lfin` of polynomial pairs `(g₀, g₁)`, the number of folding challenges `z ∈ U` on which SOME
constraint-violating pair `g ∈ Lfin` accidentally satisfies ALL `p` folded constraints
`Λ_t(g₀ + z g₁) = a_{t,0} + z a_{t,1}` is at most `Lfin.card` — completely independent of `p`. -/
theorem whir_constraint_badSet_card_le [DecidableEq F] {p : ℕ}
    (Λ : Fin p → (F[X] →ₗ[F] F)) (a₀ a₁ : Fin p → F)
    (Lfin : Finset (Fin 2 → F[X])) (U : Finset F) :
    (U.filter fun z => ∃ g ∈ Lfin,
      (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
      (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)).card ≤
      Lfin.card := by
  classical
  let BadOf (g : Fin 2 → F[X]) : Finset F := U.filter fun z =>
    (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
    (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)
  refine (Finset.card_le_card (t := Lfin.biUnion BadOf) fun z hz => by
    obtain ⟨hzU, g, hgL, hfail, hhold⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨g, hgL, mem_filter.2 ⟨hzU, hfail, hhold⟩⟩).trans <|
    (Finset.card_biUnion_le_card_mul Lfin BadOf 1 fun g _ =>
      Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ => ?_).trans_eq (mul_one _)
  obtain ⟨_, ⟨t, ht⟩, h1⟩ := mem_filter.1 hz₁
  have heq1 := h1 t
  have heq2 := (mem_filter.1 hz₂).2.2 t
  rw [map_add, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at heq1 heq2
  rcases mul_eq_zero.1 (show (z₁ - z₂) * (Λ t (g 1) - a₁ t) = 0 by linear_combination heq1 - heq2)
    with hzz | h1eq
  · exact sub_eq_zero.1 hzz
  · have h1' := sub_eq_zero.1 h1eq
    exact absurd ⟨by linear_combination heq1 - z₁ * h1', h1'⟩ (not_and_or.2 ht)

/-- **WHIR Constrained Multi-Fold Bad-Challenge Density Bound (Independent of `p`):**
composes `frs_canonical_list_card_bound`, `frs_mutual_list_bijection`,
`whir_constraint_badSet_card_le`, and `bundleFRI_pullback_weightedAgree` with adversarial-oracle
consistency masking. Here `(a₀, a₁)` models per-constraint linear fold claims
`a₀ i + wPt i 0 * a₁ i = σ i` in WHIR's monomial basis `whirEval` rather than inner-product
sumcheck batching over `{0, 1}^d`, and realizing `(hsib_inj, hsib_pow)` requires `char F ≠ 2`.

Outside a bad challenge set `B ⊆ U` of density at most
`(frsMutualErrorNum P₁.D.card P₁.k P₁.s r t 1 m_iks + L_bound) / U.card` (completely independent of
the constraint count `p`), for every adversarial next-round oracle `g₁`, no constrained
`f ∈ degreeLT F P₁.k` achieves consistency-masked weighted agreement `≥ τ`. -/
theorem whir_constrained_sumcheck_badSet_le [DecidableEq F] {p d r t m_iks : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F 1 1 1)
    (hΦ : ∀ (z : F) (v : Fin 2 → F[X]), evalPolyTuple Φ v (fun _ => z) = v 0 + C z * v 1)
    (sib : P₁.D → Fin 2 → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin 2 => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ 2 = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin 2 → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin 2, (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (wPt : Fin p → Fin (d + 1) → F) (a₀ a₁ σ : Fin p → F)
    (hsumchk : ∀ i : Fin p, a₀ i + wPt i 0 * a₁ i = σ i)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F (2 * P₁.k),
      (∀ i : Fin p, whirEval (d + 1) V (wPt i) = σ i) →
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < 2 * τ)
    (hrs : r ≤ P₁.s)
    (htlo : gwD0 P₁.D.card P₁.k P₁.s r ≤ (P₁.s - r + 1) * t) (hthi : t ≤ P₁.D.card)
    (hm : (gwDMax P₁.k r : ℝ) * (MStar P₁.k P₁.s (gwDMax P₁.k r)) ^ m_iks < (t : ℝ) ^ m_iks)
    (U : Finset F) (hU : U.Nonempty) :
    let L_bound : ℕ :=
      ⌊((P₁.D.card : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r)) /
        ((t : ℝ) - MStar P₁.k P₁.s (gwDMax P₁.k r))⌋₊
    ∃ B : Finset F, B ⊆ U ∧
      (B.card : ℝ) / (U.card : ℝ) ≤
        (frsMutualErrorNum P₁.D.card P₁.k P₁.s r t 1 m_iks + (L_bound : ℝ)) / (U.card : ℝ) ∧
      ∀ z ∈ U \ B, ∀ g₁ : P₁.D → Fin P₁.s → F,
        let μ₁ : P₁.D → ℝ := fun u =>
          if g₁ u = evalWordFamily P₁ Φ f_c (fun _ => z) u then
            (∑ c : Fin 2, μ₀ (sib u c)) / 2
          else 0
        ∀ f ∈ Polynomial.degreeLT F P₁.k,
          (∀ i : Fin p, whirEval d f (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i) →
          frsWeightedAgr P₁ μ₁ g₁ f < τ := by
  classical
  intro L_bound
  obtain ⟨Lfin, B_frs, hLdeg, hLfloor, hBsub, hBfrac, hBgood⟩ :=
    frs_mutual_bijection_with_bound P₁ Φ hrs htlo hthi hm
      (fun _ : Fin 1 => U) hU.card_pos (fun _ => le_rfl) f_c
  let B_frs1 : Finset F := B_frs.image fun z => z 0
  let B_con : Finset F := U.filter fun z => ∃ v ∈ Lfin,
    (∃ i : Fin p, whirEval d (v 0) (wPt i ∘ Fin.succ) ≠ a₀ i ∨
      whirEval d (v 1) (wPt i ∘ Fin.succ) ≠ a₁ i) ∧
    (∀ i : Fin p, whirEval d (v 0 + C z * v 1) (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hU.card_pos
  have hBfrs1_sub : B_frs1 ⊆ U := fun z hz => by
    obtain ⟨zv, hzv, rfl⟩ := mem_image.1 hz
    exact Fintype.mem_piFinset.1 (hBsub hzv) 0
  have hBcon_le : B_con.card ≤ L_bound :=
    (whir_constraint_badSet_card_le
      (fun i => whirEvalLinear d (wPt i ∘ Fin.succ)) a₀ a₁ Lfin U).trans hLfloor
  have hBfrs1_le : (B_frs1.card : ℝ) / (U.card : ℝ) ≤
      frsMutualErrorNum P₁.D.card P₁.k P₁.s r t 1 m_iks / (U.card : ℝ) := by
    rw [show (Fintype.piFinset fun _ : Fin 1 => U).card = U.card by simp] at hBfrac
    exact (div_le_div_of_nonneg_right (Nat.cast_le.2 Finset.card_image_le) hUpos.le).trans hBfrac
  refine ⟨B_frs1 ∪ B_con, union_subset hBfrs1_sub (filter_subset _ _), ?_,
    fun z hz g₁ f hf hcon => ?_⟩
  · rw [add_div]
    refine (div_le_div_of_nonneg_right
      ((Nat.cast_le.2 (Finset.card_union_le B_frs1 B_con)).trans_eq (Nat.cast_add _ _))
      hUpos.le).trans ?_
    rw [add_div]
    exact add_le_add hBfrs1_le (div_le_div_of_nonneg_right (Nat.cast_le.2 hBcon_le) hUpos.le)
  · obtain ⟨hzU, hznotB⟩ := mem_sdiff.1 hz
    have hz_frs : (fun _ : Fin 1 => z) ∈ Fintype.piFinset (fun _ : Fin 1 => U) \ B_frs :=
      mem_sdiff.2 ⟨Fintype.mem_piFinset.2 fun _ => hzU, fun hmem =>
        hznotB (mem_union_left _ (mem_image.2 ⟨fun _ => z, hmem, rfl⟩))⟩
    let μ₁_avg : P₁.D → ℝ := fun u => (∑ c : Fin 2, μ₀ (sib u c)) / 2
    have hμ₁_nn : ∀ u, 0 ≤ μ₁_avg u := fun u =>
      div_nonneg (Finset.sum_nonneg fun _ _ => hμ₀_nn _) (by positivity)
    refine (frsWeightedAgr_masked_le P₁ g₁
      (evalWordFamily P₁ Φ f_c (fun _ => z)) hμ₁_nn f).trans_lt ?_
    by_contra! hnot
    obtain ⟨v, ⟨hvL, hvf, hv_agr⟩, _⟩ :=
      frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c (fun _ => z) Lfin
        (hBgood _ hz_frs).1 (hBgood _ hz_frs).2 μ₁_avg
        (fun u => by simpa only [Nat.cast_ofNat] using avg_sib_le_one sib hμ₀_le u) hτ f hf hnot
    rw [hΦ z v] at hvf
    have hvc (i : Fin p) : whirEval d (v 0) (wPt i ∘ Fin.succ) = a₀ i ∧
        whirEval d (v 1) (wPt i ∘ Fin.succ) = a₁ i := by
      by_contra! hfail
      exact hznotB (mem_union_right _ (mem_filter.2 ⟨hzU, v, hvL,
        ⟨i, or_iff_not_imp_left.2 fun h => hfail (not_ne_iff.1 h)⟩,
        fun j => hvf.symm ▸ hcon j⟩))
    have hlt := hstate0 (bundleLift 2 v) (bundleLift_mem_degreeLT v (hLdeg v hvL)) fun i => by
      rw [show bundleLift 2 v = (v 0).comp (X ^ 2) + X * (v 1).comp (X ^ 2) by
        simp [bundleLift, Fin.sum_univ_two], whirEval_fold_decomp, (hvc i).1, (hvc i).2, hsumchk i]
    have hpull := bundleFRI_pullback_weightedAgree (p := 1) P₀ P₁ hs sib hsib_inj hsib_pow
      g f_c hdecomp μ₀ hμ₀_nn v
    norm_num at hpull
    linarith

end WHIRSumcheck

end Cslib.Code.Capacity
