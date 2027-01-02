/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Client Tests for Capacity-Approaching Proximity Gaps, MDS Thresholds, and IOPP RBR Soundness

Exercises `CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity` via ordinary `module`
imports (no `import all`, no `native_decide`, zero public exports):

1. **Capacity-past-Johnson Folded-RS and multiplicity list decoding (`ZMod 1021`):** instantiates
   both `isListDecodable_multiplicityCode_capacity` (`ρ = 1/4, ε = 1/8, δ = 5/8 > 1/2`, list size
   `257`) and non-degenerate `isListDecodable_foldedRS_capacity` (`s = 99 < k = 198 < 792`,
   `ρ = 1/4, ε = 1/5, δ = 11/20 > 1/2`, list size `101`), plus exact `gw_min_folding_threshold`
   threshold sharpness (`s = 9` passes at `r = 3`, `s = 8` fails for every `1 ≤ r ≤ 8`) and the
   `k ≤ s` repetition-collapse control `multiplicityCode_blockEval_injective_of_le`.
2. **Subfield-RS & small-characteristic obstructions:** instantiates
   `not_exists_poly_proximityGap_bound_reedSolomon` (refuting `1000 * n^10 / Q`),
   `baseFieldRS_below_johnson_obstruction` on `GaloisField 3 3`,
   `reedSolomon_superpolynomial_listSize_explosion` on `GaloisField 2 4`,
   `smallChar_multiplicity_proximityGap_obstruction` (`p = 2, m = 4, d = 2, a = 1`),
   `subfieldRS_units_density_gt_const` and `smallChar_multiplicity_density_gt_const`
   (`p = 2, d = 2, m = 5, a = 1`, contrasted with the `m = 5, d = 3` vacuous additive-bound
   regime), and `smallChar_hasseDeriv_ker_ge_two` on `ZMod 17` at `k = 18` (matched failing
   control).
3. **Sharp MDS capacity threshold (`ZMod 11`, `n = 7, k = 2`):** verifies `isMDSCode_reedSolomon`,
   instantiates `mds_capacity_threshold_lower_bound` (`3 * C(7, 3) = 105 ≤ 121`, `2 * 11 ≤ 35`)
   and `mds_proximityGap_lower_bound_of_far` (`u₀ = X^2`), alongside
   `linearCode_line_proximityGap_le`.
4. **FRI, STIR, and WHIR soundness building blocks and bad-challenge bounds:** exercises
   `bundleLift_mem_degreeLT`, `whirEval_pow_two_eq_eval`, `whirEval_fold_decomp` (plus a negative
   witness showing the Lagrange hypercube basis fails to represent `f.eval (-1)`),
   `whir_constraint_badSet_card_le` with `p = 5` simultaneous constraints, odd-characteristic
   `ZMod 257` `R = 2` instantiations of `bundleFRI_pullback_weightedAgree`,
   `bundleFRI_commit_rbr_badSet_le`, `bundleFRI_multiRound_commit_rbr_sum_le` (total error `< 1`),
   `whir_constrained_sumcheck_badSet_le` (error `< 1`), `bundleFRI_final_query_soundness` (with
   concrete passing and failing consistency controls), and the STIR building blocks
   `stir_quotient_pullback`, `stir_shift_query_bound`, and `stir_degree_correction_pullback`.
5. **Crites–Stewart quotient-line, large-field, error-probability-1, and single-line MCA-vs-CA
   witnesses:** discharges all hypotheses of `critesStewart_listCounterexample_to_lineBadSet` on
   `ZMod 11`, instantiates `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca` at exponential
   field size `2 ^ |Fq| ≤ |K|`, `critesStewart_errorProbOne_affineLine` on `GaloisField 3 2` and
   `GaloisField 2 4`, and `exists_line_correlatedAgree_and_mcaBadSet_ge` on `GaloisField 2 4`
   alongside the negative control `¬HasLineCorrelatedAgreement Code2 13 15`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.ProximityGap.Capacity

open Cslib.Code Cslib.Code.Capacity Cslib.Code.FoldedRSProximityGaps Finset Polynomial

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

/-! ### 1. Capacity-Past-Johnson List Decoding & Folding Threshold Sharpness -/

/-- Sixteen distinct evaluation points `0, …, 15` in `ZMod 1021`. -/
private def dom16 : Finset (ZMod 1021) :=
  (Finset.univ : Finset (Fin 16)).image fun i => (i.val : ZMod 1021)

private theorem dom16_card : dom16.card = 16 := by
  have hinj : Function.Injective (fun i : Fin 16 => (i.val : ZMod 1021)) := by
    intro a b h
    have hmod : a.val % 1021 = b.val % 1021 := by
      have := congrArg ZMod.val h
      simpa only [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (by omega : a.val < 1021),
      Nat.mod_eq_of_lt (by omega : b.val < 1021)] at hmod
    exact Fin.ext hmod
  rw [dom16, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Concrete capacity-past-Johnson witness: `multiplicityCode dom16 1020 255` over `ZMod 1021` has
rate `ρ = 1/4`, Johnson bound `1 - √ρ = 1/2`, and is list-decodable up to radius `5/8 > 1/2` with
constant list size `257`. -/
private theorem mult_capacity_past_johnson_1021 :
    IsListDecodable (multiplicityCode dom16 1020 255 : Set (dom16 → Fin 255 → ZMod 1021))
      (5 / 8 : ℝ) 257 := by
  have hchar : ringChar (ZMod 1021) = 0 ∨ 1020 ≤ ringChar (ZMod 1021) :=
    Or.inr (by rw [ZMod.ringChar_zmod_n]; decide)
  have hksn : 1020 < 255 * dom16.card := by rw [dom16_card]; decide
  have hρε : ((1020 : ℕ) : ℝ) / (((255 : ℕ) : ℝ) * (dom16.card : ℝ)) + (1 / 8 : ℝ) < 1 := by
    rw [dom16_card]; norm_num
  have hceil1 : ⌈2 / (1 / 8 : ℝ)⌉₊ = 16 := by
    rw [show (2 : ℝ) / (1 / 8 : ℝ) = (16 : ℕ) by norm_num, Nat.ceil_natCast]
  have hceil2 : ⌈2 * ((16 - 1 : ℕ) : ℝ) / (1 / 8 : ℝ)⌉₊ = 240 := by
    rw [show 2 * ((16 - 1 : ℕ) : ℝ) / (1 / 8 : ℝ) = (240 : ℕ) by norm_num, Nat.ceil_natCast]
  have hs : ⌈2 * ((⌈2 / (1 / 8 : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (1 / 8 : ℝ)⌉₊ +
      (⌈2 / (1 / 8 : ℝ)⌉₊ - 1) ≤ 255 := by
    rw [hceil1, hceil2]
  have hld := isListDecodable_multiplicityCode_capacity (F := ZMod 1021) (D := dom16)
    (k := 1020) (s := 255) (ε := (1 / 8 : ℝ)) hchar (by decide) hksn (by norm_num) hρε hs
  have hrad : (1 : ℝ) - ((1020 : ℕ) : ℝ) / (((255 : ℕ) : ℝ) * (dom16.card : ℝ)) -
      (1 / 8 : ℝ) = 5 / 8 := by
    rw [dom16_card]; norm_num
  have hlist : 1 + ⌊(4 : ℝ) / (1 / 8 : ℝ) ^ 2⌋₊ = 257 := by
    rw [show (4 : ℝ) / (1 / 8 : ℝ) ^ 2 = (256 : ℕ) by norm_num, Nat.floor_natCast]
  rwa [hrad, hlist] at hld

/-- Exact asymptotic folding-threshold sharpness: `s = 9` beats the Johnson bound at `r = 3`,
while `s = 8` fails for every `1 ≤ r ≤ 8`. -/
private theorem gw_folding_threshold_sharp_9_vs_8 :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius 9 3 ρ) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 8 →
      ¬∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius 8 r ρ) := by
  refine ⟨(gw_min_folding_threshold (s := 9) (r := 3) (by decide) (by decide)).2
      ⟨by decide, by decide⟩, fun r hr1 hr8 => ?_⟩
  rw [gw_min_folding_threshold hr1 hr8]
  rintro ⟨_, hlt⟩
  interval_cases r <;> omega

/-- Repetition-collapse negative control on `ZMod 17`: when `k = 3 ≤ s = 4`, evaluating the Hasse
jet at a single point `α = 5` is already injective on `degreeLT (ZMod 17) 3`. -/
private theorem mult_repetition_collapse_zmod17 :
    Function.Injective fun f : Polynomial.degreeLT (ZMod 17) 3 =>
      hasseJet 4 (5 : ZMod 17) f.val :=
  multiplicityCode_blockEval_injective_of_le (F := ZMod 17) (k := 3) (s := 4) (by decide) 5

/-- Primitive-root order `orderOf (10 : ZMod 1021) = 1020`. -/
private theorem orderOf_ten_zmod1021 : orderOf (10 : ZMod 1021) = 1020 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide : (10 : ZMod 1021) ^ 1020 = 1)
    fun p hp hdvd => ?_
  have hfac : p ∣ 2 * 2 * 3 * 5 * 17 := by
    simpa only [show 2 * 2 * 3 * 5 * 17 = 1020 from rfl] using hdvd
  rcases hp.dvd_mul.1 hfac with h1 | h17
  · rcases hp.dvd_mul.1 h1 with h2 | h5
    · rcases hp.dvd_mul.1 h2 with h3 | h3'
      · rcases hp.dvd_mul.1 h3 with h2a | h2b
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2a; subst this; decide
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2b; subst this; decide
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 h3'
        subst this; decide
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 h5
      subst this; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 h17
    subst this; decide

/-- Eight coset anchors `10 ^ (99 * i)` (`i < 8`) in `ZMod 1021` for non-degenerate FRS. -/
private def frsDom8 : Finset (ZMod 1021) :=
  (Finset.univ : Finset (Fin 8)).image fun i => (10 : ZMod 1021) ^ (99 * i.val)

private theorem ten_pow_inj_1020 {a b : ℕ} (ha : a < 1020) (hb : b < 1020)
    (heq : (10 : ZMod 1021) ^ a = (10 : ZMod 1021) ^ b) : a = b :=
  pow_injOn_Iio_orderOf (x := (10 : ZMod 1021))
    (by rw [Set.mem_Iio, orderOf_ten_zmod1021]; exact ha)
    (by rw [Set.mem_Iio, orderOf_ten_zmod1021]; exact hb) heq

private theorem frsDom8_card : frsDom8.card = 8 := by
  have hinj : Function.Injective fun i : Fin 8 => (10 : ZMod 1021) ^ (99 * i.val) := fun a b h =>
    Fin.ext (by
      have := ten_pow_inj_1020 (by omega : 99 * a.val < 1020) (by omega : 99 * b.val < 1020) h
      omega)
  rw [frsDom8, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Non-degenerate Folded RS parameters on `ZMod 1021`: `s = 99 < k = 198 < s * n = 792`,
rate `ρ = 1/4`. -/
private def frsParams1021 : FRSParams (ZMod 1021) where
  s := 99
  k := 198
  γ := 10
  D := frsDom8
  hs := by decide
  hk := by decide
  hγ := by decide
  hD := Finset.card_pos.1 (by rw [frsDom8_card]; decide)
  hpow := fun a b h => Fin.ext (ten_pow_inj_1020 (by omega) (by omega) h)
  horb := fun p q h => by
    obtain ⟨ip, -, hip⟩ := Finset.mem_image.1 p.1.property
    obtain ⟨iq, -, hiq⟩ := Finset.mem_image.1 q.1.property
    have hpow : (10 : ZMod 1021) ^ (p.2.val + 99 * ip.val) =
        (10 : ZMod 1021) ^ (q.2.val + 99 * iq.val) := by
      simpa only [← hip, ← hiq, pow_add] using h
    have heq := ten_pow_inj_1020
      (by have := p.2.isLt; have := ip.isLt; omega)
      (by have := q.2.isLt; have := iq.isLt; omega) hpow
    have hmod : p.2.val = q.2.val := by have := p.2.isLt; have := q.2.isLt; omega
    have hdiv : ip.val = iq.val := by omega
    exact Prod.ext (Subtype.ext (hip.symm.trans (by rw [hdiv, hiq]))) (Fin.ext hmod)
  hzero := fun h0 => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
    exact pow_ne_zero _ (by decide : (10 : ZMod 1021) ≠ 0) hi

/-- Concrete capacity-past-Johnson Folded RS witness: `foldedRS frsParams1021` (`s = 99 < k = 198
< 792`, rate `ρ = 1/4`, `ε = 1/5`) is list-decodable up to radius `11/20 > 1/2 = 1 - √ρ` with
constant list size `101`. -/
private theorem frs_capacity_past_johnson_1021 :
    (1 : ℝ) - Real.sqrt (1 / 4 : ℝ) < 11 / 20 ∧
    IsListDecodable
      (foldedRS frsParams1021 : Set (frsParams1021.D → Fin frsParams1021.s → ZMod 1021))
      (11 / 20 : ℝ) 101 := by
  have hsqrt : (1 : ℝ) - Real.sqrt (1 / 4 : ℝ) < 11 / 20 := by
    have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hksn : frsParams1021.k < frsParams1021.s * frsParams1021.D.card := by
    change 198 < 99 * frsDom8.card; rw [frsDom8_card]; decide
  have hρε : (frsParams1021.k : ℝ) / ((frsParams1021.s : ℝ) * frsParams1021.D.card) +
      (1 / 5 : ℝ) < 1 := by
    change (198 : ℝ) / ((99 : ℝ) * frsDom8.card) + (1 / 5 : ℝ) < 1
    rw [frsDom8_card]; norm_num
  have hceil1 : ⌈2 / (1 / 5 : ℝ)⌉₊ = 10 := by
    rw [show (2 : ℝ) / (1 / 5 : ℝ) = (10 : ℕ) by norm_num, Nat.ceil_natCast]
  have hceil2 : ⌈2 * ((10 - 1 : ℕ) : ℝ) / (1 / 5 : ℝ)⌉₊ = 90 := by
    rw [show 2 * ((10 - 1 : ℕ) : ℝ) / (1 / 5 : ℝ) = (90 : ℕ) by norm_num, Nat.ceil_natCast]
  have hs : ⌈2 * ((⌈2 / (1 / 5 : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (1 / 5 : ℝ)⌉₊ +
      (⌈2 / (1 / 5 : ℝ)⌉₊ - 1) ≤ frsParams1021.s := by
    rw [hceil1, hceil2]; decide
  have hld := isListDecodable_foldedRS_capacity frsParams1021 (ε := (1 / 5 : ℝ))
    hksn (by norm_num) hρε hs
  have hrad : (1 : ℝ) - (frsParams1021.k : ℝ) / ((frsParams1021.s : ℝ) * frsParams1021.D.card) -
      (1 / 5 : ℝ) = 11 / 20 := by
    change (1 : ℝ) - (198 : ℝ) / ((99 : ℝ) * frsDom8.card) - (1 / 5 : ℝ) = 11 / 20
    rw [frsDom8_card]; norm_num
  have hlist : 1 + ⌊(4 : ℝ) / (1 / 5 : ℝ) ^ 2⌋₊ = 101 := by
    rw [show (4 : ℝ) / (1 / 5 : ℝ) ^ 2 = (100 : ℕ) by norm_num, Nat.floor_natCast]
  exact ⟨hsqrt, by rwa [hrad, hlist] at hld⟩

/-! ### 2. Subfield-RS Refutation, Base-Field Failure, List Explosion, and Small-Char Collapse -/

/-- Exact Gaussian binomial bound `2 ^ 4 < gaussianBinom 2 4 2`. -/
private theorem gaussianBinom_two_four_two :
    2 ^ (2 * (4 - 2)) < gaussianBinom 2 4 2 :=
  pow_lt_gaussianBinom (p := 2) (m := 4) (s := 2) (by decide) (by decide)

/-- Concrete unconditional refutation of the polynomial-field Reed–Solomon proximity-gap bound
`1000 * n^10 / Q` past the Johnson bound. -/
private theorem refute_poly_rs_bound_concrete :
    ∃ (F ι : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype ι)
      (α : ι → F) (_ : Function.Injective α) (k : ℕ) (u₀ u₁ : ι → F) (δ : ℝ),
      0 < k ∧ k < Fintype.card ι ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card ι) < δ ∧ δ < 1 - (k : ℝ) / Fintype.card ι ∧
      IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → F)) u₀ u₁ k ∧
      (1000 : ℝ) * (Fintype.card ι : ℝ) ^ 10 / (Fintype.card F : ℝ) <
        (Nat.card {z : F // ∃ v ∈ reedSolomon α k,
          (hammingDist (fun i => u₀ i + z * u₁ i) v : ℝ) ≤ δ * Fintype.card ι} : ℝ) /
          (Fintype.card F : ℝ) :=
  not_exists_poly_proximityGap_bound_reedSolomon 10 (fun _ _ => 1000)

/-- Concrete base-field (`d = 1`) failure strictly below the Johnson bound on `GaloisField 3 3`. -/
private theorem baseField_below_johnson_gf27 :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
    let u₀ : GaloisField 3 3 → GaloisField 3 3 := fun x => x ^ (3 ^ 2)
    let u₁ : GaloisField 3 3 → GaloisField 3 3 := fun x => x ^ (3 ^ 1)
    IsCorrelatedAgreeLe
      (reedSolomon (id : GaloisField 3 3 → GaloisField 3 3) 2 :
        Set (GaloisField 3 3 → GaloisField 3 3)) u₀ u₁ 3 ∧
    (1 : ℝ) - 1 / (3 : ℝ) < 1 - Real.sqrt ((2 : ℝ) / (3 ^ 3 : ℝ)) ∧
    (3 ^ 3 - 1) / (3 - 1) ≤
      Nat.card {z : GaloisField 3 3 //
        ∃ v ∈ reedSolomon (id : GaloisField 3 3 → GaloisField 3 3) 2,
          hammingDist (fun x => u₀ x + z * u₁ x) v ≤ 3 ^ 3 - 3 ^ 2} := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 3 (by decide)
  have h := baseFieldRS_below_johnson_obstruction (p := 3) (m := 3) (Fq := GaloisField 3 3)
    (by decide) (by decide) hcard
  simpa only [show 3 - 3 = 0 from rfl, pow_zero, show 1 + 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl, pow_one, show 3 - 1 = 2 from rfl, Nat.cast_ofNat] using h

/-- Concrete superpolynomial list-size explosion witness over `GaloisField 2 4`. -/
private theorem listSize_explosion_gf16 :
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
    let u : GaloisField 2 4 → GaloisField 2 4 := fun x => x ^ (2 ^ 2)
    ∃ L : Finset (GaloisField 2 4 → GaloisField 2 4),
      2 ^ (2 * (4 - 2)) < L.card ∧
      ∀ v ∈ L, v ∈ reedSolomon (algebraMap (GaloisField 2 4) (GaloisField 2 4)) 3 ∧
        hammingDist u v ≤ 2 ^ 4 - 2 ^ 2 := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 4 (by decide)
  obtain ⟨hgt, _, L, hLcard, hLmem⟩ := reedSolomon_superpolynomial_listSize_explosion
    (p := 2) (m := 4) (Fq := GaloisField 2 4) (K := GaloisField 2 4) (by decide) hcard
  refine ⟨L, hgt.trans_le hLcard, ?_⟩
  simpa only [show 4 / 2 = 2 from rfl, show 2 - 1 = 1 from rfl, pow_one,
    show 2 + 1 = 3 from rfl, Algebra.algebraMap_self, RingHom.id_apply] using hLmem

/-- Matched failing control over `ZMod 17` at `k = 18`: order-1 Hasse kernel has dimension `≥ 2`. -/
private theorem hasse_ker_collapse_zmod17 :
    let D1 : Polynomial.degreeLT (ZMod 17) 18 →ₗ[ZMod 17] (ZMod 17)[X] :=
      (Polynomial.hasseDeriv 1).comp (Polynomial.degreeLT (ZMod 17) 18).subtype
    2 ≤ Module.finrank (ZMod 17) (LinearMap.ker D1) :=
  smallChar_hasseDeriv_ker_ge_two (p := 17) (k := 18) (F := ZMod 17) (by decide)

/-- Non-vacuity check for `smallChar_multiplicity_proximityGap_obstruction` at
`p = 2, m = 4, d = 2, a = 1` (`s = 2, k = 4, |D| = 16, Q = 256`). -/
private theorem smallChar_mult_obstruction_gf16_nonvacuous :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Field FQ) (_ : Fintype Fq) (_ : Fintype FQ)
      (_ : DecidableEq FQ) (_ : CharP Fq 2) (_ : CharP FQ 2) (_ : Algebra Fq FQ)
      (ω : FQ),
      let D : Finset FQ := Finset.univ.image (algebraMap Fq FQ)
      let u₀p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (4 - 1 - j.val))
      let u₁p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (4 - 2 - j.val))
      let u₀ : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ 2) else 0
      let u₁ : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ 2) else 0
      IsCorrelatedAgreeLe (multiplicityCode D 4 2 : Set (D → Fin 2 → FQ)) u₀ u₁ 2 ∧
      gaussianBinom 2 4 2 ≤
        Nat.card {z : FQ // ∃ v ∈ multiplicityCode D 4 2,
          hammingDist (fun x j => u₀ x j + z * u₁ x j) v ≤ 12} + 15 := by
  classical
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hq, _, hb⟩ :=
    exists_finiteField_powerBasis 2 4 2 (by decide) (by decide)
  let _ : DecidableEq FQ := Classical.decEq FQ
  have h := smallChar_multiplicity_proximityGap_obstruction (p := 2) (m := 4) (d := 2) (a := 1)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) hq ω b hb
  exact ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ω, h⟩

private theorem nat_card_pos_of_pos_lt_div {α : Type*} [Fintype α] [Nonempty α] {p : α → Prop}
    {B : ℝ} (hB : 0 < B)
    (h : B < (Nat.card {x : α // p x} : ℝ) / (Fintype.card α : ℝ)) :
    0 < Nat.card {x : α // p x} := by
  have hpos : (0 : ℝ) < (Nat.card {x : α // p x} : ℝ) / (Fintype.card α : ℝ) := hB.trans h
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact Nat.cast_pos.1 (by rwa [lt_div_iff₀ hcard, zero_mul] at hpos)

-- Concrete positive-density witness for both `subfieldRS_units_density_gt_const` and
-- `smallChar_multiplicity_density_gt_const` at `p = 2, d = 2, m = 5, a = 1` (`d ^ 2 + 1 = 5 ≤ m`,
-- `d + a + 1 = 4 ≤ m`), proving strictly positive density `> 1 / 32` and `0 < Nat.card S` for both
-- constructions.
example :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Field FQ) (_ : Fintype Fq) (_ : Fintype FQ)
      (_ : DecidableEq Fq) (_ : DecidableEq FQ) (_ : CharP Fq 2) (_ : CharP FQ 2)
      (_ : Algebra Fq FQ) (ω : FQ),
      let u₀p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (5 - 1 - j.val))
      let u₁p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (5 - 2 - j.val))
      let αu : Fqˣ → FQ := fun x => algebraMap Fq FQ (x : Fq)
      let D : Finset FQ := univ.image (algebraMap Fq FQ)
      let u₀m : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ 2) else 0
      let u₁m : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ 2) else 0
      0 < Nat.card {z : FQ // ∃ v ∈ reedSolomon αu 4,
        hammingDist (fun x => (u₀p + C z * u₁p).eval (αu x)) v ≤ 24} ∧
      0 < Nat.card {z : FQ // ∃ v ∈ multiplicityCode D 8 2,
        hammingDist (fun x j => u₀m x j + z * u₁m x j) v ≤ 24} := by
  classical
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hq, _, hb⟩ :=
    exists_finiteField_powerBasis 2 5 2 (by decide) (by decide)
  let _ : DecidableEq Fq := Classical.decEq Fq
  let _ : DecidableEq FQ := Classical.decEq FQ
  have hu := subfieldRS_units_density_gt_const (p := 2) (m := 5) (d := 2)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) hq ω b hb
  have hm := smallChar_multiplicity_density_gt_const (p := 2) (m := 5) (d := 2) (a := 1)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) (by decide) hq ω b hb
  have hpos : (0 : ℝ) < (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ (2 ^ 2 + 1) := by norm_num
  exact ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ω,
    nat_card_pos_of_pos_lt_div hpos hu,
    nat_card_pos_of_pos_lt_div hpos hm⟩

-- Contrast with the vacuous additive-bound regime `p = 2, d = 3, m = 5, a = 1`: both
-- `d + 2 ≤ m` and `d + a + 1 ≤ m` hold, yet `m < d ^ 2 + 1` and
-- `gaussianBinom 2 5 3 = 155 < 1023 = (2 ^ 5) ^ (3 - 1) - 1`, so the additive inequality alone is
-- satisfied even when `Nat.card S = 0`.
example :
    3 + 2 ≤ 5 ∧ 3 + 1 + 1 ≤ 5 ∧ ¬ (3 ^ 2 + 1 ≤ 5) ∧
    gaussianBinom 2 5 3 < (2 ^ 5) ^ (3 - 1) - 1 ∧
    gaussianBinom 2 5 3 ≤ 0 + ((2 ^ 5) ^ (3 - 1) - 1) := by
  decide

/-! ### 3. Sharp MDS Capacity Threshold (`ZMod 11`, `n = 7, k = 2`) -/

/-- Seven distinct evaluation points `0, …, 6` in `ZMod 11`. -/
private def points7 : Fin 7 → ZMod 11 := fun i => (i.val : ZMod 11)

private theorem points7_inj : Function.Injective points7 := by decide

private theorem rs_zmod11_7_2_isMDS : IsMDSCode (reedSolomon points7 2) 2 :=
  isMDSCode_reedSolomon points7_inj (by decide)

/-- Concrete instantiation of `mds_capacity_threshold_lower_bound` on `[7, 2]_{11}` Reed–Solomon:
`3 * C(7, 3) = 105 ≤ 121 = 11^2` and `2 * 11 = 22 ≤ 35 = C(7, 3)` yield an affine line with
`CA ≤ 2` and close-scalar fraction `≥ 1/2` at exact capacity `δ = 4/7`. -/
private theorem mds_capacity_lower_bound_zmod11 :
    ∃ u₀ u₁ : Fin 7 → ZMod 11,
      IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 2 ∧
      (1 : ℝ) / 2 ≤
        (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) := by
  have h := mds_capacity_threshold_lower_bound rs_zmod11_7_2_isMDS
    (by decide) (by decide) (by decide)
  simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, show 7 - (2 + 1) = 4 from rfl] using h

/-- Matching universal linear-code upper bound on `[7, 2]_{11}` Reed–Solomon at `a = 6` (`≤ 7`). -/
private theorem linear_upper_bound_zmod11 (u₀ u₁ : Fin 7 → ZMod 11)
    (hCA : IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 5) :
    Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
      hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 1} ≤ 7 := by
  have h := linearCode_line_proximityGap_le (reedSolomon points7 2) (a := 6)
    (by decide) (by decide) u₀ u₁ hCA
  simpa only [Fintype.card_fin, show 7 - 6 = 1 from rfl,
    show Nat.choose 7 6 = 7 from by decide] using h

/-- Concrete fixed-far-basepoint MDS lower bound on `[7, 2]_{11}` Reed–Solomon with `u₀ = X^2`. -/
private theorem mds_far_basepoint_zmod11 :
    let u₀ : Fin 7 → ZMod 11 := fun i => (points7 i) ^ 2
    ∃ u₁ : Fin 7 → ZMod 11,
      IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 2 ∧
      (1 - 1 / (11 : ℝ)) * (((35 : ℝ) / 11) / ((35 : ℝ) / 11 + 1)) <
        (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) ∧
      (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
        hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) ≤ 1 - 1 / (11 : ℝ) := by
  intro u₀
  have hfar : ∀ v ∈ reedSolomon points7 2, 7 - (2 + 1) < hammingDist u₀ v := by
    intro v hv
    obtain ⟨f, hfdeg, rfl⟩ := mem_reedSolomon.1 hv
    let H : (ZMod 11)[X] := X ^ 2 - f
    have hHne : H ≠ 0 := fun h0 => by
      have := Polynomial.degree_X_pow (R := ZMod 11) 2 ▸ sub_eq_zero.1 h0 ▸ hfdeg
      exact lt_irrefl _ this
    have hHdeg : H.natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · by_cases hf0 : f = 0
        · rw [hf0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; decide
        · rw [Polynomial.natDegree_X_pow]; exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hfdeg
    have hsub : (Finset.univ.filter fun i : Fin 7 => u₀ i = f.eval (points7 i)).image points7 ⊆
        H.roots.toFinset := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hHne).2 ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        sub_eq_zero]
      exact (Finset.mem_filter.1 hi).2
    have hle : (Finset.univ.filter fun i : Fin 7 => u₀ i = f.eval (points7 i)).card ≤ 2 :=
      calc _ = ((Finset.univ.filter fun i : Fin 7 =>
            u₀ i = f.eval (points7 i)).image points7).card :=
            (Finset.card_image_of_injective _ points7_inj).symm
        _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ H.roots.card := Multiset.toFinset_card_le _
        _ ≤ H.natDegree := Polynomial.card_roots' H
        _ = 2 := hHdeg
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
      (fun i => u₀ i = f.eval (points7 i))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    rw [hammingDist]; simp only [ne_eq]; omega
  have h := mds_proximityGap_lower_bound_of_far (t := 1) rs_zmod11_7_2_isMDS le_rfl (by decide)
    u₀ (by simpa only [Fintype.card_fin] using hfar)
  simpa only [Fintype.card_fin, ZMod.card, mdsOverlapBound_one, pow_one,
    show Nat.choose 7 3 = 35 from by decide, Nat.cast_ofNat, show 7 - (2 + 1) = 4 from rfl] using h

/-! ### 4. Bundle-Preserving FRI, STIR, and WHIR Building Blocks and Bad-Challenge Bounds -/

private theorem bundleLift_degree_test (v : Fin 2 → (ZMod 17)[X])
    (hv : ∀ c, v c ∈ Polynomial.degreeLT (ZMod 17) 4) :
    bundleLift 2 v ∈ Polynomial.degreeLT (ZMod 17) 8 := by
  simpa only [show 2 * 4 = 8 from rfl] using bundleLift_mem_degreeLT v hv

-- Positive WHIR monomial multilinear witnesses (`whirEval_pow_two_eq_eval` and exact linear-fold
-- correspondence) paired with a negative witness showing the Lagrange hypercube basis over monomial
-- coefficients fails to represent `f.eval (-1)`.
example (ζ : ℚ) (f₀ f₁ : (ZMod 17)[X]) (z : ZMod 17) (w' : Fin 2 → ZMod 17) :
    let f : ℚ[X] := 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3
    whirEval 2 f ![ζ, ζ ^ 2] = f.eval ζ ∧
    whirEval 3 (bundleLift 2 ![f₀, f₁]) (Fin.cons z w') =
      whirEval 2 (f₀ + C z * f₁) w' ∧
    ∀ (c : ℚ) (w : Fin 1 → ℚ),
      ∃ g : ℚ[X], g ∈ Polynomial.degreeLT ℚ 2 ∧
        g.eval (-1) ≠ c * ∑ b : Fin 1 → Bool,
          g.coeff (∑ j : Fin 1, if b j then 2 ^ j.val else 0) *
            ∏ j : Fin 1, if b j then w j else 1 - w j := by
  intro f
  have hdeg : f.degree < ((2 ^ 2 : ℕ) : WithBot ℕ) := by
    dsimp only [f]
    compute_degree!
  have hpow : whirEval 2 f ![ζ, ζ ^ 2] = f.eval ζ := by
    have hpt : (![ζ, ζ ^ 2] : Fin 2 → ℚ) = fun j : Fin 2 => ζ ^ (2 ^ j.val) := by
      funext j
      fin_cases j
      · simp
      · simp
    rw [hpt]
    exact whirEval_pow_two_eq_eval 2 hdeg ζ
  have hfold : whirEval 3 (bundleLift 2 ![f₀, f₁]) (Fin.cons z w') =
      whirEval 2 (f₀ + C z * f₁) w' := by
    have hlift : bundleLift 2 ![f₀, f₁] = f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2) := by
      simp [bundleLift, Fin.sum_univ_two]
    have hsucc : Fin.cons z w' ∘ Fin.succ = w' := by
      ext i
      simp
    rw [hlift, whirEval_fold_decomp, hsucc, Fin.cons_zero, ← Polynomial.smul_eq_C_mul]
    change whirEvalLinear 2 w' f₀ + z * whirEvalLinear 2 w' f₁ =
      whirEvalLinear 2 w' (f₀ + z • f₁)
    rw [map_add, map_smul, smul_eq_mul]
  refine ⟨hpow, hfold, fun c w => ?_⟩
  have hlag (g : ℚ[X]) : (∑ b : Fin 1 → Bool,
      g.coeff (∑ j : Fin 1, if b j then 2 ^ j.val else 0) *
        ∏ j : Fin 1, if b j then w j else 1 - w j) =
      g.coeff 0 * (1 - w 0) + g.coeff 1 * w 0 := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b => g.coeff (if b then 1 else 0) * if b then w 0 else 1 - w 0)
      (fun b => by
      rw [Fin.sum_univ_one, Fin.prod_univ_one]
      simp), Fintype.sum_bool]
    simp [add_comm]
  by_cases hc : c = 0
  · refine ⟨1, Polynomial.mem_degreeLT.2 (by simp), ?_⟩
    simp [hc]
  · by_cases h1 : c * (1 - w 0) = 1
    · refine ⟨X, Polynomial.mem_degreeLT.2 (by
        rw [Polynomial.degree_X]
        decide), ?_⟩
      rw [hlag, Polynomial.eval_X]
      simp only [coeff_X, zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add]
      intro heq
      exact hc (by linarith)
    · refine ⟨1, Polynomial.mem_degreeLT.2 (by simp), ?_⟩
      rw [hlag, Polynomial.eval_one]
      simp only [coeff_one, ↓reduceIte, one_ne_zero, zero_mul, one_mul, add_zero]
      exact fun h => h1 h.symm

private theorem whir_five_constraints_independent_of_p
    (w : Fin 5 → Fin 3 → ZMod 17) (a₀ a₁ : Fin 5 → ZMod 17)
    (Lfin : Finset (Fin 2 → (ZMod 17)[X])) (U : Finset (ZMod 17)) :
    (U.filter fun z => ∃ g ∈ Lfin,
      (∃ t : Fin 5, whirEvalLinear 3 (w t) (g 0) ≠ a₀ t ∨
        whirEvalLinear 3 (w t) (g 1) ≠ a₁ t) ∧
      (∀ t : Fin 5, whirEvalLinear 3 (w t) (g 0 + C z * g 1) = a₀ t + z * a₁ t)).card ≤
      Lfin.card :=
  whir_constraint_badSet_card_le (fun t => whirEvalLinear 3 (w t)) a₀ a₁ Lfin U

/-- Primitive root order `orderOf (3 : ZMod 257) = 256` for odd-characteristic `R = 2` folding. -/
private theorem orderOf_three_zmod257 : orderOf (3 : ZMod 257) = 256 :=
  orderOf_eq_prime_pow (x := (3 : ZMod 257)) (p := 2) (n := 7) (by decide) (by decide)

private theorem three_pow_inj_256 {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (heq : (3 : ZMod 257) ^ a = (3 : ZMod 257) ^ b) : a = b :=
  pow_injOn_Iio_orderOf (x := (3 : ZMod 257))
    (by
      rw [Set.mem_Iio, orderOf_three_zmod257]
      exact ha)
    (by
      rw [Set.mem_Iio, orderOf_three_zmod257]
      exact hb) heq

/-- Coset anchor domain `D_r = {3 ^ (32 * 2^r * i) | i < 2^(3 - r)}` in `ZMod 257`. -/
private def dom257 (r : Fin 3) : Finset (ZMod 257) :=
  (Finset.univ : Finset (Fin (2 ^ (3 - r.val)))).image fun i =>
    (3 : ZMod 257) ^ (32 * 2 ^ r.val * i.val)

private theorem dom257_inj (r : Fin 3) :
    Function.Injective fun i : Fin (2 ^ (3 - r.val)) =>
      (3 : ZMod 257) ^ (32 * 2 ^ r.val * i.val) := fun a b h => by
  have ha : 32 * 2 ^ r.val * a.val < 256 := by
    have hlt := a.isLt
    fin_cases r <;> dsimp at hlt ⊢ <;> omega
  have hb : 32 * 2 ^ r.val * b.val < 256 := by
    have hlt := b.isLt
    fin_cases r <;> dsimp at hlt ⊢ <;> omega
  have heq := three_pow_inj_256 ha hb h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 32 * 2 ^ r.val) heq)

private theorem dom257_card (r : Fin 3) : (dom257 r).card = 2 ^ (3 - r.val) := by
  rw [dom257, Finset.card_image_of_injective _ (dom257_inj r), Finset.card_univ, Fintype.card_fin]

private theorem frsParams257_hD (r : Fin 3) : (dom257 r).Nonempty :=
  Finset.card_pos.1 (dom257_card r ▸ Nat.one_le_two_pow)

private theorem frsParams257_hpow (r : Fin 3) :
    Function.Injective
      (fun j : Fin (2 ^ (2 - r.val)) => ((3 : ZMod 257) ^ (2 ^ r.val)) ^ j.val) := by
  intro a b h
  have h1 : (3 : ZMod 257) ^ (2 ^ r.val * a.val) = (3 : ZMod 257) ^ (2 ^ r.val * b.val) := by
    simpa only [← pow_mul] using h
  have ha : 2 ^ r.val * a.val < 256 := by
    have hlt := a.isLt
    fin_cases r <;> dsimp at hlt ⊢ <;> omega
  have hb : 2 ^ r.val * b.val < 256 := by
    have hlt := b.isLt
    fin_cases r <;> dsimp at hlt ⊢ <;> omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r.val)
    (three_pow_inj_256 ha hb h1))

private theorem frsParams257_horb (r : Fin 3) :
    Function.Injective (fun p : (dom257 r) × Fin 4 =>
      ((3 : ZMod 257) ^ (2 ^ r.val)) ^ p.2.val * (p.1 : ZMod 257)) := by
  intro p q h
  obtain ⟨ip, -, hip⟩ := Finset.mem_image.1 p.1.property
  obtain ⟨iq, -, hiq⟩ := Finset.mem_image.1 q.1.property
  have h1 : (3 : ZMod 257) ^ (2 ^ r.val * p.2.val + 32 * 2 ^ r.val * ip.val) =
      (3 : ZMod 257) ^ (2 ^ r.val * q.2.val + 32 * 2 ^ r.val * iq.val) := by
    simpa only [← hip, ← hiq, ← pow_mul, ← pow_add] using h
  have hp_lt : 2 ^ r.val * p.2.val + 32 * 2 ^ r.val * ip.val < 256 := by
    have h2 := p.2.isLt
    have hi := ip.isLt
    fin_cases r <;> dsimp at h2 hi ⊢ <;> omega
  have hq_lt : 2 ^ r.val * q.2.val + 32 * 2 ^ r.val * iq.val < 256 := by
    have h2 := q.2.isLt
    have hi := iq.isLt
    fin_cases r <;> dsimp at h2 hi ⊢ <;> omega
  have heq := three_pow_inj_256 hp_lt hq_lt h1
  have h2 : p.2.val = q.2.val := by
    have h2p := p.2.isLt
    have h2q := q.2.isLt
    fin_cases r <;> dsimp at heq h2p h2q ⊢ <;> omega
  have hi : ip.val = iq.val := by
    fin_cases r <;> dsimp at heq h2 ⊢ <;> omega
  exact Prod.ext (Subtype.ext (hip.symm.trans (by rw [hi, hiq]))) (Fin.ext h2)

private theorem frsParams257_hzero (r : Fin 3) : (0 : ZMod 257) ∉ dom257 r := fun h0 => by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
  exact pow_ne_zero _ (by decide : (3 : ZMod 257) ≠ 0) hi

/-- 3-level (`R = 2`) odd-characteristic Folded-RS folding schedule over `ZMod 257`:
`s = 4`, `n = [8, 4, 2]`, `k = [4, 2, 1]`, `γ = [3, 3^2, 3^4]`. -/
private def frsParams257 (r : Fin 3) : FRSParams (ZMod 257) where
  s := 4
  k := 2 ^ (2 - r.val)
  γ := (3 : ZMod 257) ^ (2 ^ r.val)
  D := dom257 r
  hs := by decide
  hk := Nat.one_le_two_pow
  hγ := pow_ne_zero _ (by decide)
  hD := frsParams257_hD r
  hpow := frsParams257_hpow r
  horb := frsParams257_horb r
  hzero := frsParams257_hzero r

/-- Equivalence `Fin (2 ^ (3 - r)) ≃ (frsParams257 r).D` indexing anchors by exponent. -/
private noncomputable def dom257Equiv (r : Fin 3) :
    Fin (2 ^ (3 - r.val)) ≃ (frsParams257 r).D :=
  Equiv.ofBijective
    (fun i => ⟨(3 : ZMod 257) ^ (32 * 2 ^ r.val * i.val),
      Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h => dom257_inj r (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨i, rfl⟩⟩

/-- Binary sibling map for round `i : Fin 2` of the `ZMod 257` folding schedule. -/
private noncomputable def sib257 (i : Fin 2) (u : (frsParams257 i.succ).D) (c : Fin 2) :
    (frsParams257 i.castSucc).D :=
  dom257Equiv i.castSucc ⟨((dom257Equiv i.succ).symm u).val + c.val * 2 ^ (3 - i.succ.val), by
    have hu := ((dom257Equiv i.succ).symm u).isLt
    have hc := c.isLt
    fin_cases i <;> dsimp at hu hc ⊢ <;> omega⟩

private theorem sib257_inj (i : Fin 2) :
    Function.Injective (fun q : (frsParams257 i.succ).D × Fin 2 => sib257 i q.1 q.2) := by
  rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
  have hval := congrArg Fin.val ((dom257Equiv i.castSucc).injective h)
  have hu₁ := ((dom257Equiv i.succ).symm u₁).isLt
  have hu₂ := ((dom257Equiv i.succ).symm u₂).isLt
  have hc₁ := c₁.isLt
  have hc₂ := c₂.isLt
  have hpair : ((dom257Equiv i.succ).symm u₁).val = ((dom257Equiv i.succ).symm u₂).val ∧
      c₁.val = c₂.val := by
    fin_cases i <;> dsimp at hval hu₁ hu₂ hc₁ hc₂ ⊢ <;> omega
  exact Prod.ext ((dom257Equiv i.succ).symm.injective (Fin.ext hpair.1)) (Fin.ext hpair.2)

private theorem sib257_pow (i : Fin 2) (u : (frsParams257 i.succ).D) (c : Fin 2)
    (j : Fin (frsParams257 i.succ).s) :
    ((frsParams257 i.castSucc).γ ^ j.val * (sib257 i u c : ZMod 257)) ^ 2 =
      (frsParams257 i.succ).γ ^ j.val * (u : ZMod 257) := by
  set idx := (dom257Equiv i.succ).symm u
  have hu_val : (u : ZMod 257) = (3 : ZMod 257) ^ (32 * 2 ^ i.succ.val * idx.val) :=
    congrArg Subtype.val ((dom257Equiv i.succ).apply_symm_apply u).symm
  have hsib_val : (sib257 i u c : ZMod 257) =
      (3 : ZMod 257) ^ (32 * 2 ^ i.castSucc.val * (idx.val + c.val * 2 ^ (3 - i.succ.val))) := rfl
  rw [hu_val, hsib_val]
  have h3_256 : (3 : ZMod 257) ^ 256 = 1 := by decide
  change (((3 : ZMod 257) ^ 2 ^ i.castSucc.val) ^ j.val * _) ^ 2 =
    ((3 : ZMod 257) ^ 2 ^ i.succ.val) ^ j.val * _
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hexp :
      2 ^ i.castSucc.val * (j.val * 2) +
        32 * 2 ^ i.castSucc.val * (idx.val + c.val * 2 ^ (3 - i.succ.val)) * 2 =
      (2 ^ i.succ.val * j.val + 32 * 2 ^ i.succ.val * idx.val) + 256 * c.val := by
    fin_cases i <;> dsimp <;> ring
  rw [hexp, pow_add, pow_mul, h3_256, one_pow, mul_one]

private noncomputable def linFamily257_φ : Fin 2 → MvPolynomial (Fin 1) (ZMod 257) :=
  Fin.cases 1 (fun _ : Fin 1 => MvPolynomial.X (0 : Fin 1))

private theorem linFamily257_lindep : LinearIndependent (ZMod 257) linFamily257_φ :=
  Fintype.linearIndependent_iff.2 fun c hc b => by
    have h0 : c 0 = 0 := by
      simpa [linFamily257_φ, Fin.sum_univ_succ, MvPolynomial.smul_eq_C_mul] using
        congrArg (MvPolynomial.eval (0 : Fin 1 → ZMod 257)) hc
    cases b using Fin.cases with
    | zero => exact h0
    | succ i =>
      fin_cases i
      simpa [linFamily257_φ, Fin.sum_univ_succ, MvPolynomial.smul_eq_C_mul, h0] using
        congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ZMod 257))) hc

private theorem linFamily257_deg_le (b : Fin 2) : (linFamily257_φ b).totalDegree ≤ 1 := by
  cases b using Fin.cases
  · simp [linFamily257_φ]
  · simp [linFamily257_φ, MvPolynomial.totalDegree_X]

/-- Standard linear folding polynomial family `Φ(z) = (1, z)` over `ZMod 257`. -/
private noncomputable def linFamily257 : PolyFamily (ZMod 257) 1 1 1 where
  φ := linFamily257_φ
  lindep := linFamily257_lindep
  deg_le := linFamily257_deg_le

private theorem evalPolyTuple_linFamily257 (z : ZMod 257) (v : Fin 2 → (ZMod 257)[X]) :
    evalPolyTuple linFamily257 v (fun _ => z) = v 0 + C z * v 1 := by
  rw [evalPolyTuple, Fin.sum_univ_two]
  change C (MvPolynomial.eval (fun _ => z) 1) * v 0 +
    C (MvPolynomial.eval (fun _ => z) (MvPolynomial.X 0)) * v 1 = v 0 + C z * v 1
  simp

/-- Exact error numerators for rounds `0` and `1` of the `ZMod 257` `R = 2` schedule (`r = 2`). -/
private theorem frsMutualErrorNum_257_rounds :
    frsMutualErrorNum 4 2 4 2 3 1 1 = 987 / 11 ∧
    frsMutualErrorNum 2 1 4 2 2 1 1 = 19 := by
  have h1 : frsMutualErrorNum 4 2 4 2 3 1 1 = 987 / 11 := by
    have hmstar : MStar 2 4 (gwDMax 2 2) = 1 / 4 := by
      unfold MStar gwDMax
      norm_num
    have hfloor :
        ⌊((4 : ℝ) - MStar 2 4 (gwDMax 2 2)) / ((3 : ℝ) - MStar 2 4 (gwDMax 2 2))⌋₊ = 1 := by
      rw [hmstar]
      exact Nat.floor_eq_iff (by norm_num) |>.2 (by norm_num)
    have hiks : errIKS 4 2 4 2 3 1 1 = 976 / 11 := by
      unfold errIKS sigmaIKS gwBZ gwDZ gwD1 gwDMax
      rw [show MStar 2 4 (min (2 - 1) 2) = 1 / 4 from hmstar]
      norm_num
    have hpts : errPts 4 2 4 2 3 1 = 976 / 11 := by
      unfold errPts sigmaPts gwBZ gwDZ gwD1 gwDMax
      norm_num
    unfold frsMutualErrorNum
    simp only [Nat.cast_ofNat]
    rw [hfloor, hiks, hpts, min_self]
    norm_num
  have h2 : frsMutualErrorNum 2 1 4 2 2 1 1 = 19 := by
    have hmstar : MStar 1 4 (gwDMax 1 2) = 0 := by
      unfold MStar gwDMax
      norm_num
    have hfloor :
        ⌊((2 : ℝ) - MStar 1 4 (gwDMax 1 2)) / ((2 : ℝ) - MStar 1 4 (gwDMax 1 2))⌋₊ = 1 := by
      rw [hmstar]
      exact Nat.floor_eq_iff (by norm_num) |>.2 (by norm_num)
    have hiks : errIKS 2 1 4 2 2 1 1 = 19 := by
      unfold errIKS sigmaIKS gwBZ gwDZ gwD1 gwDMax
      rw [show MStar 1 4 (min (2 - 1) 1) = 0 from hmstar]
      norm_num
    have hpts : errPts 2 1 4 2 2 1 = 19 := by
      unfold errPts sigmaPts gwBZ gwDZ gwD1 gwDMax
      norm_num
    unfold frsMutualErrorNum
    simp only [Nat.cast_ofNat]
    rw [hfloor, hiks, hpts, min_self]
    norm_num
  exact ⟨h1, h2⟩

/-- A degree-`< d` polynomial agrees with `X ^ d` on at most `d / P.s` full `P`-blocks. -/
private theorem card_frsAgreeSet_X_pow_le {F : Type*} [Field F] [DecidableEq F]
    (P : FRSParams F) {d : ℕ} (V : F[X]) (hV : V ∈ Polynomial.degreeLT F d) :
    P.s * (frsAgreeSet P (fun α j => (P.γ ^ j.val * (α : F)) ^ d) V).card ≤ d := by
  let H : F[X] := X ^ d - V
  have hVlt : V.degree < (d : ℕ) := Polynomial.mem_degreeLT.1 hV
  have hHne : H ≠ 0 := fun h0 => by
    have hlt : (X ^ d : F[X]).degree < (d : ℕ) := (sub_eq_zero.1 h0) ▸ hVlt
    rw [Polynomial.degree_X_pow] at hlt
    exact lt_irrefl _ hlt
  have hHdeg : H.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow d).le ?_)
    rcases eq_or_ne V 0 with rfl | hV0
    · simp
    · exact ((Polynomial.natDegree_lt_iff_degree_lt hV0).2 hVlt).le
  have hsub : ((frsAgreeSet P (fun α j => (P.γ ^ j.val * (α : F)) ^ d) V ×ˢ
      (Finset.univ : Finset (Fin P.s))).image
        fun q : P.D × Fin P.s => P.γ ^ q.2.val * (q.1 : F)) ⊆ H.roots.toFinset := by
    intro y hy
    obtain ⟨⟨α, j⟩, hαj, rfl⟩ := Finset.mem_image.1 hy
    have hagr := congrFun (Finset.mem_filter.1 (Finset.mem_product.1 hαj).1).2 j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hHne, Polynomial.IsRoot.def]
    simp only [H, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, frsEval] at hagr ⊢
    exact sub_eq_zero.2 hagr.symm
  have hle := ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    (Polynomial.card_roots' H)
  rw [Finset.card_image_of_injective _ P.horb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, mul_comm] at hle
  exact hle.trans hHdeg

-- Concrete `ZMod 257` `R = 2` (`r = 2`) instantiation of `bundleFRI_multiRound_commit_rbr_sum_le`
-- with nonzero unit weights `μ := 1`, far-from-RS words `g₀ = X^4` (`f_c = ![X^2, 0]`) and
-- `g₁ = X^2` (`f_c = ![X, 0]`), and kernel-verified total commit RBR error sum `1196 / 2827 < 1`.
example :
    let t : Fin 2 → ℕ := ![3, 2]
    let A : Fin 1 → Finset (ZMod 257) := fun _ => Finset.univ
    let f_c : ∀ i : Fin 2, Fin 2 → (frsParams257 i.succ).D →
        Fin (frsParams257 i.succ).s → ZMod 257 :=
      fun i c' u j =>
        if c' = 0 then ((frsParams257 i.succ).γ ^ j.val * (u : ZMod 257)) ^ (2 ^ (1 - i.val))
        else 0
    ∃ B : ∀ _ : Fin 2, Finset (Fin 1 → ZMod 257),
      (∀ (i : Fin 2) (z : Fin 1 → ZMod 257), z ∈ Fintype.piFinset A \ B i →
        ∀ g₁ : (frsParams257 i.succ).D → Fin (frsParams257 i.succ).s → ZMod 257,
          ∀ w ∈ Polynomial.degreeLT (ZMod 257) (frsParams257 i.succ).k,
            frsWeightedAgr (frsParams257 i.succ)
              (fun u => if g₁ u = evalWordFamily (frsParams257 i.succ) linFamily257 (f_c i) z u
                then 1 else 0) g₁ w < (t i : ℝ)) ∧
      ∑ i : Fin 2, ((B i).card : ℝ) / ((Fintype.piFinset A).card : ℝ) ≤ 1196 / 2827 ∧
      (1196 / 2827 : ℝ) < 1 := by
  intro t A f_c
  let g : ∀ i : Fin 2, (frsParams257 i.castSucc).D → Fin (frsParams257 i.castSucc).s → ZMod 257 :=
    fun i α j => ((frsParams257 i.castSucc).γ ^ j.val * (α : ZMod 257)) ^ (2 ^ (2 - i.val))
  let μ : ∀ i : Fin 2, (frsParams257 i.castSucc).D → ℝ := fun _ _ => 1
  have hcard1 : (frsParams257 1).D.card = 4 := dom257_card 1
  have hcard2 : (frsParams257 2).D.card = 2 := dom257_card 2
  have hmain := bundleFRI_multiRound_commit_rbr_sum_le (R := 2) frsParams257 (fun _ => rfl)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) t (fun _ => 1) (fun _ => 257)
    (fun _ => linFamily257) sib257 sib257_inj sib257_pow g f_c
    (fun i u c j => by
      have hpow := sib257_pow i u c j
      dsimp only [g, f_c]
      rw [Fin.sum_univ_two, Fin.val_cast]
      simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_zero, add_zero]
      rw [← hpow, ← pow_mul]
      fin_cases i <;> rfl)
    μ (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun i => (t i : ℝ)) (fun i => Nat.ceil_natCast (t i))
    (fun i V hV => by
      have hV' : V ∈ Polynomial.degreeLT (ZMod 257) (2 ^ (2 - i.val)) := by
        fin_cases i <;> exact hV
      have hle := card_frsAgreeSet_X_pow_le (frsParams257 i.castSucc) V hV'
      have hlt : (frsAgreeSet (frsParams257 i.castSucc) (g i) V).card < (1 + 1) * t i := by
        change 4 * (frsAgreeSet (frsParams257 i.castSucc) (g i) V).card ≤ 2 ^ (2 - i.val) at hle
        fin_cases i <;> dsimp [t] at hle ⊢ <;> omega
      simpa only [μ, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul] using
        (Nat.cast_lt (α := ℝ)).2 hlt)
    (fun _ => show 2 ≤ 4 by decide)
    (fun i => by
      fin_cases i
      · exact hcard1.symm ▸ show gwD0 4 2 4 2 ≤ (4 - 2 + 1) * 3 by decide
      · exact hcard2.symm ▸ show gwD0 2 1 4 2 ≤ (4 - 2 + 1) * 2 by decide)
    (fun i => by
      fin_cases i
      · exact hcard1.symm ▸ show 3 ≤ 4 by decide
      · exact hcard2.symm ▸ le_rfl)
    (fun i => by
      fin_cases i <;> norm_num [t, frsParams257, gwDMax, MStar])
    (fun _ => A) (fun _ => by decide) (fun _ _ => by simp [A])
  obtain ⟨B, _, hBgood, hBsum⟩ := hmain
  have hsum_eq : ∑ i : Fin 2, frsMutualErrorNum (frsParams257 i.succ).D.card
      (frsParams257 i.succ).k (frsParams257 i.succ).s 2 (t i) 1 1 / (257 : ℝ) = 1196 / 2827 := by
    rw [Fin.sum_univ_two]
    change frsMutualErrorNum (frsParams257 1).D.card 2 4 2 3 1 1 / (257 : ℝ) +
      frsMutualErrorNum (frsParams257 2).D.card 1 4 2 2 1 1 / (257 : ℝ) = 1196 / 2827
    rw [hcard1, hcard2, frsMutualErrorNum_257_rounds.1, frsMutualErrorNum_257_rounds.2]
    norm_num
  have havg : (∑ _ : Fin 2, (1 : ℝ)) / ((1 + 1 : ℕ) : ℝ) = 1 := by norm_num
  simp only [μ, havg] at hBgood
  exact ⟨B, hBgood, hsum_eq ▸ hBsum, by norm_num⟩

-- Concrete `ZMod 257` instantiation of `whir_constrained_sumcheck_badSet_le` with `p = 5`
-- constraints (`d = 1`, `r = 2`, unit weight `μ₀ := 1`, far-from-RS word `g = X^4` with
-- `f_c = ![X^2, 0]`, bad-set fraction `≤ 998 / 2827 < 1`).
example (wPt : Fin 5 → Fin 2 → ZMod 257) (a₀ a₁ : Fin 5 → ZMod 257) :
    let f_c : Fin 2 → (frsParams257 1).D → Fin (frsParams257 1).s → ZMod 257 :=
      fun c' u j => if c' = 0 then ((frsParams257 1).γ ^ j.val * (u : ZMod 257)) ^ 2 else 0
    ∃ B : Finset (ZMod 257),
      (B.card : ℝ) / ((Finset.univ : Finset (ZMod 257)).card : ℝ) ≤ 998 / 2827 ∧
      (998 / 2827 : ℝ) < 1 ∧
      ∀ z ∈ (Finset.univ : Finset (ZMod 257)) \ B,
        ∀ g₁ : (frsParams257 1).D → Fin (frsParams257 1).s → ZMod 257,
          ∀ f ∈ Polynomial.degreeLT (ZMod 257) 2,
            (∀ i : Fin 5, whirEval 1 f (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i) →
            frsWeightedAgr (frsParams257 1)
              (fun u => if g₁ u = evalWordFamily (frsParams257 1) linFamily257 f_c (fun _ => z) u
                then 1 else 0) g₁ f < (3 : ℝ) := by
  intro f_c
  let g : (frsParams257 0).D → Fin (frsParams257 0).s → ZMod 257 :=
    fun α j => ((frsParams257 0).γ ^ j.val * (α : ZMod 257)) ^ 4
  have hcard1 : (frsParams257 1).D.card = 4 := dom257_card 1
  have hm : (gwDMax 2 2 : ℝ) * (MStar 2 4 (gwDMax 2 2)) ^ 1 < (3 : ℝ) ^ 1 := by
    unfold gwDMax MStar
    norm_num
  obtain ⟨B, _, hBfrac, hBgood⟩ := whir_constrained_sumcheck_badSet_le (p := 5) (d := 1) (r := 2)
    (t := 3) (m_iks := 1) (frsParams257 0) (frsParams257 1) rfl linFamily257
    evalPolyTuple_linFamily257 (sib257 0) (sib257_inj 0) (sib257_pow 0)
    g f_c (fun u c j => by
      have hpow : ((frsParams257 0).γ ^ j.val * (sib257 0 u c : ZMod 257)) ^ 2 =
          (frsParams257 1).γ ^ j.val * (u : ZMod 257) := sib257_pow 0 u c j
      dsimp only [g, f_c]
      rw [Fin.sum_univ_two, Fin.val_cast]
      simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_zero, add_zero]
      rw [← hpow, ← pow_mul])
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) (Nat.ceil_natCast 3)
    wPt a₀ a₁ (fun i => a₀ i + wPt i 0 * a₁ i) (fun _ => rfl)
    (fun V hV _ => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle := card_frsAgreeSet_X_pow_le (frsParams257 0) (d := 4) V hV
      have hlt : (frsAgreeSet (frsParams257 0) g V).card < 6 := by
        change 4 * (frsAgreeSet (frsParams257 0) g V).card ≤ 4 at hle
        omega
      exact_mod_cast hlt)
    (by decide) (by
      rw [hcard1]
      decide)
    (by
      rw [hcard1]
      decide) hm Finset.univ Finset.univ_nonempty
  have hfloor : ⌊((4 : ℝ) - MStar 2 4 (gwDMax 2 2)) / ((3 : ℝ) - MStar 2 4 (gwDMax 2 2))⌋₊ = 1 := by
    unfold MStar gwDMax
    exact Nat.floor_eq_iff (by norm_num) |>.2 (by norm_num)
  have hfrac_eq :
      (frsMutualErrorNum (frsParams257 1).D.card (frsParams257 1).k (frsParams257 1).s 2 3 1 1 +
        (⌊(((frsParams257 1).D.card : ℝ) -
            MStar (frsParams257 1).k (frsParams257 1).s (gwDMax (frsParams257 1).k 2)) /
          ((3 : ℝ) - MStar (frsParams257 1).k (frsParams257 1).s
            (gwDMax (frsParams257 1).k 2))⌋₊ : ℝ)) /
      ((Finset.univ : Finset (ZMod 257)).card : ℝ) = 998 / 2827 := by
    rw [Finset.card_univ, ZMod.card, hcard1]
    change (frsMutualErrorNum 4 2 4 2 3 1 1 +
        (⌊((4 : ℝ) - MStar 2 4 (gwDMax 2 2)) /
          ((3 : ℝ) - MStar 2 4 (gwDMax 2 2))⌋₊ : ℝ)) / (257 : ℝ) = 998 / 2827
    rw [frsMutualErrorNum_257_rounds.1, hfloor]
    norm_num
  refine ⟨B, hfrac_eq ▸ hBfrac, by norm_num, fun z hz g₁ f hf hcon => ?_⟩
  have hstep := hBgood z hz g₁ f hf hcon
  have havg : (∑ _ : Fin 2, (1 : ℝ)) / (2 : ℝ) = 1 := by norm_num
  simpa only [havg, Nat.cast_ofNat] using hstep

-- Concrete `bundleFRI_final_query_soundness` witness on `ZMod 257` with final codeword
-- `g_final ∈ foldedRS (frsParams257 2)` and a concrete mismatching check, paired with a full-match
-- control where average consistency weight equals `1`.
example :
    let P : Fin 2 → FRSParams (ZMod 257) := ![frsParams257 2, frsParams257 1]
    let e : ∀ i : Fin 2, Fin (2 ^ i.val * 2) ≃ (P i).D := fun i =>
      match i with
      | ⟨0, _⟩ => (finCongr (show 2 ^ 0 * 2 = 2 ^ (3 - 2) by decide)).trans (dom257Equiv 2)
      | ⟨1, _⟩ => (finCongr (show 2 ^ 1 * 2 = 2 ^ (3 - 1) by decide)).trans (dom257Equiv 1)
    let g : ∀ i : Fin 2, (P i).D → Fin (P i).s → ZMod 257 := fun _ _ _ => 0
    let foldedBad : ∀ i : Fin 2, (P i).D → Fin (P i).s → ZMod 257 := fun i α _ =>
      if i.val = 0 ∧ ((e i).symm α).val = 0 then 1 else 0
    let allPass (x : Fin (2 ^ 2 * 2)) : Prop :=
      ∀ i : Fin 2,
        have hi : x.val % (2 ^ i.val * 2) < 2 ^ i.val * 2 :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos (by decide) _) (by decide))
        g i (e i ⟨x.val % (2 ^ i.val * 2), hi⟩) = foldedBad i (e i ⟨x.val % (2 ^ i.val * 2), hi⟩)
    ((∑ x : Fin (2 ^ 2 * 2), if allPass x then (1 : ℝ) else 0) / ((2 ^ 2 * 2 : ℕ) : ℝ)) ^ 3 <
      ((3 / 2 : ℝ) / (2 : ℝ)) ^ 3 ∧
    (∑ u : Fin 2, friTreeWeight 2 2 2 (fun i x => decide (g i (e i x) = g i (e i x))) u) /
      (2 : ℝ) = 1 := by
  intro P e g foldedBad allPass
  have hg0 : g 0 ∈ foldedRS (P 0) := (foldedRS (P 0)).zero_mem
  have hdoomed :
      let pass : ∀ i : Fin 2, Fin (2 ^ i.val * 2) → Bool := fun i x =>
        decide (g i (e i x) = foldedBad i (e i x))
      let e₀ : Fin 2 ≃ (P 0).D := (finCongr (by simp)).trans (e 0)
      ∀ w ∈ Polynomial.degreeLT (ZMod 257) (P 0).k,
        frsWeightedAgr (P 0) (fun α => friTreeWeight 2 2 2 pass (e₀.symm α))
          (g 0) w < (3 / 2 : ℝ) := by
    intro pass e₀ w _
    have hp00 : pass 0 0 = false := by
      simp only [pass, g, foldedBad, Equiv.symm_apply_apply, Fin.val_zero, and_self, ↓reduceIte,
        decide_eq_false_iff_not, funext_iff, not_forall]
      exact ⟨⟨0, by decide⟩, by decide⟩
    have hp01 : pass 0 1 = true := by
      simp only [pass, g, foldedBad, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one,
        one_ne_zero, and_false, ↓reduceIte, decide_true]
    have hp1 (x : Fin (2 ^ 1 * 2)) : pass 1 x = true := by
      simp only [pass, g, foldedBad, Fin.val_one, one_ne_zero, false_and, ↓reduceIte, decide_true]
    have hw0 : friTreeWeight 2 2 2 pass 0 = 0 := by
      simp [friTreeWeight, hp00]
    have hw1 : friTreeWeight 2 2 2 pass 1 = 1 := by
      have hcast1 : (1 : Fin 2).cast (show 2 = 2 ^ 0 * 2 by simp) = (1 : Fin (2 ^ 0 * 2)) := rfl
      simp only [friTreeWeight, Fin.mk_zero, hcast1, hp01, ↓reduceIte, Fin.succ_zero_eq_one, hp1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    have hsum : ∑ α : (P 0).D, friTreeWeight 2 2 2 pass (e₀.symm α) = 1 := by
      rw [← Fintype.sum_equiv e₀ (fun u => friTreeWeight 2 2 2 pass u) _
        (fun u => by simp only [Equiv.symm_apply_apply]), Fin.sum_univ_two, hw0, hw1, zero_add]
    have hnn (α : (P 0).D) : 0 ≤ friTreeWeight 2 2 2 pass (e₀.symm α) := by
      rcases e₀.symm α with ⟨v, hv⟩
      interval_cases v
      · exact (hw0 : friTreeWeight 2 2 2 pass ⟨0, by decide⟩ = 0) ▸ le_rfl
      · exact (hw1 : friTreeWeight 2 2 2 pass ⟨1, by decide⟩ = 1) ▸ zero_le_one
    have hle : frsWeightedAgr (P 0) (fun α => friTreeWeight 2 2 2 pass (e₀.symm α))
        (g 0) w ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg hnn).trans_eq hsum
    linarith
  refine ⟨bundleFRI_final_query_soundness (m := 2) (nR := 2) (R := 2) (q_qry := 3)
      (by decide) (by decide) (by decide) P e g foldedBad hg0 hdoomed, ?_⟩
  have havg := friTreeWeight_avg_eq_pass_fraction 2 2 2 (by decide) (by decide)
    (fun i x => decide (g i (e i x) = g i (e i x)))
  simpa using havg

-- Concrete `ZMod 257` instantiation of the STIR building blocks (`stir_quotient_pullback`,
-- `stir_shift_query_bound`, and `stir_degree_correction_pullback`).
example :
    let P := frsParams257 1
    let Z : (ZMod 257)[X] := ∏ a ∈ ({0} : Finset (ZMod 257)), (X - C a)
    (Z * (1 : (ZMod 257)[X]) + 0 ∈ Polynomial.degreeLT (ZMod 257) P.k ∧
      (Z * (1 : (ZMod 257)[X]) + 0).eval 0 = 0) ∧
    (#{i : Fin 2 → P.D | ∀ a : Fin 2, i a ∈ frsAgreeSet P (fun _ _ => 0) 1} : ℝ) <
      ((1 / 2 : ℝ) * (P.D.card : ℝ)) ^ 2 ∧
    (X : (ZMod 257)[X]) = X ^ 1 * 1 := by
  intro P Z
  have hdisj : ∀ (α : P.D) (j : Fin P.s),
      P.γ ^ j.val * (α : ZMod 257) ∉ ({0} : Finset (ZMod 257)) := by
    intro α j hmem
    have h0 := Finset.mem_singleton.1 hmem
    rcases mul_eq_zero.1 h0 with hγ | hα
    · exact pow_ne_zero _ P.hγ hγ
    · exact P.hzero (hα ▸ α.property)
  have hquot := stir_quotient_pullback P {0} (show ({0} : Finset (ZMod 257)).card ≤ 2 by decide)
    hdisj 0 (Polynomial.mem_degreeLT.2 (by simp)) (fun _ _ => 0) 1
    (Polynomial.mem_degreeLT.2 (show (1 : (ZMod 257)[X]).degree < ((2 - 1 : ℕ) : WithBot ℕ) by
      simp))
  have hagr_empty : frsAgreeSet P (fun _ _ => 0) 1 = ∅ := by
    ext α
    simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, funext_iff, frsEval, Polynomial.eval_one, not_forall]
    exact ⟨⟨0, by decide⟩, by decide⟩
  have hcardP : P.D.card = 4 := dom257_card 1
  have hshift := stir_shift_query_bound P (fun _ _ => 0) 1 (α := 1 / 2) (τ := 2) (by decide) (by
    rw [hagr_empty, Finset.card_empty, hcardP]
    norm_num)
  have hdegc := stir_degree_correction_pullback P (c := 1) (show 1 ≤ 2 by decide)
    (fun _ _ => 1) ![1, X] (fun j => by
      fin_cases j
      · exact Polynomial.mem_degreeLT.2 (show (1 : (ZMod 257)[X]).degree < ((2 : ℕ) : WithBot ℕ) by
          simp)
      · exact Polynomial.mem_degreeLT.2 (show (X : (ZMod 257)[X]).degree < ((2 : ℕ) : WithBot ℕ) by
          rw [Polynomial.degree_X]
          decide))
    Finset.univ (by
      rw [Finset.card_univ, Fintype.card_coe, hcardP]
      decide)
    (fun _ _ j _ => by fin_cases j <;> simp)
  have heval0 : (Z * (1 : (ZMod 257)[X]) + 0).eval 0 = 0 := by
    have h0 := hquot.2.1 0 (Finset.mem_singleton_self 0)
    simpa only [Polynomial.eval_zero] using h0
  exact ⟨⟨hquot.1, heval0⟩, hshift, hdegc.2.1⟩

/-! ### 5. Crites–Stewart Quotient-Line, Large-Field, Error-1, and Single-Line MCA Witnesses -/

/-- Concrete `(X - β)` quotient-line witness over `ZMod 11` (`n = 5, k = 1, e = 2`):
`u = ![0, 1, 2, 0, 0]` agrees on `3` points with both `0` and `X` in `reedSolomon alpha5_11 2`. -/
private theorem zmod11_critesStewart_listCounterexample :
    let alpha5 : Fin 5 → ZMod 11 := fun i => (i.val : ZMod 11)
    ∃ β : ZMod 11, (∀ i : Fin 5, alpha5 i ≠ β) ∧
      let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
      let u₀ := quotientLineBase alpha5 β u
      let u₁ := quotientLineDir alpha5 β
      IsCorrelatedAgreeLe (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) u₀ u₁ 1 ∧
      mcaBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ =
        lineBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ ∧
      2 ≤ (lineBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁).card := by
  intro alpha5
  have hinj : Function.Injective alpha5 := by
    intro a b h
    have hmod : a.val % 11 = b.val % 11 := by
      have := congrArg ZMod.val h
      simpa only [alpha5, ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (by omega : a.val < 11), Nat.mod_eq_of_lt (by omega : b.val < 11)] at hmod
    exact Fin.ext hmod
  let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
  let c₀ : Fin 5 → ZMod 11 := fun _ => 0
  let c₁ : Fin 5 → ZMod 11 := fun i => alpha5 i
  have hc₀_mem : c₀ ∈ reedSolomon alpha5 2 := (reedSolomon alpha5 2).zero_mem
  have hc₁_mem : c₁ ∈ reedSolomon alpha5 2 := by
    have hdeg : (X : (ZMod 11)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X]; decide
    simpa [c₁] using eval_mem_reedSolomon alpha5 hdeg
  have hne : c₀ ≠ c₁ := fun h => by
    have := congrFun h 1
    simp [c₀, c₁, alpha5] at this
  have hd₀ : hammingDist u c₀ ≤ 2 := by decide
  have hd₁ : hammingDist u c₁ ≤ 2 := by decide
  let L : Finset (Fin 5 → ZMod 11) := {c₀, c₁}
  have hL_card : L.card = 2 := Finset.card_pair hne
  obtain ⟨β, hβ_ne, hca, hmca, hbound⟩ :=
    critesStewart_listCounterexample_to_lineBadSet hinj (k := 1) (e := 2)
      (by decide) (by decide) u L fun c hc => by
        simp only [L, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨hc₀_mem, hd₀⟩
        · exact ⟨hc₁_mem, hd₁⟩
  rw [hL_card, Fintype.card_fin, ZMod.card] at hbound
  dsimp only [u] at hbound
  exact ⟨β, hβ_ne, hca, hmca, by omega⟩

/-- Concrete `𝔽₉ = GaloisField 3 2` (`q = 3, r = 1`) error-probability-1 affine-line witness. -/
private theorem gf9_critesStewart_errorProbOne :
    let F := GaloisField 3 2
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    lineBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ ∧
    mcaBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ := by
  classical
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (3 ^ 1) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]; decide
  obtain ⟨_, _, _, hline, hmca, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 3) (a := 1) (r := 1)
      hcard le_rfl (by decide) (by decide)
  exact ⟨hline, hmca⟩

-- Concrete `𝔽₁₆ = GaloisField 2 4` (`q = 4`) higher-dimension error-1 witness, single-line
-- CA-consequent vs. MCA-bad-set witness, and negative control showing `Code2` itself fails
-- `HasLineCorrelatedAgreement Code2 13 15`.
example :
    let F := GaloisField 2 4
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code3 : Set (F → F) := (reedSolomon (id : F → F) 3 : Set (F → F))
    let Code2 : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    mcaBadSet Code3 11 (frobPowerBase 4 2) (frobPowerDir 4 2) = univ ∧
    (∃ u₀' u₁' : F → F,
      (∃ (T : Finset F) (v₀ v₁ : F → F),
        v₀ ∈ Code2 ∧ v₁ ∈ Code2 ∧ 3 ≤ T.card ∧ ∀ x ∈ T, u₀' x = v₀ x ∧ u₁' x = v₁ x) ∧
      (∀ z : F, z ≠ 0 → z ∈ mcaBadSet Code2 13 u₀' u₁') ∧
      15 ≤ (mcaBadSet Code2 13 u₀' u₁').card) ∧
    ¬HasLineCorrelatedAgreement Code2 13 15 := by
  classical
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (2 ^ 2) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]; decide
  obtain ⟨_, _, _, _, hmca3, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 2) (a := 2) (r := 2)
      hcard (by decide) (by decide) (by decide)
  obtain ⟨_, u₀', u₁', hca2, hmca2_nz, hmca2⟩ :=
    exists_line_correlatedAgree_and_mcaBadSet_ge (F := F) (p := 2) (a := 2) hcard (by decide)
  have hnot_ca : ¬HasLineCorrelatedAgreement (reedSolomon (id : F → F) 2 : Set (F → F)) 13 15 := by
    intro hca_contract
    obtain ⟨_, _, hca1, hline11, _, _⟩ :=
      critesStewart_errorProbOne_affineLine (F := F) (p := 2) (a := 2) (r := 1)
        hcard le_rfl (by decide) (by decide)
    have hline13 :
        lineBadSet (reedSolomon (id : F → F) 2 : Set (F → F)) 13
          (frobPowerBase (2 ^ 2) 1) (frobPowerDir (2 ^ 2) 1) = univ :=
      Finset.eq_univ_iff_forall.2 fun z => by
        obtain ⟨c, hc, hd⟩ := mem_lineBadSet.1 (hline11.symm ▸ mem_univ z)
        exact mem_lineBadSet.2 ⟨c, hc, hd.trans (by decide)⟩
    have hle := hca_contract.card_lineBadSet_le (by rw [hcard]; decide)
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca1 T v₀ v₁ hv₀ hv₁ hT).trans (by rw [hcard]; decide))
    rw [hline13, Finset.card_univ, hcard] at hle
    omega
  exact ⟨hmca3, ⟨u₀', u₁', hca2, hmca2_nz, hmca2⟩, hnot_ca⟩

-- Exponential-field-size instantiation of
-- `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca` at `C₀ = 1, c = 2` with
-- `Q_min := 2 ^ (2 ^ m)`, refuting any `|K| ≥ 2 ^ |Fq|`-guarded `n ^ 2` CA/MCA bound on a fixed
-- subfield domain.
example :
    ∃ (m k e : ℕ) (Fq K : Type) (_ : Field Fq) (_ : Fintype Fq)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra Fq K),
      Fintype.card Fq = 2 ^ m ∧
      2 ^ Fintype.card Fq ≤ Fintype.card K ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card Fq) < (e : ℝ) / Fintype.card Fq ∧
      (e : ℝ) / Fintype.card Fq < 1 - (k : ℝ) / Fintype.card Fq ∧
      ¬HasLineCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
          ((2 ^ m) ^ 2) ∧
      ¬HasLineMutualCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
          ((2 ^ m) ^ 2) := by
  obtain ⟨m, k, e, _, _, hke, hlo, hhi, hQ⟩ :=
    critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca 1 2
  obtain ⟨Fq, K, _, _, _, _, _, _, u₀, u₁, hcardq, hcardK, hca_line, hmca_eq, hgt, _⟩ :=
    hQ (2 ^ (2 ^ m))
  have hnot_ca :
      ¬HasLineCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
        ((2 ^ m) ^ 2) := by
    intro hca_contract
    have hle := hca_contract.card_lineBadSet_le (by omega)
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca_line T v₀ v₁ hv₀ hv₁ hT).trans (by omega))
    rw [← hmca_eq] at hle
    have hleR :
        ((mcaBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁).card : ℝ) ≤
          (1 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
      simpa only [one_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ).2 hle)
    linarith
  exact ⟨m, k, e, Fq, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hcardq, hcardq.symm ▸ hcardK, by rwa [hcardq], by rwa [hcardq],
    hnot_ca, fun hmca => hnot_ca hmca.to_correlatedAgreement⟩

end CslibFrontierTests.Foundations.Data.Code.ProximityGap.Capacity
