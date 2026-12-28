/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Probability.StochasticDomination.PoissonBinomial
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `CBD_1` Distributions and Case 1 Modular JL Anti-Concentration

Provides the `CBD_1` (`{-1, 0, +1}` with weights `1/4, 1/2, 1/4`) entry, row, and matrix
distributions and proves Case 1 unconditional modular anti-concentration for centered modular
representatives `((x : ZMod q).valMinAbs) ∈ (-q/2, q/2]`: whenever some coordinate of
`s : Fin N → ℤ` satisfies `2 B₀ < |s j*|` and `2 |s j*| ≤ q`, each row dot product satisfies
`Pr[|(⟨π_i, s⟩ : ZMod q).valMinAbs| ≤ B₀] ≤ 1 / 2`, yielding a `Bin(m, 1/2)` lower-tail bound via
first-order stochastic domination (`poissonBinomial_stochasticallyDominates_replicate`).

## Main definitions

* `Cslib.Probability.ModularJL.cbd1OfBoolPair`, `Cslib.Probability.ModularJL.cbd1PMF`: the `CBD_1`
  entry distribution on `ℤ`.
* `Cslib.Probability.ModularJL.jlRowPMF`, `Cslib.Probability.ModularJL.jlMatrixPMF`: row and `m × N`
  matrix `CBD_1` laws.

## Main results

* `Cslib.Probability.ModularJL.cbd1_modular_anticonc`,
  `Cslib.Probability.ModularJL.jl_row_modular_anticonc`,
  `Cslib.Probability.ModularJL.jl_modular_large_coord_tail`: Case 1 single-coordinate, full-row,
  and `m`-row modular anti-concentration bounds.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky, N. K. Nguyen, and M. Plançon, *Lattice-Based Zero-Knowledge Proofs and
  Applications: Shorter, Simpler, and More General*][LyubashevskyNguyenPlancon2022], CRYPTO 2022
  (locator not verified).
* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
-/

public section

namespace Cslib.Probability.ModularJL

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### 1. `CBD_1` Entry, Row, and Matrix Distributions -/

/-- Map a pair of independent Booleans `(b₁, b₂)` to `(b₁ : ℤ) - (b₂ : ℤ) ∈ {-1, 0, 1}`. -/
@[expose] def cbd1OfBoolPair (p : Bool × Bool) : ℤ :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

/-- The `CBD_1` entry distribution on `ℤ`: `0` with mass `1/2`, `+1` with mass `1/4`, `-1` with
mass `1/4`, obtained as `b₁ - b₂` for i.i.d. uniform bits `b₁, b₂ : Bool`. -/
@[expose] noncomputable def cbd1PMF : PMF ℤ :=
  (uniformOfFintype (Bool × Bool)).map cbd1OfBoolPair

/-- Every output of `cbd1OfBoolPair` satisfies `|cbd1OfBoolPair p| ≤ 1`. -/
theorem abs_cbd1OfBoolPair_le_one (p : Bool × Bool) : |cbd1OfBoolPair p| ≤ 1 := by
  rcases p with ⟨_ | _, _ | _⟩
  all_goals norm_num [cbd1OfBoolPair]

/-- Distribution of a single `N`-dimensional row `π ∈ {-1, 0, 1}^N` with i.i.d. `CBD_1` entries. -/
@[expose] noncomputable def jlRowPMF (N : ℕ) : PMF (Fin N → ℤ) :=
  (uniformOfFintype (Fin N → Bool × Bool)).map fun ω j => cbd1OfBoolPair (ω j)

/-- Distribution of an `m × N` JL projection matrix `M ∈ {-1, 0, 1}^{m × N}` with i.i.d. `CBD_1`
entries. -/
@[expose] noncomputable def jlMatrixPMF (m N : ℕ) : PMF (Fin m → Fin N → ℤ) :=
  (uniformOfFintype (Fin m → Fin N → Bool × Bool)).map fun Ω i j => cbd1OfBoolPair (Ω i j)

/-! ### 2. Case 1 — Unconditional Modular Anti-Concentration -/

/-- If `u` and `v` are the centered representatives modulo `q` of `R` and `R + d` respectively, both
with magnitude `≤ B₀`, while `2 * B₀ < |d|` and `2 * |d| ≤ q`, contradiction ensues. -/
private theorem not_abs_valMinAbs_add_le {q B₀ : ℕ} {R d : ℤ}
    (hB : 2 * (B₀ : ℤ) < |d|) (hd : 2 * |d| ≤ (q : ℤ))
    (hR : |(R : ZMod q).valMinAbs| ≤ (B₀ : ℤ))
    (hRd : |((R + d : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ)) : False := by
  set u := (R : ZMod q).valMinAbs
  set v := ((R + d : ℤ) : ZMod q).valMinAbs
  have hcast : ((v - u - d : ℤ) : ZMod q) = 0 := by
    simp only [u, v, Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_add, add_sub_cancel_left, sub_self]
  have hdvd : (q : ℤ) ∣ v - u - d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
  have hvu : |v - u| ≤ 2 * (B₀ : ℤ) :=
    (abs_sub v u).trans (by linarith [hR, hRd])
  have htri_lo : |d| - |v - u| ≤ |v - u - d| := by
    have h1 := abs_sub_abs_le_abs_sub d (v - u)
    rw [abs_sub_comm d (v - u)] at h1
    linarith [abs_nonneg d, abs_nonneg (v - u)]
  have htri_hi : |v - u - d| ≤ |v - u| + |d| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v - u) (-d)
  have hnz : v - u - d ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at htri_lo
    linarith
  have hle : (q : ℤ) ≤ |v - u - d| := by
    rcases le_total 0 (v - u - d) with h | h
    · rw [abs_of_nonneg h]
      exact Int.le_of_dvd (by omega) hdvd
    · rw [abs_of_nonpos h]
      exact Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd)
  linarith

/-- **Single-coordinate modular anti-concentration** (`CBD_1`): for any `q, B₀ : ℕ` and
`R, s_star : ℤ` with `2 * B₀ < |s_star|` and `2 * |s_star| ≤ q`,
`Pr_{π ~ cbd1}[|((R + π * s_star : ℤ) : ZMod q).valMinAbs| ≤ B₀] ≤ 1 / 2`. -/
theorem cbd1_modular_anticonc {q B₀ : ℕ} {R s_star : ℤ}
    (hB : 2 * (B₀ : ℤ) < |s_star|) (hs : 2 * |s_star| ≤ (q : ℤ)) :
    (cbd1PMF.toOuterMeasure
      {π | |((R + π * s_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ)}).toReal ≤ 1 / 2 := by
  classical
  rw [cbd1PMF, PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, uniformOfFintype_apply,
    Fintype.card_prod, Fintype.card_bool]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hquarter : (((2 * 2 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
  simp only [cbd1OfBoolPair, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub,
    sub_self, zero_mul, add_zero, one_mul, neg_one_mul]
  rw [hquarter]
  by_cases h0 : |(R : ZMod q).valMinAbs| ≤ (B₀ : ℤ)
  · have hp : ¬ |((R + s_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ) :=
      fun h => not_abs_valMinAbs_add_le hB hs h0 h
    have hm : ¬ |((R + -s_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ) :=
      fun h => not_abs_valMinAbs_add_le (by simpa only [abs_neg] using hB)
        (by simpa only [abs_neg] using hs) h0 h
    simp only [h0, hp, hm, ↓reduceIte, mul_one, mul_zero]
    norm_num
  · have hp : (if |((R + s_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ) then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    have hm : (if |((R + -s_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ) then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    simp only [h0, ↓reduceIte, mul_zero, zero_add, add_zero]
    linarith

/-- **Full-row modular anti-concentration**: whenever some coordinate `j_star` of `s : Fin N → ℤ`
satisfies `2 * B₀ < |s j_star|` and `2 * |s j_star| ≤ q`,
`Pr_{π ~ jlRowPMF N}[|((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs| ≤ B₀] ≤ 1 / 2`. -/
theorem jl_row_modular_anticonc {q N B₀ : ℕ} (s : Fin N → ℤ)
    (hs_large : ∃ j_star : Fin N, 2 * (B₀ : ℤ) < |s j_star| ∧ 2 * |s j_star| ≤ (q : ℤ)) :
    ((jlRowPMF N).toOuterMeasure
      {π | |((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ)}).toReal ≤ 1 / 2 := by
  obtain ⟨j_star, hj_star, hs_j⟩ := hs_large
  rw [jlRowPMF, PMF.toOuterMeasure_map_apply]
  have hle := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update j_star
    ((fun ω j => cbd1OfBoolPair (ω j)) ⁻¹'
      {π | |((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ)})
    (q := (1 / 2 : ℝ≥0∞)) fun ω => by
    let R : ℤ := ∑ j ∈ Finset.univ.erase j_star, cbd1OfBoolPair (ω j) * s j
    have hpre : {p : Bool × Bool |
        |((∑ j, cbd1OfBoolPair (Function.update ω j_star p j) * s j : ℤ) : ZMod q).valMinAbs| ≤
          (B₀ : ℤ)} =
        cbd1OfBoolPair ⁻¹' {π | |((R + π * s j_star : ℤ) : ZMod q).valMinAbs| ≤ (B₀ : ℤ)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hsum : ∑ j : Fin N, cbd1OfBoolPair (Function.update ω j_star p j) * s j =
          R + cbd1OfBoolPair p * s j_star := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j_star), add_comm,
          Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hsum]
    change (uniformOfFintype (Bool × Bool)).toOuterMeasure {p |
      |((∑ j, cbd1OfBoolPair (Function.update ω j_star p j) * s j : ℤ) : ZMod q).valMinAbs| ≤
        (B₀ : ℤ)} ≤ (1 / 2 : ℝ≥0∞)
    rw [hpre, ← PMF.toOuterMeasure_map_apply]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (cbd1_modular_anticonc (R := R) hj_star hs_j)
  ennreal_to_real using hle

/-- Binomial domination by `Bin(m, 1/2)` via `Cslib.Probability.PMF.poissonBinomial`: if `m` i.i.d.
draws from `uniformOfFintype α` fail predicate `good` with probability `≤ 1/2` each, then the
count of successes is `≤ k` with probability at most `(∑ j ∈ range (k + 1), C(m, j)) / 2^m`. -/
private theorem pi_uniform_count_le_binomHalf {α : Type*} [Fintype α] [Nonempty α]
    (good : α → Bool)
    (hgood : ((uniformOfFintype α).toOuterMeasure {a | good a = false}).toReal ≤ 1 / 2)
    (m k : ℕ) :
    ((uniformOfFintype (Fin m → α)).toOuterMeasure
      {ω | (∑ i : Fin m, if good (ω i) then 1 else 0) ≤ k}).toReal ≤
      (∑ j ∈ Finset.range (k + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m := by
  let pVal : ℝ := ((uniformOfFintype α).toOuterMeasure {a | good a = true}).toReal
  have hcompl : pVal + ((uniformOfFintype α).toOuterMeasure {a | good a = false}).toReal = 1 := by
    simpa only [show ({a : α | good a = true} : Set α)ᶜ = {a | good a = false} from
      Set.ext fun a => by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]] using
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformOfFintype α)
        {a : α | good a = true}
  let p : I := ⟨pVal, ENNReal.toReal_nonneg, by
    linarith [ENNReal.toReal_nonneg
      (a := (uniformOfFintype α).toOuterMeasure {a | good a = false})]⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmap_coin : (uniformOfFintype α).map good = Cslib.Probability.PMF.coin p := by
    ext b
    rw [Cslib.Probability.PMF.coin_apply, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, p, pVal,
      show 1 - pVal = ((uniformOfFintype α).toOuterMeasure {a | good a = false}).toReal by linarith,
      ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] <;> rfl
  have hcount_law :
      (uniformOfFintype (Fin m → α)).map (fun ω => ∑ i : Fin m, if good (ω i) then 1 else 0) =
        Cslib.Probability.PMF.poissonBinomial (List.replicate m p) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
    exact Cslib.Probability.PMF.map_pi_count_eq_poissonBinomial_replicate _ good hmap_coin m
  have hle_enn := (Cslib.Probability.PMF.poissonBinomial_stochasticallyDominates_replicate
    (ps := List.replicate m p) (p := half) fun q hq => by
      rcases List.mem_replicate.mp hq with ⟨_, rfl⟩
      exact show (1 / 2 : ℝ) ≤ pVal by linarith).le_Iic k
  rw [← hcount_law, PMF.toOuterMeasure_map_apply] at hle_enn
  change (uniformOfFintype (Fin m → α)).toOuterMeasure
      {ω | (∑ i : Fin m, if good (ω i) then 1 else 0) ≤ k} ≤ _ at hle_enn
  rw [show (Set.Iic k : Set ℕ) = ↑(Finset.range (k + 1)) from Set.ext fun j => by
      simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff],
    PMF.toOuterMeasure_apply_finset, List.length_replicate] at hle_enn
  have htoReal :
      ((uniformOfFintype (Fin m → α)).toOuterMeasure
        {ω | (∑ i : Fin m, if good (ω i) then 1 else 0) ≤ k}).toReal ≤
      ∑ j ∈ Finset.range (k + 1), (Cslib.Probability.PMF.poissonBinomial
        (List.replicate m half) j).toReal := by
    ennreal_to_real using hle_enn
  refine htoReal.trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cslib.Probability.PMF.poissonBinomial_replicate_apply_toReal]
  by_cases hle : j ≤ m
  · rw [show (half : ℝ) = 1 / 2 from rfl, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hle, one_div, inv_pow, div_eq_mul_inv]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul, zero_div]

/-- **Case 1 (Worst-Case Modular Anti-Concentration Tail)**:
If `s : Fin N → ℤ` has at least one centered large coordinate `2 * B₀ < |s j_star|` with
`2 * |s j_star| ≤ q`, and `B_p ^ 2 ≤ (k + 1) * B₀ ^ 2`, then
`Pr_M[ ∑ i, ((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs ^ 2 ≤ B_p^2 ]` is at most
`(∑_{j ≤ k} C(m, j)) / 2^m`. -/
theorem jl_modular_large_coord_tail {q m N k B₀ : ℕ} {B_p : ℝ}
    (s : Fin N → ℤ)
    (hs_large : ∃ j_star : Fin N, 2 * (B₀ : ℤ) < |s j_star| ∧ 2 * |s j_star| ≤ (q : ℤ))
    (hBp : B_p ^ 2 ≤ ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2) :
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤ B_p ^ 2}).toReal ≤
      (∑ j ∈ Finset.range (k + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m := by
  let good : (Fin N → Bool × Bool) → Bool := fun ω =>
    decide ((B₀ : ℤ) < |((∑ j, cbd1OfBoolPair (ω j) * s j : ℤ) : ZMod q).valMinAbs|)
  have hgood :
      ((uniformOfFintype (Fin N → Bool × Bool)).toOuterMeasure {ω | good ω = false}).toReal ≤
        1 / 2 := by
    have hanti := jl_row_modular_anticonc s hs_large
    rw [jlRowPMF, PMF.toOuterMeasure_map_apply] at hanti
    exact hanti.trans_eq' (congrArg (fun E => ((uniformOfFintype _).toOuterMeasure E).toReal)
      (Set.ext fun ω => by
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, good, decide_eq_false_iff_not, not_lt]))
  refine le_trans ?_ (pi_uniform_count_le_binomHalf good hgood m k)
  rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply]
  have hmono :
      (uniformOfFintype (Fin m → Fin N → Bool × Bool)).toOuterMeasure
        ((fun Ω i j => cbd1OfBoolPair (Ω i j)) ⁻¹'
          {M | ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤ B_p ^ 2}) ≤
      (uniformOfFintype (Fin m → Fin N → Bool × Bool)).toOuterMeasure
        {ω | (∑ i : Fin m, if good (ω i) then 1 else 0) ≤ k} := by
    refine MeasureTheory.measure_mono fun Ω hΩ => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hΩ ⊢
    by_contra hgt
    push Not at hgt
    let S : Finset (Fin m) := Finset.univ.filter fun i => good (Ω i) = true
    have hS_ge : k + 1 ≤ S.card := by simpa only [S, Finset.card_filter] using Nat.succ_le_of_lt hgt
    have hsum_lt : (S.card : ℝ) * (B₀ : ℝ) ^ 2 <
        ∑ i : Fin m, (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 :=
      calc (S.card : ℝ) * (B₀ : ℝ) ^ 2
          = ∑ _i ∈ S, (B₀ : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ S, (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun i hi => by
              have h1 : (B₀ : ℝ) <
                  |(((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ)| := by
                exact_mod_cast (by
                  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, good,
                    decide_eq_true_eq] using (Finset.mem_filter.mp hi).2 :
                  (B₀ : ℤ) < |((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs|)
              nlinarith [sq_abs (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ),
                show (0 : ℝ) ≤ (B₀ : ℝ) from Nat.cast_nonneg B₀]
        _ ≤ ∑ i : Fin m, (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
    have hmul_le : ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2 ≤ (S.card : ℝ) * (B₀ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS_ge) (sq_nonneg _)
    linarith
  ennreal_to_real using hmono

end Cslib.Probability.ModularJL
