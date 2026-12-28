/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-inclusion Fourier identities and `L₁` TVD-to-uniform bounds

This module proves the combinatorial matching-inclusion identity and the Fourier-analytic total
variation distance bounds underlying the `Ω(√(n / α))` public-coin one-way classical lower bounds
for Partial Boolean Hidden Matching (`αPM` / `BHM_{n, m}`) [GavinskyKempeKerenidisRazDeWolf2007]
as well as the degree-2 Fourier bias bound for Hidden Matching (`HM_n`):

1. **Exact matching-inclusion probability (`card_partialMatching`, `prob_exists_edgeVertices_eq`):**
   Every ordered `m`-edge partial matching `M : PartialMatching n m` corresponds to `2 ^ m`
   injections `Fin m × Bool ↪ Fin (2 * n)` (`embeddingEquivPartialMatching`). For every subset
   `S ⊆ Fin (2 * n)` of even size `2 * k` (`k ≤ m ≤ n`), the exact fraction of `M` whose edges
   cover `S` as `M.edgeVertices T` for some `T ⊆ Fin m` is `choose m k / choose (2 * n) (2 * k)`
   [GavinskyKempeKerenidisRazDeWolf2007, Lemma 5].
2. **Combinatorial ratio decay (`choose_div_choose_two_mul_le`):**
   For `1 ≤ k ≤ m` with `2 * m ≤ n` (matching density `α = m / (2 * n) ∈ (0, 1 / 4]`),
   `choose m k / choose (2 * n) (2 * k) ≤ (m * k / n ^ 2) ^ k = (2 * α * k / n) ^ k`, which
   retains the linear `α`-scaling internally and specializes to `(k / (2 * n)) ^ k`.
3. **Level-`2k` and Parseval TVD-to-uniform bounds (`hm_set_expect_edge_sq_le`,
   `bhm_set_l1_bias_sq_le`, `partialMatching_expect_tvd_uniform_sq_le`,
   `exists_gamma_partialMatching_expect_tvd_uniform_le`):**
   Combining the matching-inclusion identity with the Level-`k` inequalities
   `Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow` [ODonnell2014,
   Section 9.5] and Parseval's identity bounds:
   * the expected squared degree-2 edge-parity Fourier weight for `HM_n` by
     `(9 * L ^ 2 + 3) * μ ^ 2 / (2 * n - 1)`,
   * the expected complement-distinguishing `L₁` bias `(1 / 4) * ∑ w, |p_M w - p_M (!w)|` by
     `√((9 * L ^ 2 + 3) / (4 * n))` whenever `3 * L ≤ √n`,
   * the full expected squared `L₁` total variation distance `𝔼_M[‖p_M - U‖₁²]` to the uniform
     distribution `U` on `BitString m` (retaining all nonempty Fourier modes, both even and odd
     `|T|`, and full `m`-scaling) unconditionally by `6 * m * (12 * L ^ 2 + 1) / n ^ 2`, and
   * **Gavinsky-Kempe-Kerenidis-Raz-de Wolf Theorem 1** (even-input-length `N = 2 * n`
     specialization) [GavinskyKempeKerenidisRazDeWolf2007, Section 1.1 p. 3 and Section 3.2
     p. 12]: there exists a universal constant `γ > 0` such that whenever `1 ≤ m`, `2 * m ≤ n`,
     `1 ≤ c`, `|A| ≥ 2 ^ (2 * n - c)`, and `c ≤ γ * ε * √(2 * n / α)` (with `α = m / (2 * n)`),
     we have `𝔼_M[‖p_M - U‖_tvd] ≤ ε` in the paper's Eq. (2) `L₁` TVD convention.

## Main results

* `Cslib.Communication.card_partialMatching`, `Cslib.Communication.card_partialMatching_pos`:
  exact cardinality of `PartialMatching n m`.
* `Cslib.Communication.chi_parityVec`: `χ_T(M x) = χ_{M(T)}(x)`.
* `Cslib.Communication.prob_exists_edgeVertices_eq`: exact matching-inclusion probability
  `choose m k / choose (2 * n) (2 * k)` [GavinskyKempeKerenidisRazDeWolf2007, Lemma 5].
* `Cslib.Communication.choose_div_choose_two_mul_le`:
  `choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k` for `1 ≤ k ≤ m`, `2 * m ≤ n`.
* `Cslib.Communication.hm_set_expect_edge_sq_le`: degree-2 matching Fourier bound for `HM_n`.
* `Cslib.Communication.bhm_set_l1_bias_sq_le`: complement-distinguishing `L₁` bias bound for
  `BHM_{n, m}`.
* `Cslib.Communication.partialMatching_expect_tvd_uniform_sq_le`: unconditional expected squared
  `L₁` TVD-to-uniform bound on even input length `N = 2 * n`, retaining all nonempty Fourier levels
  and `α`-scaling.
* `Cslib.Communication.exists_gamma_partialMatching_expect_tvd_uniform_le`: even-input-length
  `N = 2 * n` specialization of Theorem 1 of [GavinskyKempeKerenidisRazDeWolf2007], bounding
  `𝔼_M[‖p_M - U‖_tvd] ≤ ε` whenever `c ≤ γ * ε * √(2 * n / α)`.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Finset Real
open scoped BigOperators

/-! ### 1. Cardinality of `PartialMatching n m` and edge-orientation bijection -/

section MatchingCount

private theorem embedding_flip_injective {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) :
    Function.Injective (fun p : Fin m × Bool => e (p.fst, p.snd ^^ flip p.fst)) := by
  rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
  rcases Prod.mk.inj (e.injective h) with ⟨rfl, hs⟩
  cases b₁ <;> cases b₂ <;> cases flip r₁ <;> simp_all

private theorem embeddingEquivPartialMatching_ordered {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) (r : Fin m) :
    e (r, false ^^ decide (e (r, true) < e (r, false))) <
      e (r, true ^^ decide (e (r, true) < e (r, false))) := by
  by_cases hlt : e (r, true) < e (r, false)
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false]
    exact lt_of_le_of_ne (not_lt.mp hlt) fun h =>
      Bool.false_ne_true (congrArg Prod.snd (e.injective h))

private abbrev embeddingFlip {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) : Fin m × Bool ↪ Fin (2 * n) :=
  ⟨fun p => e (p.fst, p.snd ^^ flip p.fst), embedding_flip_injective e flip⟩

private theorem embeddingEquivPartialMatching_left_inv {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) :
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    embeddingFlip (embeddingFlip e flip) flip = e :=
  Function.Embedding.ext fun ⟨r, b⟩ => by
    change e (r, (b ^^ decide (e (r, true) < e (r, false))) ^^
      decide (e (r, true) < e (r, false))) = e (r, b)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem embeddingEquivPartialMatching_right_inv {n m : ℕ}
    (p : PartialMatching n m × (Fin m → Bool)) :
    let e := embeddingFlip p.fst.embed p.snd
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    (⟨embeddingFlip e flip, embeddingEquivPartialMatching_ordered e⟩, flip) = p := by
  rcases p with ⟨M, flip⟩
  have hflip : (fun r : Fin m =>
      decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) = flip :=
    funext fun r => by
      cases hf : flip r <;> simp [M.ordered r, (M.ordered r).le]
  refine Prod.ext (PartialMatching.ext (Function.Embedding.ext fun ⟨r, b⟩ => ?_)) hflip
  change M.embed (r, (b ^^ decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) ^^
    flip r) = M.embed (r, b)
  rw [congrFun hflip r, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Every embedding `Fin m × Bool ↪ Fin (2 * n)` uniquely decomposes into a canonically oriented
`PartialMatching n m` and a per-edge orientation flip vector `Fin m → Bool`. -/
private def embeddingEquivPartialMatching (n m : ℕ) :
    (Fin m × Bool ↪ Fin (2 * n)) ≃ PartialMatching n m × (Fin m → Bool) where
  toFun e :=
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    let M : PartialMatching n m :=
      { embed := embeddingFlip e flip
        ordered := embeddingEquivPartialMatching_ordered e }
    (M, flip)
  invFun p := embeddingFlip p.fst.embed p.snd
  left_inv := embeddingEquivPartialMatching_left_inv
  right_inv := embeddingEquivPartialMatching_right_inv

/-- Exact cardinality of `PartialMatching n m`:
`Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m)`. -/
theorem card_partialMatching (n m : ℕ) :
    Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m) := by
  have hcard := Fintype.card_congr (embeddingEquivPartialMatching n m)
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    mul_comm m 2] at hcard
  exact hcard.symm

/-- `PartialMatching n m` is nonempty whenever `m ≤ n`. -/
theorem card_partialMatching_pos {n m : ℕ} (hmn : m ≤ n) :
    0 < Fintype.card (PartialMatching n m) := by
  have h := card_partialMatching n m
  have hpos : 0 < (2 * n).descFactorial (2 * m) := Nat.descFactorial_pos.mpr (by omega)
  nlinarith [Nat.two_pow_pos m]

/-- Vertex set covered by an edge subset `T` under a raw embedding `e`. -/
private def embEdgeVertices {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n)) (T : Finset (Fin m)) :
    Finset (Fin (2 * n)) :=
  (T ×ˢ (Finset.univ : Finset Bool)).image e

private theorem embEdgeVertices_eq_partialMatching {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (T : Finset (Fin m)) :
    embEdgeVertices e T = (embeddingEquivPartialMatching n m e).fst.edgeVertices T := by
  ext v
  simp only [embEdgeVertices, PartialMatching.edgeVertices, mem_image, mem_product, mem_univ,
    and_true, Prod.exists, embeddingEquivPartialMatching, Equiv.coe_fn_mk]
  exact ⟨fun ⟨r, b, hr, h⟩ => ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, by
      simpa [Bool.xor_assoc] using h⟩,
    fun ⟨r, b, hr, h⟩ => ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, h⟩⟩

/-- Exact count of `M : PartialMatching n m` with `M.edgeVertices T = S` for fixed `|T| = k`,
`|S| = 2k`. -/
private theorem card_partialMatching_edgeVertices_eq {n m k : ℕ}
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
      Nat.choose (2 * n) (2 * k) = Fintype.card (PartialMatching n m) := by
  classical
  let cE (S' : Finset (Fin (2 * n))) : ℕ :=
    #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S')
  have hcount : cE S =
      #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) * 2 ^ m := by
    simp only [cE, card_filter]
    rw [Fintype.sum_equiv (embeddingEquivPartialMatching n m) _
      (fun p => if p.1.edgeVertices T = S then 1 else 0)
      (fun e => by rw [embEdgeVertices_eq_partialMatching]), Fintype.sum_prod_type,
      sum_congr rfl fun M _ =>
        show (∑ _ : Fin m → Bool, if M.edgeVertices T = S then 1 else 0) =
          2 ^ m * (if M.edgeVertices T = S then 1 else 0) by simp,
      ← mul_sum, mul_comm]
  have hsymm (S' : Finset (Fin (2 * n))) (hS' : #S' = 2 * k) : cE S' = cE S := by
    let e1 : {v // v ∈ S'} ≃ {v // v ∈ S} := Fintype.equivOfCardEq (by simp [hS, hS'])
    let e2 : {v // v ∉ S'} ≃ {v // v ∉ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hS, hS'])
    let σ : Equiv.Perm (Fin (2 * n)) :=
      (Equiv.sumCompl (· ∈ S')).symm.trans <|
        (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S))
    have hσ_mem (w : Fin (2 * n)) : σ w ∈ S ↔ w ∈ S' := by
      by_cases hw : w ∈ S'
      · simp [σ, hw]
      · simp [σ, hw, (e2 ⟨w, hw⟩).prop]
    simp only [cE, card_filter]
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ fun e => ?_
    simp only [show embEdgeVertices (Equiv.embeddingCongr (Equiv.refl _) σ e) T = S ↔
        embEdgeVertices e T = S' by
      simp only [Finset.ext_iff, embEdgeVertices, mem_image, Equiv.embeddingCongr_apply]
      exact ⟨fun h w => by simpa [hσ_mem w, σ.injective.eq_iff] using h (σ w),
        fun h v => by simpa [← hσ_mem (σ.symm v), ← Equiv.eq_symm_apply] using h (σ.symm v)⟩]
  have hsum : ∑ S' ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * k), cE S' =
      Fintype.card (PartialMatching n m) * 2 ^ m := by
    simp only [cE, card_eq_sum_ones]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => embEdgeVertices e T) fun e _ => by
        simp only [mem_powersetCard, subset_univ, true_and, embEdgeVertices,
          card_image_of_injective _ e.injective, card_product, hT, card_univ, Fintype.card_bool,
          mul_comm],
      sum_const, smul_eq_mul, mul_one, card_univ,
      Fintype.card_congr (embeddingEquivPartialMatching n m), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [sum_congr rfl fun S' hS' => hsymm S' (mem_powersetCard.mp hS').2, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, hcount] at hsum
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) (by linarith)

/-- `M.edgeVertices` is injective on edge subsets `T : Finset (Fin m)`. -/
private theorem edgeVertices_injective {n m : ℕ} (M : PartialMatching n m) :
    Function.Injective M.edgeVertices := by
  intro T₁ T₂ h
  ext r
  have hmem (T : Finset (Fin m)) : M.left r ∈ M.edgeVertices T ↔ r ∈ T := by
    rw [PartialMatching.mem_edgeVertices_iff]
    constructor
    · rintro ⟨r', hr', heq | heq⟩
      · exact (Prod.mk.inj (M.embed.injective heq)).1 ▸ hr'
      · exact absurd (Prod.mk.inj (M.embed.injective heq)).2 Bool.false_ne_true
    · exact fun hr => ⟨r, hr, Or.inl rfl⟩
  rw [← hmem T₁, ← hmem T₂, h]

/-- **Exact matching-inclusion probability** [GavinskyKempeKerenidisRazDeWolf2007]:
for any `S ⊆ Fin (2 * n)` of size `2 * k` (`k ≤ m ≤ n`), the fraction of `M : PartialMatching n m`
satisfying `∃ T, M.edgeVertices T = S` is exactly `choose m k / choose (2 * n) (2 * k)`. -/
theorem prob_exists_edgeVertices_eq {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    ((#(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) : ℝ) /
      Fintype.card (PartialMatching n m)) =
      (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
  classical
  have hunion :
      (Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) =
      (Finset.univ.powersetCard k).biUnion
        (fun T : Finset (Fin m) => Finset.univ.filter fun M : PartialMatching n m =>
          M.edgeVertices T = S) := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
    exact ⟨fun ⟨T, hT⟩ => ⟨T, by have := M.card_edgeVertices T; rw [hT, hS] at this; omega, hT⟩,
      fun ⟨T, _, hT⟩ => ⟨T, hT⟩⟩
  have hcard_nat :
      #(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) =
      Nat.choose m k * Fintype.card (PartialMatching n m) := by
    rw [hunion,
      card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun M h1 h2 =>
        hne (edgeVertices_injective M ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)),
      sum_mul,
      sum_congr rfl fun T hT =>
        card_partialMatching_edgeVertices_eq T (mem_powersetCard.mp hT).2 S hS,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [div_eq_div_iff (Nat.cast_pos.mpr (card_partialMatching_pos hmn)).ne'
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 * k ≤ 2 * n))).ne']
  exact_mod_cast hcard_nat

end MatchingCount

/-! ### 2. Combinatorial ratio bounds `choose m k / choose (2n) (2k) ≤ (m k / n²) ^ k` -/

section RatioBound

/-- **Alpha-retaining combinatorial ratio decay** [GavinskyKempeKerenidisRazDeWolf2007,
Section 3.2]: for `1 ≤ k ≤ m` and `2 * m ≤ n`,
`choose m k / choose (2 * n) (2 * k) ≤ (m * k / n ^ 2) ^ k`. Writing `α = m / (2 * n)` for the
matching density, `m * k / n ^ 2 = 2 * α * k / n`, retaining the linear `α`-factor needed for
Theorem 1's `√(2 * n / α)` scaling. -/
private theorem choose_div_choose_two_mul_le_mul_div_sq {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmn : 2 * m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤
      ((m : ℝ) * k / (n : ℝ) ^ 2) ^ k := by
  have hnat : ∀ k, 1 ≤ k → k ≤ m →
      Nat.choose m k * (n ^ 2) ^ k ≤ Nat.choose (2 * n) (2 * k) * (m * k) ^ k := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [zero_add, Nat.choose_one_right, Nat.choose_two_right, pow_one, mul_one, pow_one,
          show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
          Nat.mul_div_cancel_left _ two_pos]
        exact (by ring : m * n ^ 2 = n * n * m) ▸
          Nat.mul_le_mul_right m (Nat.mul_le_mul_left n (by omega))
      · have hih := ih hk_pos (by omega)
        have h2pow : 2 * k ^ k ≤ (k + 1) ^ k := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have h1 := mul_le_mul_of_nonneg_right
            (one_add_mul_le_pow (a := (k : ℝ)⁻¹)
              (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) k)]) k)
            (pow_nonneg (Nat.cast_nonneg k) k)
          rw [mul_inv_cancel₀ hk0, ← mul_pow,
            show (1 + (k : ℝ)⁻¹) * k = ((k + 1 : ℕ) : ℝ) by
              rw [add_mul, one_mul, inv_mul_cancel₀ hk0, Nat.cast_add_one]] at h1
          exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k)
        have hc1 := Nat.choose_succ_right_eq m k
        have hc2 := Nat.choose_succ_right_eq (2 * n) (2 * k)
        have hc3 := Nat.choose_succ_right_eq (2 * n) (2 * k + 1)
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (2 * k + 2) * (2 * k + 1) by positivity)
        have hstep1 : (m - k) * n ^ 2 ≤ m * (n - k) * (2 * n - (2 * k + 1)) := by
          rw [sq, ← mul_assoc]
          refine Nat.mul_le_mul ?_ (by omega)
          rw [Nat.sub_mul, Nat.mul_sub, mul_comm m k]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k (by omega)) (m * n)
        have hstep2 : (2 * k + 1) * k ^ k ≤ (k + 1) ^ (k + 1) :=
          ((Nat.mul_le_mul_right _ (by omega : 2 * k + 1 ≤ 2 * (k + 1))).trans_eq
            (by ring)).trans ((Nat.mul_le_mul_left (k + 1) h2pow).trans_eq (pow_succ' ..).symm)
        calc Nat.choose m (k + 1) * (n ^ 2) ^ (k + 1) * ((2 * k + 2) * (2 * k + 1))
            = (Nat.choose m k * (n ^ 2) ^ k) * (2 * ((m - k) * n ^ 2) * (2 * k + 1)) := by
              rw [show Nat.choose m (k + 1) * (n ^ 2) ^ (k + 1) * ((2 * k + 2) * (2 * k + 1)) =
                2 * (Nat.choose m (k + 1) * (k + 1)) * (n ^ 2) ^ (k + 1) * (2 * k + 1) by ring,
                hc1, pow_succ]
              ring
          _ ≤ Nat.choose (2 * n) (2 * k) * 2 * m ^ k *
                (((m - k) * n ^ 2) * ((2 * k + 1) * k ^ k)) :=
              (Nat.mul_le_mul_right _ hih).trans_eq <| by
                rw [mul_pow]
                ring
          _ ≤ (Nat.choose (2 * n) (2 * k) * (2 * n - 2 * k)) * (2 * n - (2 * k + 1)) *
                (m * (k + 1)) ^ (k + 1) :=
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul hstep1 hstep2)).trans_eq <| by
                rw [show 2 * n - 2 * k = 2 * (n - k) by omega, mul_pow, pow_succ]
                ring
          _ = Nat.choose (2 * n) (2 * (k + 1)) * (m * (k + 1)) ^ (k + 1) *
                ((2 * k + 2) * (2 * k + 1)) := by
              rw [← hc2, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
              linarith [congrArg (· * ((2 * k + 1) * (m * (k + 1)) ^ (k + 1))) hc3]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 * k ≤ 2 * n)))
    (by positivity)]
  exact_mod_cast (mul_comm ((m * k) ^ k) _ ▸ hnat k hk hkm)

/-- **Combinatorial ratio decay** [GavinskyKempeKerenidisRazDeWolf2007]:
for `1 ≤ k ≤ m` and `2 * m ≤ n`,
`choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`. -/
theorem choose_div_choose_two_mul_le {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : 2 * m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤ ((k : ℝ) / (2 * n)) ^ k := by
  refine (choose_div_choose_two_mul_le_mul_div_sq hk hkm hmn).trans
    (pow_le_pow_left₀ (by positivity) ?_ k)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  cast_nlinarith [hmn, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hn.le]

end RatioBound

/-! ### 3. Character identity and Fourier bias bounds for `HM_n` and `BHM_{n, m}` -/

section FourierBounds

/-- Pulling back the character `χ_T` along `x ↦ M.parityVec x` gives the character
`χ_{M.edgeVertices T}` on `BitString (2 * n)`. -/
theorem chi_parityVec {n m : ℕ} (M : PartialMatching n m) (T : Finset (Fin m))
    (x : BitString (2 * n)) :
    BitString.chi ℝ T (M.parityVec x) = BitString.chi ℝ (M.edgeVertices T) x := by
  rw [BitString.chi, BitString.chi, PartialMatching.edgeVertices,
    prod_image (fun _ _ _ _ h => M.embed.injective h), prod_product]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.prod_bool]
  change (-1 : ℝ) ^ (x (M.left r) ^^ x (M.right r)).toNat =
    (-1 : ℝ) ^ (x (M.right r)).toNat * (-1 : ℝ) ^ (x (M.left r)).toNat
  cases x (M.left r) <;> cases x (M.right r) <;> norm_num

/-- Elementary bound `(e * c * k) ^ k ≤ 6 * c` for `1 ≤ k` and `0 ≤ c` with `4 * c * k ≤ 1`. -/
private theorem exp_mul_scale_pow_le {c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hck : 4 * c * k ≤ 1) :
    (Real.exp 1 * c * k) ^ k ≤ 6 * c := by
  have htail : ∀ j : ℕ, (j : ℝ) * (3 / 4 : ℝ) ^ (j - 1) ≤ 2 := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih =>
      match j with
      | 0 | 1 | 2 => norm_num
      | j + 3 =>
        rw [Nat.add_sub_cancel, pow_succ]
        push_cast at ih ⊢
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (j + 2)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hck0 : 0 ≤ c * k := mul_nonneg hc (Nat.cast_nonneg k)
  have hratio : Real.exp 1 * c * k ≤ 3 / 4 := by nlinarith
  rw [show (Real.exp 1 * c * k) ^ k = (Real.exp 1 * c * k) * (Real.exp 1 * c * k) ^ (k - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hk]]
  calc _ ≤ (3 * c * k) * (3 / 4 : ℝ) ^ (k - 1) :=
        mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) hratio _)
          (by positivity) (by positivity)
    _ ≤ (3 * c) * 2 :=
        (by ring : (3 * c * k) * (3 / 4 : ℝ) ^ (k - 1) =
          (3 * c) * ((k : ℝ) * (3 / 4 : ℝ) ^ (k - 1))) ▸
          mul_le_mul_of_nonneg_left (htail k) (by positivity)
    _ = 6 * c := by ring

/-- Parseval bound on the sum of squared Fourier coefficients of an indicator `1_A`:
`∑ S, fourierCoeff (A.indicator 1) S ^ 2 = α`. -/
private theorem sum_fourierCoeff_sq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    ∑ S : Finset ι, BitString.fourierCoeff (A.indicator 1) S ^ 2 =
      𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x := by
  rw [← BitString.expect_sq_eq_sum_fourierCoeff_sq]
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- Level-2 Fourier weight bound for any indicator `1_A` with density `α`:
`W²[1_A] ≤ (9 * (log α⁻¹) ^ 2 + 3) * α ^ 2`. -/
private theorem levelWeight_two_indicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    BitString.levelWeight 2 (A.indicator 1) ≤
      (9 * Real.log (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) ^ 2 := by
  set α := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  set L := Real.log α⁻¹
  have hW_parseval : BitString.levelWeight 2 (A.indicator 1) ≤ α :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans_eq
      (sum_fourierCoeff_sq_indicator A)
  have hα_nn : 0 ≤ α :=
    Finset.expect_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  rcases hα_nn.eq_or_lt with hα0 | hα
  · rw [← hα0] at hW_parseval ⊢
    simpa using hW_parseval
  · have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_cases hL : 1 ≤ L
    · have hA : A.Nonempty := Set.ne_empty_iff_nonempty.mp fun h => by
        simp only [α, h, Set.indicator_empty, expect_const_zero, lt_self_iff_false] at hα
      have hW : BitString.levelWeight 2 (A.indicator 1) ≤
          (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 * α ^ 2 :=
        (sum_le_sum_of_subset_of_nonneg
            (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.le⟩)
            fun _ _ _ => sq_nonneg _).trans <|
          BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
            (k := 2) (by decide) A hA (by linarith)
      refine hW.trans <| mul_le_mul_of_nonneg_right ?_ (sq_nonneg α)
      rw [show (2 * Real.exp 1 / ((2 : ℕ) : ℝ) * L) ^ 2 = Real.exp 1 ^ 2 * L ^ 2 by
        push_cast
        ring]
      nlinarith [sq_nonneg L, show Real.exp 1 ^ 2 < 9 by nlinarith [Real.exp_pos 1]]
    · have h1 : 1 < Real.exp 1 * α :=
        (inv_lt_iff_one_lt_mul₀ hα).mp <|
          (Real.log_lt_iff_lt_exp (inv_pos.mpr hα)).mp (not_le.mp hL)
      exact hW_parseval.trans (by nlinarith [sq_nonneg L, sq_nonneg α])

/-- Average over `M : PartialMatching n m` of `∑_{T : #T = k} g (M.edgeVertices T)` equals
`(choose m k / choose (2 * n) (2 * k)) * ∑_{S : #S = 2 * k} g S`. -/
private theorem avg_partialMatching_sum_edgeVertices_card_eq {n m k : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) (g : Finset (Fin (2 * n)) → ℝ) :
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k),
        g (M.edgeVertices T) =
      ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k), g S := by
  classical
  have hinner (M : PartialMatching n m) :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k), g (M.edgeVertices T)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k),
        if (∃ T, M.edgeVertices T = S) then g S else 0 := by
    rw [← sum_filter, ← sum_image (f := g) (g := M.edgeVertices)
      (fun _ _ _ _ h => edgeVertices_injective M h)]
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨T, hT, hS⟩ => ⟨by rw [← hS, M.card_edgeVertices, hT], T, hS⟩,
      fun ⟨hS, T, hT⟩ => ⟨T, by have := M.card_edgeVertices T; rw [hT, hS] at this; omega, hT⟩⟩
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
    prob_exists_edgeVertices_eq hkm hmn S (mem_filter.mp hS).2]

/-- **Expected degree-2 matching Fourier weight bound for `HM_n`**
[BarYossefJayramKerenidis2004]: for `n ≥ 1` and any nonempty
`A : Finset (BitString (2 * n))` with density `α` and `L = log α⁻¹`,
`(1 / |PartialMatching n n|) * ∑ M, ∑ r, f̂_A({M.left r, M.right r})² ≤ (9 L² + 3) α² / (2n - 1)`.
-/
theorem hm_set_expect_edge_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (BitString (2 * n)))
    (_hA : A.Nonempty) :
    (Fintype.card (PartialMatching n n) : ℝ)⁻¹ *
      ∑ M : PartialMatching n n, ∑ r : Fin n,
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) ^ 2 /
          (2 * n - 1) := by
  classical
  have hsingle (M : PartialMatching n n) :
      (∑ r : Fin n, BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
        {M.left r, M.right r} ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => #T = 1),
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) ^ 2 := by
    refine sum_bij (fun r _ => ({r} : Finset (Fin n))) (fun _ _ => by simp)
      (fun _ _ _ _ h => singleton_injective h)
      (fun T hT => by
        obtain ⟨r, rfl⟩ := card_eq_one.mp (mem_filter.mp hT).2
        exact ⟨r, mem_univ _, rfl⟩)
      fun r _ => congrArg (fun S => BitString.fourierCoeff _ S ^ 2) <| by
        ext v
        simp only [PartialMatching.mem_edgeVertices_iff, mem_singleton, mem_insert, exists_eq_left]
  simp_rw [hsingle]
  rw [avg_partialMatching_sum_edgeVertices_card_eq (k := 1) hn le_rfl
    (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2)]
  have hch_ratio : (Nat.choose n 1 : ℝ) / (Nat.choose (2 * n) 2 : ℝ) = (2 * (n : ℝ) - 1)⁻¹ := by
    rw [Nat.choose_one_right, Nat.choose_two_right,
      show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  rw [show 2 * 1 = 2 by rfl, hch_ratio, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (levelWeight_two_indicator_le (A : Set (Fin (2 * n) → Bool)))
    (inv_nonneg.mpr (by cast_linarith [hn]))

/-- Fourier coefficient of the scaled pushforward density `w ↦ 2^m * |{x ∈ A | M x = w}| / |A|`
equals `f̂_A(M(T)) / α`. -/
private theorem fourierCoeff_parityVec_density {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) (T : Finset (Fin m)) :
    BitString.fourierCoeff
        (fun w : BitString m =>
          (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)) T =
      BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) (M.edgeVertices T) /
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) := by
  classical
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlhs : (∑ w : BitString m,
      (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card) *
        BitString.chi ℝ T w) =
      (2 ^ m : ℝ) / A.card * ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := M.parityVec) (fun _ _ => mem_univ _),
      Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
    ring
  have hind : (∑ x : BitString (2 * n),
      (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x *
        BitString.chi ℝ (M.edgeVertices T) x) =
      ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [← sum_subset (subset_univ A)]
    · exact sum_congr rfl fun x hx => by
        simp only [Set.indicator, Finset.mem_coe, ite_eq_left hx, Pi.one_apply, one_mul,
          chi_parityVec]
    · exact fun x _ hx => by simp only [Set.indicator, Finset.mem_coe, ite_eq_right hx, zero_mul]
  rw [BitString.fourierCoeff_eq_sum, BitString.fourierCoeff_eq_sum, expect_indicator_one,
    Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, hind, hlhs]
  field_simp

/-- Positive uniform expectation of the indicator of a nonempty `Finset`. -/
private theorem indicator_expect_pos {n : ℕ} {A : Finset (BitString (2 * n))} (hA : A.Nonempty) :
    0 < 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x := by
  simpa only [expect_indicator_one] using
    (by exact_mod_cast Finset.dens_pos.mpr hA : (0 : ℝ) < (A.dens : ℝ))

/-- Nonnegativity of `log (𝔼 x, 1_A x)⁻¹` for any nonempty `Finset`. -/
private theorem log_inv_indicator_expect_nonneg {n : ℕ} {A : Finset (BitString (2 * n))}
    (hA : A.Nonempty) :
    0 ≤ Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
      (1 : BitString (2 * n) → ℝ) x)⁻¹ :=
  Real.log_nonneg ((one_le_inv₀ (indicator_expect_pos hA)).mpr <| by
    simpa only [expect_indicator_one] using
      (by exact_mod_cast Finset.dens_le_one (s := A) : (A.dens : ℝ) ≤ 1))

/-- Cauchy-Schwarz and Parseval bound the squared `L₁` norm of `g : BitString m → ℝ` by the sum
of squared Fourier coefficients of `w ↦ 2 ^ m * g w`. -/
private theorem sq_sum_abs_le_sum_fourierCoeff_sq {m : ℕ} (g : BitString m → ℝ) :
    (∑ w : BitString m, |g w|) ^ 2 ≤
      ∑ T : Finset (Fin m), BitString.fourierCoeff (fun w => (2 ^ m : ℝ) * g w) T ^ 2 := by
  have hL1 : ∑ w : BitString m, |g w| = 𝔼 w : BitString m, |(2 ^ m : ℝ) * g w| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
    exact sum_congr rfl fun w _ => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
        mul_div_cancel_left₀ _ (by positivity)]
  rw [hL1, ← BitString.expect_sq_eq_sum_fourierCoeff_sq]
  simpa only [sq_abs] using Finset.sq_expect_le_expect_sq (Finset.univ : Finset (BitString m))
    (fun w => |(2 ^ m : ℝ) * g w|)

/-- For a fixed nonempty set `A ⊆ BitString (2 * n)` and matching `M : PartialMatching n m`,
the scaled difference `d_M(w) = 2^m (p_M(w) - q_M(w))` has Fourier coefficients
`0` on even `|T|` and `(2 / α) * f̂_A(M(T))` on odd `|T|`. -/
private theorem bhm_single_matching_l1_sq_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) :
    ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x) ^ 2)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2 := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hα_pos : 0 < α := indicator_expect_pos hA
  let f : BitString m → ℝ := fun w =>
    (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)
  let g : BitString m → ℝ := fun w =>
    ((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
      ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card
  have hfc (T : Finset (Fin m)) :
      BitString.fourierCoeff (fun w => (2 ^ m : ℝ) * g w) T =
        if Odd #T then
          (2 / α) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T)
        else 0 := by
    have hfun : (fun w => (2 ^ m : ℝ) * g w) = fun w => f w - f (fun r => !w r) :=
      funext fun w => mul_sub ..
    rw [hfun, BitString.fourierCoeff_sub, BitString.fourierCoeff_comp_not,
      fourierCoeff_parityVec_density A hA M T]
    rcases Nat.even_or_odd #T with hev | hodd
    · simp [Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
    · rw [ite_eq_left hodd, hodd.neg_one_pow]
      ring
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (sq_sum_abs_le_sum_fourierCoeff_sq g) (by positivity)).trans_eq
    ?_
  simp_rw [hfc, apply_ite (· ^ 2), zero_pow two_ne_zero, mul_pow, div_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [← sum_filter, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

/-- Averaging over `M : PartialMatching n m` of `∑_{1 ≤ #T} g (M.edgeVertices T)` groups by
edge-set cardinality `k ∈ [1, m]` and weights each `2k`-level sum by
`choose m k / choose (2 * n) (2 * k)`. -/
private theorem avg_partialMatching_sum_edgeVertices_nonempty {n m : ℕ} (hmn : m ≤ n)
    (g : Finset (Fin (2 * n)) → ℝ) :
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
        g (M.edgeVertices T) =
      ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k), g S := by
  classical
  have hfib (M : PartialMatching n m) :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T), g (M.edgeVertices T)) =
      ∑ k ∈ Icc 1 m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k),
        g (M.edgeVertices T) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) fun T hT =>
      mem_Icc.mpr ⟨(mem_filter.mp hT).2, (card_le_univ T).trans_eq (Fintype.card_fin m)⟩]
    exact sum_congr rfl fun k hk => sum_congr (by
      ext T
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact (mem_Icc.mp hk).1) fun _ _ => rfl
  simp_rw [hfib]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact sum_congr rfl fun k hk => avg_partialMatching_sum_edgeVertices_card_eq
    (mem_Icc.mp hk).2 hmn g

/-- Level-`2k` Fourier weight bound for indicators when `1 ≤ k ≤ L`. -/
private theorem levelWeight_two_mul_indicator_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) :
    let μ := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
    ∀ k ∈ Icc 1 m, (k : ℝ) ≤ Real.log μ⁻¹ →
      BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
        (2 * Real.exp 1 / (2 * k : ℕ) * Real.log μ⁻¹) ^ (2 * k) * μ ^ 2 := fun k hk hkL =>
  (sum_le_sum_of_subset_of_nonneg
    (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.le⟩)
    fun _ _ _ => sq_nonneg _).trans <|
      BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
        (Nat.mul_pos two_pos (mem_Icc.mp hk).1) (A : Set (BitString (2 * n)))
        (Finset.coe_nonempty.mpr hA) (by cast_linarith [hkL])

/-- Parseval bound on any filtered sum of even-degree level weights of an indicator `1_A`. -/
private theorem sum_levelWeight_two_mul_indicator_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ (Icc 1 m).filter P,
      BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
      𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x := by
  classical
  have hdisj : Set.PairwiseDisjoint (((Icc 1 m).filter P) : Set ℕ)
      (fun k => Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
      hne (Nat.mul_left_cancel two_pos ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  rw [← sum_fourierCoeff_sq_indicator (A : Set (BitString (2 * n)))]
  simp_rw [BitString.levelWeight]
  rw [← sum_biUnion hdisj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- Pure real-analytic level-sum bound combining the low-degree geometric series (for `k ≤ L`)
and the high-degree Parseval tail (for `k > L`) at an arbitrary ratio scale `c ≥ 0` with
`4 * c * m ≤ 1` and `9 * c * L ^ 2 ≤ 1 / 2`. -/
private theorem levelWeight_weighted_sum_le {n m : ℕ} {c μ L : ℝ}
    (hc : 0 ≤ c) (hcm : 4 * c * m ≤ 1) (hμ_pos : 0 < μ) (hL_def : L = Real.log μ⁻¹)
    (hr_half : 9 * c * L ^ 2 ≤ 1 / 2)
    (hratio : ∀ k ∈ Icc 1 m,
      (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤ (c * k) ^ k)
    (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * μ ^ 2)
    (hW_high : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L), W k ≤ μ) :
    ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      6 * c * (3 * L ^ 2 + 1) * μ ^ 2 := by
  set r := 9 * c * L ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hesq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hlow : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), (c * k) ^ k * W k ≤
      18 * c * L ^ 2 * μ ^ 2 := by
    have hterm : ∀ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L),
        (c * k) ^ k * W k ≤ r ^ k * μ ^ 2 := fun k hk => by
      have hkIcc := (mem_filter.mp hk).1
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hkIcc).1
      refine ((mul_le_mul_of_nonneg_left (hW_low k hkIcc (mem_filter.mp hk).2)
        (by positivity)).trans_eq (mul_assoc ..).symm).trans <|
          mul_le_mul_of_nonneg_right ?_ (sq_nonneg μ)
      rw [pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc c * (k : ℝ) * (2 * Real.exp 1 / ((2 * k : ℕ) : ℝ) * L) ^ 2
          = Real.exp 1 ^ 2 * c * L ^ 2 / k := by
            push_cast
            field_simp
        _ ≤ 9 * c * L ^ 2 / 1 := by gcongr
        _ = r := div_one _
    have hgeom : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), r ^ k ≤ 2 * r := by
      have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => r ^ k)
        (filter_subset (fun k : ℕ => (k : ℝ) ≤ L) (Icc 1 m)) fun _ _ _ => pow_nonneg hr0 _
      have hIcc : ∑ k ∈ Icc 1 m, r ^ k = r * ∑ j ∈ range m, r ^ j := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
          Finset.mul_sum]
        exact sum_congr rfl fun j _ => by rw [add_comm, pow_succ']
      have hsum_r : ∑ j ∈ range m, r ^ j ≤ 2 := by
        nlinarith [geom_sum_mul_neg r m, pow_nonneg hr0 m,
          sum_nonneg fun j (_ : j ∈ range m) => pow_nonneg hr0 j]
      nlinarith
    exact ((sum_le_sum hterm).trans_eq (Finset.sum_mul ..).symm).trans <|
      (mul_le_mul_of_nonneg_right hgeom (sq_nonneg μ)).trans_eq <| by
        dsimp only [r]
        ring
  have hhigh : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L), (c * k) ^ k * W k ≤
      6 * c * μ ^ 2 := by
    have hmul : ∀ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L),
        (c * k) ^ k ≤ 6 * c * μ := fun k hk => by
      have hkIcc := mem_Icc.mp (mem_filter.mp hk).1
      have hinv_le : μ⁻¹ ≤ Real.exp k := by
        rw [← Real.exp_log (inv_pos.mpr hμ_pos), ← hL_def]
        exact Real.exp_le_exp.mpr (not_le.mp (mem_filter.mp hk).2).le
      have h1 : μ⁻¹ * (c * k) ^ k ≤ 6 * c :=
        (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans <| by
          rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_natCast_mul, mul_one],
            ← mul_pow, ← mul_assoc]
          exact exp_mul_scale_pow_le hc hkIcc.1
            (by nlinarith [show (k : ℝ) ≤ m by exact_mod_cast hkIcc.2])
      exact ((inv_mul_le_iff₀ hμ_pos).mp h1).trans_eq (mul_comm _ _)
    exact ((sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hmul k hk) (hW0 k)).trans_eq
      (Finset.mul_sum ..).symm).trans
        ((mul_le_mul_of_nonneg_left hW_high (by positivity)).trans_eq (by ring))
  have hsum := (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hratio k hk) (hW0 k)).trans
    ((sum_filter_add_sum_filter_not (Icc 1 m) (fun k : ℕ => (k : ℝ) ≤ L)
      (fun k => (c * k) ^ k * W k)).symm.le.trans (add_le_add hlow hhigh))
  linarith [show 18 * c * L ^ 2 * μ ^ 2 + 6 * c * μ ^ 2 = 6 * c * (3 * L ^ 2 + 1) * μ ^ 2 by ring]

/-- Averaging `bhm_single_matching_l1_sq_le` over all `M : PartialMatching n m` groups matching
parities by cardinality `k ∈ [1, m]` and yields the weighted `levelWeight (2 * k)` sum. -/
private theorem bhm_avg_l1_sq_le_levelWeight_sum {n m : ℕ} (hmn : m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty) :
    let α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) := by
  classical
  intro α
  refine le_trans (b := (4 * α ^ 2)⁻¹ * ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) ^ 2)) ?_ ?_
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine sum_le_sum fun M _ => (bhm_single_matching_l1_sq_le A hA M).trans <|
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun T hT =>
        mem_filter.mpr ⟨mem_univ _, by obtain ⟨j, hj⟩ := (mem_filter.mp hT).2; omega⟩)
        fun _ _ _ => sq_nonneg _) (by positivity)
  · exact le_of_eq (congrArg _ (avg_partialMatching_sum_edgeVertices_nonempty hmn
      (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2)))

/-- **Expected complement-distinguishing `L₁` bias bound for `BHM_{n, m}`**
[GavinskyKempeKerenidisRazDeWolf2007]: for `1 ≤ n` with `2 * m ≤ n` and any nonempty
set `A : Finset (BitString (2 * n))` of density `α` with `L = log α⁻¹` satisfying `3 * L ≤ √n`,
the average over `M : PartialMatching n m` of `(1 / 4) * ∑ w, |p_M w - p_M (!w)|` has square at
most `(9 * L ^ 2 + 3) / (4 * n)`. -/
theorem bhm_set_l1_bias_sq_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty)
    (hL : 3 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ≤ Real.sqrt n) :
    ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, (1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) / (4 * n) := by
  have hcsM := Finset.sq_expect_le_expect_sq (Finset.univ : Finset (PartialMatching n m))
    fun M => (1 / 4 : ℝ) * ∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|
  simp only [Fintype.expect_eq_sum_div_card] at hcsM
  rw [div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ),
    div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ)] at hcsM
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  set L := Real.log α⁻¹
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_pos : 0 < α := indicator_expect_pos hA
  have hcm : 4 * (2 * (n : ℝ))⁻¹ * m ≤ 1 := by
    rw [mul_comm _ (m : ℝ), ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    cast_linarith [hmn]
  have hr_half : 9 * (2 * (n : ℝ))⁻¹ * L ^ 2 ≤ 1 / 2 := by
    have hL_nn : 0 ≤ L := log_inv_indicator_expect_nonneg hA
    have hLsq : 9 * L ^ 2 ≤ n := by nlinarith [Real.sq_sqrt hnr.le, Real.sqrt_nonneg n]
    rw [mul_right_comm, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hsum := levelWeight_weighted_sum_le (n := n) (m := m) (c := (2 * (n : ℝ))⁻¹)
    (by positivity) hcm hα_pos rfl hr_half
    (fun k hk => by
      simpa only [div_eq_inv_mul] using
        choose_div_choose_two_mul_le (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmn)
    (fun k => BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1))
    (fun k => BitString.levelWeight_nonneg _ _)
    (levelWeight_two_mul_indicator_le A hA)
    (sum_levelWeight_two_mul_indicator_le A _)
  refine hcsM.trans <| (bhm_avg_l1_sq_le_levelWeight_sum (by omega) A hA).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  dsimp only [α, L]
  field_simp
  ring

/-- For a fixed nonempty set `A ⊆ BitString (2 * n)` and matching `M : PartialMatching n m`,
Parseval and Cauchy-Schwarz bound the squared `L₁` TVD between the pushforward `p_M` and uniform
`U` by `μ⁻² ∑_{T ≠ ∅} f̂_A(M(T))²`, retaining all nonempty Fourier modes (both even and odd `|T|`).
-/
private theorem single_matching_tvd_uniform_sq_le {n m : ℕ}
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty) (M : PartialMatching n m) :
    (∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((2 : ℝ) ^ m)⁻¹|) ^ 2 ≤
      ((𝔼 x, (A : Set (BitString (2 * n))).indicator
          (1 : BitString (2 * n) → ℝ) x) ^ 2)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2 := by
  classical
  set μ := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hμ_pos : 0 < μ := indicator_expect_pos hA
  let g : BitString m → ℝ := fun w =>
    ((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ m)⁻¹
  have hfc (T : Finset (Fin m)) :
      BitString.fourierCoeff (fun w => (2 ^ m : ℝ) * g w) T =
        if 1 ≤ #T then
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) / μ
        else 0 := by
    have hfun : (fun w => (2 ^ m : ℝ) * g w) = fun w =>
        (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card) - 1 :=
      funext fun w => by
        simp only [g, mul_sub, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]
    rw [hfun, BitString.fourierCoeff_sub, BitString.fourierCoeff_const,
      fourierCoeff_parityVec_density A hA M T]
    by_cases hT : T = ∅
    · subst hT
      have hedge : M.edgeVertices ∅ = ∅ := by simp [PartialMatching.edgeVertices]
      rw [hedge, BitString.fourierCoeff_empty, div_self hμ_pos.ne']
      simp
    · have hcard : 1 ≤ #T := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hT)
      simp only [hT, ite_false, sub_zero, hcard, ite_true]
      rfl
  refine (sq_sum_abs_le_sum_fourierCoeff_sq g).trans_eq ?_
  simp_rw [hfc, apply_ite (· ^ 2), zero_pow two_ne_zero, div_pow, div_eq_inv_mul]
  rw [← sum_filter, ← Finset.mul_sum]

/-- **Quantitative expected squared `L₁` TVD-to-uniform bound** (even-input-length `N = 2 * n`
specialization of [GavinskyKempeKerenidisRazDeWolf2007, Section 3.2]): for even input length
`N = 2 * n`, `2 * m ≤ n`, and any nonempty `A : Finset (BitString (2 * n))` of density
`μ = 𝔼 x, 1_A x` and `L = log μ⁻¹`, the average over `M : PartialMatching n m` of the squared
`L₁` total variation distance `(∑ w, |p_M w - 2⁻ᵐ|) ^ 2` between the pushforward `p_M` of uniform
`x ∈ A` under `M.parityVec` and the uniform distribution `U` on `BitString m` is at most
`6 * m * (12 * L ^ 2 + 1) / n ^ 2`. Retains all nonempty Fourier levels (even and odd `|T|`) and
full `α = m / (2 * n)` scaling. -/
theorem partialMatching_expect_tvd_uniform_sq_le {n m : ℕ} (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty) :
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, (∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((2 : ℝ) ^ m)⁻¹|) ^ 2 ≤
      6 * (m : ℝ) * (12 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 1) / (n : ℝ) ^ 2 := by
  classical
  set μ := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  set L := Real.log μ⁻¹
  have hμ_pos : 0 < μ := indicator_expect_pos hA
  by_cases hr : 9 * ((m : ℝ) / (n : ℝ) ^ 2) * L ^ 2 ≤ 1 / 2
  · refine le_trans (b := (μ ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1)) ?_ ?_
    · simp_rw [BitString.levelWeight]
      rw [← avg_partialMatching_sum_edgeVertices_nonempty (by omega)
        (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2),
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      exact sum_le_sum fun M _ => single_matching_tvd_uniform_sq_le A hA M
    · have hcm : 4 * ((m : ℝ) / (n : ℝ) ^ 2) * m ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one (by positivity)]
          nlinarith [show 2 * (m : ℝ) ≤ n by exact_mod_cast hmn]
      have hsum := levelWeight_weighted_sum_le (n := n) (m := m) (c := (m : ℝ) / (n : ℝ) ^ 2)
        (by positivity) hcm hμ_pos rfl hr
        (fun k hk => by simpa only [div_mul_eq_mul_div] using
          choose_div_choose_two_mul_le_mul_div_sq (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmn)
        (fun k => BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1))
        (fun k => BitString.levelWeight_nonneg _ _)
        (levelWeight_two_mul_indicator_le A hA) (sum_levelWeight_two_mul_indicator_le A _)
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
      rw [show (μ ^ 2)⁻¹ * (6 * ((m : ℝ) / (n : ℝ) ^ 2) * (3 * L ^ 2 + 1) * μ ^ 2) =
          6 * (m : ℝ) * (3 * L ^ 2 + 1) / (n : ℝ) ^ 2 by
        rw [mul_comm (μ ^ 2)⁻¹, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hμ_pos.ne'), mul_one]
        ring]
      gcongr
      nlinarith
  · refine le_trans (b := (4 : ℝ)) ?_ ?_
    · have htvd_le_two (M : PartialMatching n m) :
          ∑ w : BitString m,
            |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ m)⁻¹| ≤ 2 := by
        refine (sum_le_sum fun w _ => (abs_sub _ _).trans_eq <| by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]).trans_eq ?_
        rw [sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum,
          Finset.sum_card_fiberwise_eq_card_filter,
          Finset.filter_true_of_mem fun _ _ => mem_univ _,
          div_self (by exact_mod_cast hA.card_pos.ne'), sum_const, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_inv_cancel₀ (by positivity)]
        norm_num
      exact (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => (4 : ℝ)) fun M _ => by
        nlinarith [htvd_le_two M, sum_nonneg fun w (_ : w ∈ Finset.univ) =>
          abs_nonneg (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
            ((2 : ℝ) ^ m)⁻¹)]) (by positivity)).trans_eq <| by
        rw [sum_const, card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_pos.mpr (card_partialMatching_pos (by omega))).ne']
    · rw [show 6 * (m : ℝ) * (12 * L ^ 2 + 1) / (n : ℝ) ^ 2 =
        72 * ((m : ℝ) / (n : ℝ) ^ 2) * L ^ 2 + 6 * (m : ℝ) / (n : ℝ) ^ 2 by ring]
      linarith [not_le.mp hr, show (0 : ℝ) ≤ 6 * (m : ℝ) / (n : ℝ) ^ 2 by positivity]

/-- **Gavinsky-Kempe-Kerenidis-Raz-de Wolf Theorem 1 (even-input-length `N = 2 * n`
specialization)** [GavinskyKempeKerenidisRazDeWolf2007, Section 1.1 p. 3 and Section 3.2 p. 12]:
specializing the paper's ambient input length to even `N = 2 * n`, there exists a universal
constant `γ > 0` (independent of `n`, `m`, `A`, `c`, and `ε`) such that for every `1 ≤ m` with
`2 * m ≤ n` (matching density `α = m / (2 * n) ∈ (0, 1 / 4]`), every `c ≥ 1`, every
`A : Finset (BitString (2 * n))` with `|A| ≥ 2 ^ (2 * n - c)`, and every `ε : ℝ` satisfying
`c ≤ γ * ε * √(2 * n / α)`, the expected `L₁` total variation distance (Eq. (2)) between the
pushforward `p_M` of uniform `x ∈ A` under `M.parityVec` and the uniform distribution `U` on
`BitString m` is at most `ε`. -/
theorem exists_gamma_partialMatching_expect_tvd_uniform_le :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ (n m : ℕ), 1 ≤ m → 2 * m ≤ n →
        ∀ (A : Finset (BitString (2 * n))) (c ε : ℝ),
          1 ≤ c →
          (2 : ℝ) ^ ((2 * n : ℝ) - c) ≤ A.card →
          c ≤ γ * ε * Real.sqrt ((2 * n : ℝ) / ((m : ℝ) / (2 * n))) →
          (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
            ∑ M : PartialMatching n m, ∑ w : BitString m,
              |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
                ((2 : ℝ) ^ m)⁻¹| ≤ ε := by
  refine ⟨1 / 18, by norm_num, fun n m hm hmn A c ε hc1 hAcard hc => ?_⟩
  have hA : A.Nonempty := Finset.card_pos.mp <| by
    exact_mod_cast lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hAcard
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := by
    nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 * n : ℝ) / ((m : ℝ) / (2 * n)))]
  have hsqrt_sq : Real.sqrt ((2 * n : ℝ) / ((m : ℝ) / (2 * n))) ^ 2 = 4 * (n : ℝ) ^ 2 / m := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  set μ := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hμ_pos : 0 < μ := indicator_expect_pos hA
  have hinv_le : μ⁻¹ ≤ (2 : ℝ) ^ c := by
    rw [show μ = (A.card : ℝ) / (2 : ℝ) ^ (2 * n) by
      rw [show μ = (A.dens : ℝ) from expect_indicator_one A, Finset.dens, NNRat.cast_div,
        NNRat.cast_natCast, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat],
      inv_div, div_le_iff₀ (by exact_mod_cast hA.card_pos)]
    have hpow : (2 : ℝ) ^ ((2 * n : ℝ) - c) = (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ c := by
      rw [Real.rpow_sub zero_lt_two,
        show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by
          push_cast
          ring,
        Real.rpow_natCast]
    rw [hpow, div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two c)] at hAcard
    exact hAcard.trans_eq (mul_comm _ _)
  have hL_nn : 0 ≤ Real.log μ⁻¹ := log_inv_indicator_expect_nonneg hA
  have hL_le : Real.log μ⁻¹ ≤ c :=
    ((Real.log_le_log (inv_pos.mpr hμ_pos) hinv_le).trans_eq (Real.log_rpow zero_lt_two c)).trans
      ((mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
        (by linarith)).trans_eq (mul_one c))
  have hcsM := Finset.sq_expect_le_expect_sq (Finset.univ : Finset (PartialMatching n m))
    fun M => ∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ m)⁻¹|
  simp only [Fintype.expect_eq_sum_div_card] at hcsM
  rw [div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ),
    div_eq_inv_mul _ (Fintype.card (PartialMatching n m) : ℝ)] at hcsM
  have hmc : (m : ℝ) * c ^ 2 / (n : ℝ) ^ 2 ≤ 4 * (1 / 18 * ε) ^ 2 := by
    have hcsq : c ^ 2 ≤ (1 / 18 * ε) ^ 2 * (4 * (n : ℝ) ^ 2 / m) :=
      (by nlinarith : c ^ 2 ≤
        (1 / 18 * ε * Real.sqrt ((2 * n : ℝ) / ((m : ℝ) / (2 * n)))) ^ 2).trans_eq
        (by rw [mul_pow, hsqrt_sq])
    have h1 := mul_le_mul_of_nonneg_left hcsq (by positivity : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) ^ 2)
    refine (by ring : (m : ℝ) * c ^ 2 / (n : ℝ) ^ 2 = (m : ℝ) / (n : ℝ) ^ 2 * c ^ 2) ▸
      h1.trans_eq (by field_simp)
  have hbound := hcsM.trans (partialMatching_expect_tvd_uniform_sq_le hmn A hA)
  have h12 : 6 * (m : ℝ) * (12 * Real.log μ⁻¹ ^ 2 + 1) / (n : ℝ) ^ 2 ≤
      78 * ((m : ℝ) * c ^ 2 / (n : ℝ) ^ 2) :=
    (show 6 * (m : ℝ) * (12 * Real.log μ⁻¹ ^ 2 + 1) / (n : ℝ) ^ 2 ≤
      6 * (m : ℝ) * (13 * c ^ 2) / (n : ℝ) ^ 2 by
        gcongr
        nlinarith).trans_eq (by ring)
  nlinarith [sq_nonneg ε,
    show (0 : ℝ) ≤ (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ m)⁻¹| by
      positivity]

/-- Concrete separation witness at `n = 10, m = 2`: on the even-degree parity hyperplane
`A = {x | parityOn {0, 1, 2, 3} x = false}` (`|A| = 2 ^ 19`), the complement-distinguishing bias
of `bhm_set_l1_bias_sq_le` vanishes identically (all odd-`|T|` Fourier modes are `0`), while the
full TVD-to-uniform of `partialMatching_expect_tvd_uniform_sq_le` is strictly positive and
non-trivially bounded below `1`. -/
private example :
    let S₀ : Finset (Fin 20) := {0, 1, 2, 3}
    let A : Finset (BitString 20) := Finset.univ.filter fun x => Cslib.parityOn S₀ x = false
    ((Fintype.card (PartialMatching 10 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 10 2, (1 / 4 : ℝ) * ∑ w : BitString 2,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) = 0 ∧
    0 < (Fintype.card (PartialMatching 10 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 10 2, (∑ w : BitString 2,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ 2)⁻¹|) ^ 2 ∧
    (Fintype.card (PartialMatching 10 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 10 2, (∑ w : BitString 2,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ 2)⁻¹|) ^ 2 < 1 := by
  intro S₀ A
  have hcardA : A.card = 2 ^ 19 := by
    simpa [A, Fintype.card_fin] using
      Cslib.card_filter_parityOn_eq (by decide : S₀.Nonempty) false
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hμ : 𝔼 x, (A : Set (BitString 20)).indicator (1 : BitString 20 → ℝ) x = 1 / 2 := by
    rw [expect_indicator_one, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      hcardA, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hfc_two (S : Finset (Fin 20)) (hS : #S = 2) :
      BitString.fourierCoeff ((A : Set (BitString 20)).indicator 1) S = 0 := by
    have hind : (A : Set (BitString 20)).indicator (1 : BitString 20 → ℝ) =
        fun x => (1 / 2 : ℝ) * (1 + BitString.chi ℝ S₀ x) := funext fun x => by
      rw [BitString.chi_eq_signVal_parityOn]
      cases hp : Cslib.parityOn S₀ x
      · simp only [A, Set.indicator, Finset.mem_coe, mem_filter, mem_univ, hp, true_and, ↓reduceIte,
          Pi.one_apply, BitString.signVal]
        norm_num
      · simp [A, Set.indicator, hp, BitString.signVal]
    rw [hind, BitString.fourierCoeff_const_mul, BitString.fourierCoeff_add,
      BitString.fourierCoeff_const, BitString.fourierCoeff_chi]
    have h1 : S ≠ ∅ := fun h => by simp [h] at hS
    have h2 : S₀ ≠ S := fun h => absurd (h ▸ hS) (by decide)
    simp [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun M _ => sq_eq_zero_iff.mp <|
      le_antisymm ((bhm_single_matching_l1_sq_le (n := 10) (m := 2) A hA M).trans_eq ?_)
        (sq_nonneg _))
    refine mul_eq_zero_of_right _ (sum_eq_zero fun T hT => ?_)
    obtain ⟨k, hk⟩ := (mem_filter.mp hT).2
    have hTle : #T ≤ 2 := (card_le_univ T).trans_eq (Fintype.card_fin 2)
    have hcard : #(M.edgeVertices T) = 2 := by
      rw [M.card_edgeVertices]
      omega
    rw [hfc_two _ hcard, zero_pow two_ne_zero]
  · let M₀ : PartialMatching 10 2 :=
      { embed := ⟨fun p => ⟨2 * p.1.val + p.2.toNat, by cases p.2 <;> dsimp <;> omega⟩, by
          rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
          have hv : 2 * r₁.val + b₁.toNat = 2 * r₂.val + b₂.toNat := Fin.mk.inj h
          cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv <;>
            first | omega | exact Prod.ext (Fin.ext (show r₁.val = r₂.val by omega)) rfl⟩
        ordered := fun r => show 2 * r.val + 0 < 2 * r.val + 1 by omega }
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (card_partialMatching_pos (by omega))))
      (sum_pos' (fun _ _ => sq_nonneg _) ⟨M₀, mem_univ _, sq_pos_of_pos <|
        sum_pos' (fun _ _ => abs_nonneg _) ⟨fun r => decide (r = 1), mem_univ _, abs_pos.mpr ?_⟩⟩)
    have hempty : A.filter (fun x => M₀.parityVec x = fun r => decide (r = 1)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hpar => by
        have hx0 : Cslib.parityOn S₀ x = false := (mem_filter.mp hx).2
        rw [show Cslib.parityOn S₀ x = ((x 0 ^^ x 1) ^^ (x 2 ^^ x 3)) by
          rw [show S₀ = insert 0 (insert 1 (insert 2 {3})) from rfl,
            Cslib.parityOn_insert (by decide), Cslib.parityOn_insert (by decide),
            Cslib.parityOn_insert (by decide), Cslib.parityOn_singleton, Bool.xor_assoc],
          show (x 0 ^^ x 1) = false from congrFun hpar 0,
          show (x 2 ^^ x 3) = true from congrFun hpar 1] at hx0
        exact Bool.noConfusion hx0
    rw [hempty, card_empty, Nat.cast_zero, zero_div, zero_sub]
    norm_num
  · refine (partialMatching_expect_tvd_uniform_sq_le (n := 10) (m := 2) (by omega) A hA).trans_lt ?_
    rw [hμ, one_div, inv_inv]
    nlinarith [Real.log_two_lt_d9, Real.log_pos one_lt_two]

/-- Concrete non-vacuous evaluation of `exists_gamma_partialMatching_expect_tvd_uniform_le` at
`ε = 1 / 2 < 1`, `m = 1`, `c = 1`, showing `0 < 𝔼_M[‖p_M - U‖₁] ≤ 1 / 2` on a degree-2 parity
half-space of size `2 ^ (2 * n - 1)`. -/
private example :
    ∃ (n : ℕ) (A : Finset (BitString (2 * n))),
      0 < (Fintype.card (PartialMatching n 1) : ℝ)⁻¹ *
        ∑ M : PartialMatching n 1, ∑ w : BitString 1,
          |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ 1)⁻¹| ∧
      (Fintype.card (PartialMatching n 1) : ℝ)⁻¹ *
        ∑ M : PartialMatching n 1, ∑ w : BitString 1,
          |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card - ((2 : ℝ) ^ 1)⁻¹| ≤
        1 / 2 := by
  obtain ⟨γ, hγ, hthm⟩ := exists_gamma_partialMatching_expect_tvd_uniform_le
  let n : ℕ := max 2 ⌈2 / γ⌉₊
  have hn2 : 2 ≤ n := le_max_left _ _
  let S₀ : Finset (Fin (2 * n)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  let A : Finset (BitString (2 * n)) := Finset.univ.filter fun x => Cslib.parityOn S₀ x = false
  have hcardA : A.card = 2 ^ (2 * n - 1) := by
    have hS0ne : S₀.Nonempty := Finset.insert_nonempty (⟨0, by omega⟩ : Fin (2 * n)) _
    simpa [A, Fintype.card_fin] using Cslib.card_filter_parityOn_eq hS0ne false
  refine ⟨n, A, ?_, ?_⟩
  · let M₀ : PartialMatching n 1 :=
      { embed := ⟨fun p => ⟨if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩, by
          rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
          have hv := congrArg Fin.val h
          dsimp only at hv
          cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
          · exact Prod.ext (Subsingleton.elim _ _) rfl
          · omega
          · omega
          · exact Prod.ext (Subsingleton.elim _ _) rfl⟩
        ordered := fun _ => show (0 : ℕ) < 1 by omega }
    have hcardM : (0 : ℝ) < Fintype.card (PartialMatching n 1) :=
      Nat.cast_pos.mpr (card_partialMatching_pos (by omega))
    refine mul_pos (inv_pos.mpr hcardM) (sum_pos' (fun _ _ =>
      sum_nonneg fun _ _ => abs_nonneg _) ⟨M₀, mem_univ _, ?_⟩)
    refine sum_pos' (fun _ _ => abs_nonneg _) ⟨fun _ => true, mem_univ _, abs_pos.mpr ?_⟩
    have hempty : A.filter (fun x => M₀.parityVec x = fun _ => true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hpar
      have hx0 : Cslib.parityOn S₀ x = false := (mem_filter.mp hx).2
      have h0 : (x ⟨0, by omega⟩ ^^ x ⟨1, by omega⟩) = true := congrFun hpar 0
      have hne : (⟨0, by omega⟩ : Fin (2 * n)) ∉ ({⟨1, by omega⟩} : Finset (Fin (2 * n))) := by
        simp [Fin.ext_iff]
      have hS0 : Cslib.parityOn S₀ x = (x ⟨0, by omega⟩ ^^ x ⟨1, by omega⟩) := by
        rw [show S₀ = insert ⟨0, by omega⟩ {⟨1, by omega⟩} from rfl,
          Cslib.parityOn_insert hne, Cslib.parityOn_singleton]
      rw [hS0, h0] at hx0
      exact Bool.noConfusion hx0
    rw [hempty, card_empty, Nat.cast_zero, zero_div, zero_sub]
    norm_num
  · refine hthm n 1 le_rfl (by omega) A 1 (1 / 2) le_rfl ?_ ?_
    · rw [hcardA, show (2 * (n : ℝ) - 1) = ((2 * n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring, Real.rpow_natCast]
      norm_cast
    · have hng : 2 / γ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have hsq : Real.sqrt ((2 * (n : ℝ)) / ((1 : ℕ) / (2 * (n : ℝ)))) = 2 * (n : ℝ) := by
        rw [Nat.cast_one, div_div_eq_mul_div, div_one, ← sq, Real.sqrt_sq (by positivity)]
      rw [hsq]
      linarith [(div_le_iff₀ hγ).mp hng]

end FourierBounds

end Cslib.Communication
