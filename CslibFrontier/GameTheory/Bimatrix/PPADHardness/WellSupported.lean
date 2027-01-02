/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.GameTheory.Bimatrix.PPAD
public import CslibFrontier.GameTheory.Strategic.ApproxNash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-supported Nash equilibria and `PolyBimatrixNash`

This module defines `ε`-well-supported Nash equilibria (`BimatrixGame.IsWellSupportedNash`),
proves their polynomial equivalence to `ε`-approximate Nash equilibria (Lemma 2.2 of
[ChenDengTeng2009], Section 2, p. 13), and defines the rational approximate bimatrix Nash search
problem `BimatrixCode.PolyBimatrixNash` on positively normalized square bimatrix games.

## Polynomial equivalence (CDT Lemma 2.2)

1. Every `ε`-well-supported Nash equilibrium is an `ε`-approximate Nash equilibrium
   (`BimatrixGame.IsWellSupportedNash.isApproxNash`, unconditionally for all `ε : ℝ` and all
   bimatrix games).
2. Conversely, in a `[0, 1]`-normalized bimatrix game, shifting all probability mass from rows
   (respectively columns) trailing the best response by strictly more than `ε / 2` directly onto a
   pure best response converts any `(ε² / 8)`-approximate Nash equilibrium into an
   `ε`-well-supported Nash equilibrium (`BimatrixGame.isWellSupportedNash_shiftSuboptimal`).
   Because all shifted mass moves directly onto a single pure best response, the executable
   rational version `BimatrixCode.approxToWellSupported` requires no division and runs in native
   multi-tape Turing-machine polynomial time (`BimatrixCode.approxToWellSupported_polytime`).

## The `PolyBimatrixNash` search problem

For exponents `num den : ℕ`, `BimatrixCode.PolyBimatrixNash num den` asks for a polynomially
bounded rational strategy pair `(x, y)` on a positively normalized square `n × n` game whose
row and column regrets `r` satisfy `(n ^ num : ℚ) * (max 0 r) ^ den ≤ 1` when `den ≠ 0` (and
`r ≤ 0` when `den = 0`). For `den > 0`, this is equivalent over `ℝ` to an
`n ^ (-(num / den))`-approximate Nash equilibrium. Using `BimatrixNash_mem_PPAD`, we establish
`PolyBimatrixNash_mem_FNP`, `PolyBimatrixNash_searchReducible_BimatrixNash`,
`PolyBimatrixNash_mem_PPAD`, `PolyBimatrixNash_mem_TFNP`, and `PolyBimatrixNash_isTotalSearch`.

## Main definitions

* `Cslib.GameTheory.BimatrixGame.IsWellSupportedNash`: `ε`-well-supported Nash equilibrium.
* `Cslib.GameTheory.BimatrixGame.shiftSuboptimal`: division-free suboptimal-mass shift onto a pure
  best response.
* `Cslib.GameTheory.BimatrixCode.strategyPairDecoder`: total polynomial-time decoder for
  `encWitness`.
* `Cslib.GameTheory.BimatrixCode.IsPosNormalized`, `BimatrixCode.isPosNormalizedB`: positively
  normalized square rational bimatrix games (`A, B ∈ [0, 1]^{n × n}`).
* `Cslib.GameTheory.BimatrixCode.approxToWellSupported`: executable polynomial-time rational
  implementation of CDT Lemma 2.2.
* `Cslib.GameTheory.BimatrixCode.IsRationalPolyApproxNash`,
  `BimatrixCode.PolyBimatrixNash`: inverse-polynomial approximate Nash search problem.

## Main results

* `Cslib.GameTheory.BimatrixGame.isWellSupportedNash_zero_iff`: `0`-well-supported Nash coincides
  with exact Nash.
* `Cslib.GameTheory.BimatrixGame.IsWellSupportedNash.isApproxNash`: every `ε`-WSNE is an
  `ε`-approximate Nash equilibrium (CDT Lemma 2.2, part 1).
* `Cslib.GameTheory.BimatrixGame.isWellSupportedNash_shiftSuboptimal`,
  `Cslib.GameTheory.BimatrixCode.approxToWellSupported_polytime`,
  `Cslib.GameTheory.BimatrixCode.approxToWellSupported_spec`: division-free polynomial-time
  conversion from `(ε² / 8)`-approximate Nash to `ε`-WSNE (CDT Lemma 2.2, part 2).
* `Cslib.GameTheory.BimatrixCode.IsRationalPolyApproxNash.toGame_isApproxNash`,
  `Cslib.GameTheory.BimatrixCode.IsRationalPolyApproxNash.toGame_isApproxNash_nat`: exact bridge
  between rational polynomial regret bounds and `BimatrixGame.IsApproxNash`.
* `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_mem_FNP`,
  `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchReducible_BimatrixNash`,
  `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_mem_PPAD`,
  `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_mem_TFNP`,
  `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_isTotalSearch`: complexity membership and
  totality of `PolyBimatrixNash`.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 2 (pp. 10-13, Lemma 2.2).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009] (background on well-supported equilibria).
* Reuses in-repo `TFNP`, list helpers, rational encodings/decoders, and polynomial-time arithmetic
  authored by Christian Reitwiessner, Edward Lockhart, Karn Seth, OpenAI, and Samuel Schlesinger.
-/

public section

namespace Cslib.GameTheory

open Finset Matrix
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Well-supported Nash equilibria and CDT Lemma 2.2 over `ℝ` -/

namespace BimatrixGame

section WellSupported

variable {M N : Type*} [Fintype M] [Fintype N] (G : BimatrixGame M N)

/-- An **`ε`-well-supported Nash equilibrium** ([ChenDengTeng2009], Section 2, p. 13): a mixed
strategy profile `(x, y)` in which no pure strategy played with positive probability trails any
other pure strategy by strictly more than `ε`. -/
def IsWellSupportedNash (ε : ℝ) (x : M → ℝ) (y : N → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
    (∀ i i' : M, (G.A *ᵥ y) i + ε < (G.A *ᵥ y) i' → x i = 0) ∧
    (∀ j j' : N, (x ᵥ* G.B) j + ε < (x ᵥ* G.B) j' → y j = 0)

variable {G} {ε : ℝ} {x : M → ℝ} {y : N → ℝ}

/-- Unfolding characterization of `IsWellSupportedNash`. -/
theorem isWellSupportedNash_iff :
    G.IsWellSupportedNash ε x y ↔
      IsMixedStrategy x ∧ IsMixedStrategy y ∧
        (∀ i i' : M, (G.A *ᵥ y) i + ε < (G.A *ᵥ y) i' → x i = 0) ∧
        (∀ j j' : N, (x ᵥ* G.B) j + ε < (x ᵥ* G.B) j' → y j = 0) :=
  Iff.rfl

theorem IsWellSupportedNash.isMixedStrategy₁ (h : G.IsWellSupportedNash ε x y) :
    IsMixedStrategy x := h.1

theorem IsWellSupportedNash.isMixedStrategy₂ (h : G.IsWellSupportedNash ε x y) :
    IsMixedStrategy y := h.2.1

theorem IsWellSupportedNash.mono {ε' : ℝ} (h : G.IsWellSupportedNash ε x y) (hle : ε ≤ ε') :
    G.IsWellSupportedNash ε' x y :=
  ⟨h.1, h.2.1, fun i i' hlt => h.2.2.1 i i' (by linarith),
    fun j j' hlt => h.2.2.2 j j' (by linarith)⟩

@[simp, scoped grind =]
theorem isWellSupportedNash_swap :
    G.swap.IsWellSupportedNash ε y x ↔ G.IsWellSupportedNash ε x y := by
  simp only [IsWellSupportedNash, swap_A, swap_B, mulVec_transpose, vecMul_transpose]
  tauto

private lemma wsZero_iff_bestResp {ι : Type*} [Fintype ι] {z u : ι → ℝ} (hz : IsMixedStrategy z) :
    (∀ i i', u i + 0 < u i' → z i = 0) ↔ ∀ i, 0 < z i → ∀ i', u i' ≤ u i := by
  constructor
  · intro h i hi i'
    by_contra hlt
    exact hi.ne' (h i i' (by linarith))
  · intro h i i' hlt
    by_contra hne
    have hi : 0 < z i := (hz.nonneg i).lt_of_ne' hne
    linarith [h i hi i']

/-- A `0`-well-supported Nash equilibrium is precisely an exact Nash equilibrium. -/
@[simp, scoped grind =]
theorem isWellSupportedNash_zero_iff : G.IsWellSupportedNash 0 x y ↔ G.IsNash x y := by
  rw [IsWellSupportedNash, isNash_iff, isBestResponse₁_iff, isBestResponse₂_iff]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨⟨hx, fun i hi => isPureBestResponse₁_iff.2 ((wsZero_iff_bestResp hx).1 h1 i hi)⟩,
      ⟨hy, fun j hj => isPureBestResponse₂_iff.2 ((wsZero_iff_bestResp hy).1 h2 j hj)⟩⟩
  · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩
    exact ⟨hx, hy, (wsZero_iff_bestResp hx).2 (fun i hi => isPureBestResponse₁_iff.1 (h1 i hi)),
      (wsZero_iff_bestResp hy).2 (fun j hj => isPureBestResponse₂_iff.1 (h2 j hj))⟩

theorem IsNash.isWellSupportedNash (h : G.IsNash x y) {ε : ℝ} (hε : 0 ≤ ε) :
    G.IsWellSupportedNash ε x y :=
  (isWellSupportedNash_zero_iff.2 h).mono hε

private lemma ws_side_le_dotProduct {ι : Type*} [Fintype ι] {z u : ι → ℝ} {ε : ℝ}
    (hz : IsMixedStrategy z) (hws : ∀ i i', u i + ε < u i' → z i = 0) (i' : ι) :
    u i' ≤ z ⬝ᵥ u + ε := by
  have hterm : ∀ i, z i * (u i' - ε) ≤ z i * u i := fun i => by
    by_cases h0 : z i = 0
    · simp [h0]
    · have hle : u i' - ε ≤ u i := by
        by_contra hlt
        exact h0 (hws i i' (by linarith))
      exact mul_le_mul_of_nonneg_left hle (hz.nonneg i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_mul, hz.sum_eq_one, one_mul] at hsum
  change u i' - ε ≤ z ⬝ᵥ u at hsum
  linarith

/-- **CDT Lemma 2.2 (part 1):** every `ε`-well-supported Nash equilibrium is an `ε`-approximate
Nash equilibrium. -/
theorem IsWellSupportedNash.isApproxNash (h : G.IsWellSupportedNash ε x y) :
    G.IsApproxNash ε x y :=
  isApproxNash_iff_pure.2
    ⟨⟨h.1, fun i' => by
        rw [payoff₁_eq_dotProduct]
        exact ws_side_le_dotProduct h.1 h.2.2.1 i'⟩,
     ⟨h.2.1, fun j' => by
        rw [payoff₂_eq_dotProduct]
        exact ws_side_le_dotProduct h.2.1 h.2.2.2 j'⟩⟩

@[simp, scoped grind =]
theorem isWellSupportedNash_addConst {c : ℝ} :
    (G.addConst c).IsWellSupportedNash ε x y ↔ G.IsWellSupportedNash ε x y := by
  simp only [IsWellSupportedNash, addConst_A_mulVec, vecMul_addConst_B, Pi.add_apply]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_ <;>
    exact forall₂_congr fun _ _ => imp_congr_left (by constructor <;> intro h <;> linarith)

/-- Positive scaling of both payoff matrices scales the well-supported tolerance proportionally. -/
theorem isWellSupportedNash_smul_iff {c : ℝ} (hc : 0 < c) :
    (⟨c • G.A, c • G.B⟩ : BimatrixGame M N).IsWellSupportedNash (c * ε) x y ↔
      G.IsWellSupportedNash ε x y := by
  have aux (a b : ℝ) : c * a + c * ε < c * b ↔ a + ε < b := by
    rw [← mul_add, mul_lt_mul_iff_right₀ hc]
  simp only [IsWellSupportedNash, Matrix.smul_mulVec, Matrix.vecMul_smul, Pi.smul_apply,
    smul_eq_mul, aux]

/-! #### Division-free mass shift onto a pure best response (CDT Lemma 2.2, part 2) -/

/-- Shift all probability mass of `u` on pure strategies `k` with `p k + ε / 2 < p iStar` directly
onto `iStar` (division-free construction for CDT Lemma 2.2). -/
@[expose] noncomputable def shiftSuboptimal {ι : Type*} [Fintype ι]
    (u p : ι → ℝ) (iStar : ι) (ε : ℝ) : ι → ℝ :=
  letI := Classical.propDecidable
  fun i =>
    if i = iStar then u iStar + ∑ k with p k + ε / 2 < p iStar, u k
    else if p i + ε / 2 < p iStar then 0
    else u i

/-- `shiftSuboptimal u p iStar ε` preserves mixed strategies for every `0 ≤ ε`. -/
theorem isMixedStrategy_shiftSuboptimal {ι : Type*} [Fintype ι]
    {u p : ι → ℝ} (hu : IsMixedStrategy u) (iStar : ι) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMixedStrategy (shiftSuboptimal u p iStar ε) := by
  classical
  set J : Finset ι := Finset.univ.filter fun k => p k + ε / 2 < p iStar
  have hiStar_notMem : iStar ∉ J := by simp [J]; linarith
  refine isMixedStrategy_iff.2 ⟨fun i => ?_, ?_⟩
  · dsimp only [shiftSuboptimal]
    split_ifs
    · exact add_nonneg (hu.nonneg iStar) (Finset.sum_nonneg fun k _ => hu.nonneg k)
    · exact le_rfl
    · exact hu.nonneg i
  · have hpoint : ∀ i : ι, shiftSuboptimal u p iStar ε i =
        u i + (if i = iStar then ∑ k ∈ J, u k else 0) - (if i ∈ J then u i else 0) := fun i => by
      dsimp only [shiftSuboptimal]
      by_cases hi : i = iStar
      · subst hi
        simp [hiStar_notMem, J]
      · by_cases hJ : p i + ε / 2 < p iStar
        · simp [hi, hJ, J]
        · simp [hi, hJ, J]
    simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, hu.sum_eq_one]
    ring

private lemma sum_shifted_le {ι : Type*} [Fintype ι]
    {u p : ι → ℝ} (hu : IsMixedStrategy u) {iStar : ι} {ε : ℝ} (hε : 0 ≤ ε)
    (hmax : ∀ i, p i ≤ p iStar) (hreg : p iStar ≤ u ⬝ᵥ p + ε ^ 2 / 8) :
    ∑ k ∈ Finset.univ.filter (fun k => p k + ε / 2 < p iStar), u k ≤ ε / 4 := by
  classical
  set J : Finset ι := Finset.univ.filter fun k => p k + ε / 2 < p iStar
  have hgap : ∑ k, u k * (p iStar - p k) = p iStar - u ⬝ᵥ p := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu.sum_eq_one, one_mul]
    rfl
  have hsub : ∑ k ∈ J, u k * (p iStar - p k) ≤ p iStar - u ⬝ᵥ p := by
    rw [← hgap]
    exact Finset.sum_le_univ_sum_of_nonneg fun k =>
      mul_nonneg (hu.nonneg k) (sub_nonneg.2 (hmax k))
  rcases hε.eq_or_lt with rfl | hεpos
  · have hzero : ∀ k ∈ J, u k = 0 := fun k hk => by
      have hterm : u k * (p iStar - p k) ≤ 0 :=
        (Finset.single_le_sum (fun j _ => mul_nonneg (hu.nonneg j) (sub_nonneg.2 (hmax j)))
          hk).trans (by linarith)
      have hpos : 0 < p iStar - p k := by
        have := (Finset.mem_filter.1 hk).2
        linarith
      exact le_antisymm (nonpos_of_mul_nonpos_left hterm hpos) (hu.nonneg k)
    rw [Finset.sum_eq_zero hzero]
    linarith
  · have hlo : (ε / 2) * ∑ k ∈ J, u k ≤ ∑ k ∈ J, u k * (p iStar - p k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := (Finset.mem_filter.1 hk).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (hu.nonneg k)
    have hmul : (ε / 2) * ∑ k ∈ J, u k ≤ (ε / 2) * (ε / 4) := by linarith
    exact le_of_mul_le_mul_left hmul (by linarith)

private lemma abs_dotProduct_shiftSuboptimal_sub_le {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (p : ι → ℝ) {w : ι → ℝ} (hu : IsMixedStrategy u) (iStar : ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    |shiftSuboptimal u p iStar ε ⬝ᵥ w - u ⬝ᵥ w| ≤
      ∑ k ∈ Finset.univ.filter (fun k => p k + ε / 2 < p iStar), u k := by
  classical
  set J : Finset ι := Finset.univ.filter fun k => p k + ε / 2 < p iStar
  have hiStar_notMem : iStar ∉ J := by simp [J]; linarith
  have hdiff : shiftSuboptimal u p iStar ε ⬝ᵥ w - u ⬝ᵥ w =
      ∑ k ∈ J, u k * (w iStar - w k) := by
    have hpt : ∀ i : ι, (shiftSuboptimal u p iStar ε i - u i) * w i =
        (if i = iStar then (∑ k ∈ J, u k) * w iStar else 0) - (if i ∈ J then u i * w i else 0) :=
      fun i => by
        dsimp only [shiftSuboptimal]
        by_cases hi : i = iStar
        · subst hi
          simp [hiStar_notMem, J]
        · by_cases hJ : p i + ε / 2 < p iStar
          · simp [hi, hJ, J]
          · simp [hi, hJ, J]
    change (∑ i, shiftSuboptimal u p iStar ε i * w i) - ∑ i, u i * w i = _
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_mul, hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul, mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (hu.nonneg k)]
  have habs : |w iStar - w k| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [(hw iStar).2, (hw k).1],
    by linarith [(hw k).2, (hw iStar).1]⟩
  nlinarith [hu.nonneg k]

/-- **CDT Lemma 2.2 (part 2):** in any `[0, 1]`-normalized bimatrix game, shifting all suboptimal
mass (trailing the pure best response by strictly more than `ε / 2`) onto pure best responses
`iStar`, `jStar` turns every `(ε² / 8)`-approximate Nash equilibrium into an `ε`-well-supported
Nash equilibrium. -/
theorem isWellSupportedNash_shiftSuboptimal
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {u : M → ℝ} {v : N → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : G.IsApproxNash (ε ^ 2 / 8) u v)
    {iStar : M} (hiStar : ∀ i, (G.A *ᵥ v) i ≤ (G.A *ᵥ v) iStar)
    {jStar : N} (hjStar : ∀ j, (u ᵥ* G.B) j ≤ (u ᵥ* G.B) jStar) :
    G.IsWellSupportedNash ε
      (shiftSuboptimal u (G.A *ᵥ v) iStar ε) (shiftSuboptimal v (u ᵥ* G.B) jStar ε) := by
  classical
  obtain ⟨⟨hu, hbr₁⟩, ⟨hv, hbr₂⟩⟩ := isApproxNash_iff_pure.1 happrox
  set x := shiftSuboptimal u (G.A *ᵥ v) iStar ε
  set y := shiftSuboptimal v (u ᵥ* G.B) jStar ε
  have hδ₁ : ∑ k ∈ Finset.univ.filter (fun k => (G.A *ᵥ v) k + ε / 2 < (G.A *ᵥ v) iStar), u k ≤
      ε / 4 := sum_shifted_le hu hε hiStar (by simpa [payoff₁_eq_dotProduct] using hbr₁ iStar)
  have hδ₂ : ∑ k ∈ Finset.univ.filter (fun k => (u ᵥ* G.B) k + ε / 2 < (u ᵥ* G.B) jStar), v k ≤
      ε / 4 := sum_shifted_le hv hε hjStar (by simpa [payoff₂_eq_dotProduct] using hbr₂ jStar)
  have hAy : ∀ i, |(G.A *ᵥ y) i - (G.A *ᵥ v) i| ≤ ε / 4 := fun i => by
    have h := abs_dotProduct_shiftSuboptimal_sub_le (u ᵥ* G.B) hv jStar hε (hA i)
    simpa only [mulVec, dotProduct_comm (G.A i)] using h.trans hδ₂
  have hxB : ∀ j, |(x ᵥ* G.B) j - (u ᵥ* G.B) j| ≤ ε / 4 := fun j =>
    (abs_dotProduct_shiftSuboptimal_sub_le (G.A *ᵥ v) hu iStar hε (fun i => hB i j)).trans hδ₁
  refine ⟨isMixedStrategy_shiftSuboptimal hu iStar hε, isMixedStrategy_shiftSuboptimal hv jStar hε,
    fun i i' hlt => ?_, fun j j' hlt => ?_⟩
  · have h1 := abs_sub_le_iff.1 (hAy i)
    have h2 := abs_sub_le_iff.1 (hAy i')
    have hgap : (G.A *ᵥ v) i + ε / 2 < (G.A *ᵥ v) iStar := by linarith [hiStar i']
    have hne : i ≠ iStar := fun h => by
      subst h
      linarith
    simp [x, shiftSuboptimal, hne, hgap]
  · have h1 := abs_sub_le_iff.1 (hxB j)
    have h2 := abs_sub_le_iff.1 (hxB j')
    have hgap : (u ᵥ* G.B) j + ε / 2 < (u ᵥ* G.B) jStar := by linarith [hjStar j']
    have hne : j ≠ jStar := fun h => by
      subst h
      linarith
    simp [y, shiftSuboptimal, hne, hgap]

end WellSupported

end BimatrixGame

/-! ### Executable rational CDT Lemma 2.2 and `PolyBimatrixNash` -/

namespace BimatrixCode

/-- Total polynomial-time decoder for `encWitness : StrategyPair ↪ List Bool`. -/
def strategyPairDecoder : Decoder encWitness where
  decode w :=
    let p := (Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).decode w
    ⟨p.1, p.2⟩
  decode_enc s := by
    dsimp only
    have hp := (Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).decode_enc
      (s.x, s.y)
    change StrategyPair.mk
      ((Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).decode
        (encProd (encList encRat) (encList encRat) (s.x, s.y))).1
      ((Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).decode
        (encProd (encList encRat) (encList encRat) (s.x, s.y))).2 = s
    rw [hp]
  computable := by
    have hdec :=
      (Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).computableInPolyTime
    exact (hdec.of_enc_eq (encD := encWitness) (g := fun w =>
      let p := (Decoder.pair (Decoder.list Decoder.rat) (Decoder.list Decoder.rat)).decode w
      ⟨p.1, p.2⟩) fun _ => rfl).exists_degree

/-- Predicate asserting that `c` encodes a nonempty square `[0, 1]`-normalized bimatrix game
([ChenDengTeng2009], Section 2, pp. 11-12). -/
def IsPosNormalized (c : BimatrixCode) : Prop :=
  c.WellFormed ∧ c.rows = c.cols ∧
    (∀ r ∈ c.matA, ∀ q ∈ r, (0 : ℚ) ≤ q ∧ q ≤ 1) ∧
    (∀ r ∈ c.matB, ∀ q ∈ r, (0 : ℚ) ≤ q ∧ q ≤ 1)

/-- Unfolding lemma for `BimatrixCode.IsPosNormalized`. -/
theorem isPosNormalized_iff (c : BimatrixCode) :
    c.IsPosNormalized ↔
      c.WellFormed ∧ c.rows = c.cols ∧
        (∀ r ∈ c.matA, ∀ q ∈ r, (0 : ℚ) ≤ q ∧ q ≤ 1) ∧
        (∀ r ∈ c.matB, ∀ q ∈ r, (0 : ℚ) ≤ q ∧ q ≤ 1) :=
  Iff.rfl

/-- Decidable check for `BimatrixCode.IsPosNormalized`. -/
@[expose] def isPosNormalizedB (c : BimatrixCode) : Bool :=
  c.wellFormedB && decide (c.rows = c.cols) &&
    c.matA.all (fun r => r.all fun q => decide ((0 : ℚ) ≤ q) && decide (q ≤ 1)) &&
    c.matB.all (fun r => r.all fun q => decide ((0 : ℚ) ≤ q) && decide (q ≤ 1))

theorem isPosNormalized_iff_isPosNormalizedB (c : BimatrixCode) :
    c.IsPosNormalized ↔ c.isPosNormalizedB = true := by
  simp only [IsPosNormalized, isPosNormalizedB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, wellFormed_iff_wellFormedB, and_assoc]

@[fun_prop]
theorem isPosNormalizedB_polytime :
    ComputableInPolyTime isPosNormalizedB encBimatrix encBool := by
  polytime [isPosNormalizedB]

private lemma ratMat_entry_mem_Icc {mat : List (List ℚ)} {cols i j : ℕ}
    (hi : i < mat.length) (hcols : ∀ r ∈ mat, r.length = cols) (hj : j < cols)
    (hmem : ∀ r ∈ mat, ∀ q ∈ r, (0 : ℚ) ≤ q ∧ q ≤ 1) :
    (((mat.getD i []).getD j 0 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr : mat.getD i [] ∈ mat := List.getD_mem [] hi
  have hj' : j < (mat.getD i []).length := hcols _ hr ▸ hj
  have hq := hmem _ hr _ (List.getD_mem 0 hj')
  exact ⟨(Rat.cast_nonneg (K := ℝ)).2 hq.1,
    by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 hq.2⟩

theorem IsPosNormalized.toGame_A_mem_Icc {c : BimatrixCode} (hc : c.IsPosNormalized)
    (i : Fin c.rows) (j : Fin c.cols) : c.toGame.A i j ∈ Set.Icc (0 : ℝ) 1 :=
  ratMat_entry_mem_Icc i.isLt hc.1.2.2.2.1 j.isLt hc.2.2.1

theorem IsPosNormalized.toGame_B_mem_Icc {c : BimatrixCode} (hc : c.IsPosNormalized)
    (i : Fin c.rows) (j : Fin c.cols) : c.toGame.B i j ∈ Set.Icc (0 : ℝ) 1 :=
  ratMat_entry_mem_Icc (hc.1.2.2.1.symm ▸ i.isLt) hc.1.2.2.2.2 j.isLt hc.2.2.2

/-! #### Executable rational `approxToWellSupported` (CDT Lemma 2.2) -/

private def ratRowPayoffs (c : BimatrixCode) (y : List ℚ) : List ℚ :=
  (List.range c.rows).map fun i =>
    ((List.range c.cols).map fun j => (c.matA.getD i []).getD j 0 * y.getD j 0).sum

private def ratColPayoffs (c : BimatrixCode) (x : List ℚ) : List ℚ :=
  (List.range c.cols).map fun j =>
    ((List.range c.rows).map fun i => x.getD i 0 * (c.matB.getD i []).getD j 0).sum

private def shiftRatList (u pays : List ℚ) (eps : ℚ) : List ℚ :=
  let m := pays.foldl max (pays.getD 0 0)
  let n := u.length
  let iStar := ((List.range n).filter fun i => decide (m ≤ pays.getD i 0)).headD 0
  let mass := ((List.range n).map fun i =>
    if pays.getD i 0 + eps / 2 < m then u.getD i 0 else 0).sum
  (List.range n).map fun i =>
    if i = iStar then u.getD iStar 0 + mass
    else if pays.getD i 0 + eps / 2 < m then 0
    else u.getD i 0

/-- Executable division-free polynomial-time rational implementation of CDT Lemma 2.2 (part 2):
shifts suboptimal row/column probability mass directly onto pure best responses. -/
def approxToWellSupported (c : BimatrixCode) (eps : ℚ) (s : StrategyPair) :
    StrategyPair :=
  ⟨shiftRatList s.x (ratRowPayoffs c s.y) eps, shiftRatList s.y (ratColPayoffs c s.x) eps⟩

@[local fun_prop]
private theorem ratRowPayoffs_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {y : α → List ℚ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hy : ComputableInPolyTime y encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratRowPayoffs (c a) (y a)) encIn (encList encRat) := by
  polytime [ratRowPayoffs]

@[local fun_prop]
private theorem ratColPayoffs_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {x : α → List ℚ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hx : ComputableInPolyTime x encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratColPayoffs (c a) (x a)) encIn (encList encRat) := by
  polytime [ratColPayoffs]

@[local fun_prop]
private theorem shiftRatList_polytime {α : Type} {encIn : α ↪ List Bool}
    {u pays : α → List ℚ} {eps : α → ℚ}
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hpays : ComputableInPolyTime pays encIn (encList encRat))
    (heps : ComputableInPolyTime eps encIn encRat) :
    ComputableInPolyTime (fun a => shiftRatList (u a) (pays a) (eps a)) encIn (encList encRat) := by
  have h0 : ComputableInPolyTime (fun a => (pays a).getD 0 0) encIn encRat := by polytime
  have _ : ComputableInPolyTime (fun a => (pays a).foldl max ((pays a).getD 0 0)) encIn encRat :=
    rat_listMaxD.comp (h0.prod hpays)
  have _ : ComputableInPolyTime (fun a => (u a).length) encIn encUnary := by polytime
  polytime [shiftRatList]

/-- `approxToWellSupported` is computable in native multi-tape Turing-machine polynomial time. -/
@[fun_prop]
theorem approxToWellSupported_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {eps : α → ℚ} {s : α → StrategyPair}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (heps : ComputableInPolyTime eps encIn encRat)
    (hs : ComputableInPolyTime s encIn encWitness) :
    ComputableInPolyTime (fun a => approxToWellSupported (c a) (eps a) (s a))
      encIn encWitness := by
  polytime [approxToWellSupported]

private lemma shiftRatList_spec {n : ℕ} (hn : 0 < n) {u pays : List ℚ}
    (hu_len : u.length = n) (hp_len : pays.length = n) (eps : ℚ) :
    ∃ iStar : Fin n,
      (∀ i : Fin n, pays.getD i.val 0 ≤ pays.getD iStar.val 0) ∧
      (shiftRatList u pays eps).length = n ∧
      strategyVec (n := n) (shiftRatList u pays eps) =
        BimatrixGame.shiftSuboptimal (strategyVec (n := n) u)
          (fun i => (pays.getD i.val 0 : ℝ)) iStar (eps : ℝ) := by
  set m := pays.foldl max (pays.getD 0 0)
  have hle_m : ∀ i : Fin n, pays.getD i.val 0 ≤ m := fun i =>
    List.mem_le_foldl_max (List.getD_mem 0 (hp_len.symm ▸ i.isLt))
  have hex : ∃ i < n, m ≤ pays.getD i 0 := by
    rcases List.mem_cons.1 (List.max_mem (l := pays.getD 0 0 :: pays) (List.cons_ne_nil _ _)) with
      heq | hmp
    · exact ⟨0, hn, heq.le⟩
    · obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hmp
      exact ⟨i, hp_len ▸ hi, (List.getD_eq_getElem _ _ hi).symm ▸ hpi.ge⟩
  set flt := (List.range n).filter fun i => decide (m ≤ pays.getD i 0)
  have hflt_ne : flt ≠ [] := by
    obtain ⟨i, hi, him⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hi, decide_eq_true him⟩)
  have hhead_mem : flt.headD 0 ∈ flt := by
    cases h : flt with
    | nil => exact (hflt_ne h).elim
    | cons a _ => simp
  have hhead := List.mem_filter.1 hhead_mem
  have hiStar_lt : flt.headD 0 < n := List.mem_range.1 hhead.1
  have hiStar_ge : m ≤ pays.getD (flt.headD 0) 0 := of_decide_eq_true hhead.2
  have hiStar_eq : pays.getD (flt.headD 0) 0 = m :=
    le_antisymm (hle_m ⟨flt.headD 0, hiStar_lt⟩) hiStar_ge
  refine ⟨⟨flt.headD 0, hiStar_lt⟩, fun i => hiStar_eq.symm ▸ hle_m i,
    by simp [shiftRatList, hu_len], funext fun i => ?_⟩
  have hmass :
      (((List.range n).map fun k =>
          if pays.getD k 0 + eps / 2 < m then u.getD k 0 else 0).sum : ℝ) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
          (pays.getD k.val 0 : ℝ) + (eps : ℝ) / 2 < (pays.getD (flt.headD 0) 0 : ℝ)),
          strategyVec (n := n) u k := by
    rw [List.sum_map_range, Rat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt_iff : pays.getD k.val 0 + eps / 2 < m ↔
        (pays.getD k.val 0 : ℝ) + (eps : ℝ) / 2 < (pays.getD (flt.headD 0) 0 : ℝ) := by
      rw [hiStar_eq]
      exact_mod_cast Iff.rfl
    by_cases hk : pays.getD k.val 0 + eps / 2 < m
    · rw [ite_eq_left hk, ite_eq_left (hlt_iff.1 hk)]
      rfl
    · rw [ite_eq_right hk, ite_eq_right (mt hlt_iff.2 hk), Rat.cast_zero]
  dsimp only [strategyVec, shiftRatList, BimatrixGame.shiftSuboptimal]
  rw [hu_len, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
  have heq_iff : i.val = flt.headD 0 ↔ i = ⟨flt.headD 0, hiStar_lt⟩ := by
    constructor <;> intro h <;> [exact Fin.ext h; exact congrArg Fin.val h]
  have hlt_iff : pays.getD i.val 0 + eps / 2 < m ↔
      (pays.getD i.val 0 : ℝ) + (eps : ℝ) / 2 < (pays.getD (flt.headD 0) 0 : ℝ) := by
    rw [hiStar_eq]
    exact_mod_cast Iff.rfl
  by_cases h1 : i.val = flt.headD 0
  · rw [ite_eq_left h1, ite_eq_left (heq_iff.1 h1), Rat.cast_add, hmass]
    rfl
  · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.2 h1)]
    by_cases h2 : pays.getD i.val 0 + eps / 2 < m
    · rw [ite_eq_left h2, ite_eq_left (hlt_iff.1 h2), Rat.cast_zero]
    · rw [ite_eq_right h2, ite_eq_right (mt hlt_iff.2 h2)]

/-- **Soundness of executable rational CDT Lemma 2.2:** on any positively normalized game `c`,
`approxToWellSupported c eps s` maps any rational `(eps² / 8)`-approximate Nash equilibrium `s`
to a valid rational `eps`-well-supported Nash equilibrium. -/
theorem approxToWellSupported_spec {c : BimatrixCode} (hc : c.IsPosNormalized)
    {eps : ℚ} (heps : 0 ≤ eps) {s : StrategyPair}
    (hx_len : s.x.length = c.rows) (hy_len : s.y.length = c.cols)
    (happrox : c.toGame.IsApproxNash ((eps : ℝ) ^ 2 / 8) (strategyVec s.x) (strategyVec s.y)) :
    let s' := approxToWellSupported c eps s
    s'.x.length = c.rows ∧ s'.y.length = c.cols ∧
      c.toGame.IsWellSupportedNash (eps : ℝ) (strategyVec s'.x) (strategyVec s'.y) := by
  have hrow_len : (ratRowPayoffs c s.y).length = c.rows := by simp [ratRowPayoffs]
  have hcol_len : (ratColPayoffs c s.x).length = c.cols := by simp [ratColPayoffs]
  have hrow_cast : ∀ i : Fin c.rows,
      ((ratRowPayoffs c s.y).getD i.val 0 : ℝ) = (c.toGame.A *ᵥ strategyVec s.y) i := fun i => by
    rw [ratRowPayoffs, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
      List.getElem_range, List.sum_map_range]
    simp [toGame, toMatA, Matrix.mulVec, dotProduct]
  have hcol_cast : ∀ j : Fin c.cols,
      ((ratColPayoffs c s.x).getD j.val 0 : ℝ) = (strategyVec s.x ᵥ* c.toGame.B) j := fun j => by
    rw [ratColPayoffs, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
      List.getElem_range, List.sum_map_range]
    simp [toGame, toMatB, Matrix.vecMul, dotProduct]
  obtain ⟨iStar, hiStar, hx'_len, hx'_vec⟩ :=
    shiftRatList_spec hc.1.1 hx_len hrow_len eps
  obtain ⟨jStar, hjStar, hy'_len, hy'_vec⟩ :=
    shiftRatList_spec hc.1.2.1 hy_len hcol_len eps
  have hrow_fun : (fun i : Fin c.rows => ((ratRowPayoffs c s.y).getD i.val 0 : ℝ)) =
      c.toGame.A *ᵥ strategyVec s.y := funext hrow_cast
  have hcol_fun : (fun j : Fin c.cols => ((ratColPayoffs c s.x).getD j.val 0 : ℝ)) =
      strategyVec s.x ᵥ* c.toGame.B := funext hcol_cast
  dsimp only [approxToWellSupported]
  refine ⟨hx'_len, hy'_len, ?_⟩
  rw [hx'_vec, hy'_vec, hrow_fun, hcol_fun]
  exact c.toGame.isWellSupportedNash_shiftSuboptimal hc.toGame_A_mem_Icc hc.toGame_B_mem_Icc
    (by exact_mod_cast heps) happrox
    (fun i => by
      rw [← hrow_cast i, ← hrow_cast iStar]
      exact_mod_cast hiStar i)
    (fun j => by
      rw [← hcol_cast j, ← hcol_cast jStar]
      exact_mod_cast hjStar j)

/-! #### `PolyBimatrixNash`: inverse-polynomial approximate Nash in `FNP` and `PPAD` -/

/-- Exact rational inverse-polynomial approximate Nash condition at exponent `num / den`: for every
pure deviation with regret `r`, `(n ^ num : ℚ) * (max 0 r) ^ den ≤ 1` when `den ≠ 0` (and `r ≤ 0`
when `den = 0`). -/
def IsRationalPolyApproxNash (num den : ℕ) (c : BimatrixCode) (x y : List ℚ) : Prop :=
  x.length = c.rows ∧ y.length = c.cols ∧
    (∀ q ∈ x, 0 ≤ q) ∧ x.sum = 1 ∧
    (∀ q ∈ y, 0 ≤ q) ∧ y.sum = 1 ∧
    (∀ i : Fin c.rows,
      let r := (∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) -
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0
      if den = 0 then r ≤ 0 else (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1) ∧
    (∀ j : Fin c.cols,
      let r := (∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) -
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0
      if den = 0 then r ≤ 0 else (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1)

/-- Unfolding lemma for `IsRationalPolyApproxNash`. -/
theorem isRationalPolyApproxNash_iff (num den : ℕ) (c : BimatrixCode) (x y : List ℚ) :
    c.IsRationalPolyApproxNash num den x y ↔
      x.length = c.rows ∧ y.length = c.cols ∧
        (∀ q ∈ x, 0 ≤ q) ∧ x.sum = 1 ∧
        (∀ q ∈ y, 0 ≤ q) ∧ y.sum = 1 ∧
        (∀ i : Fin c.rows,
          let r := (∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) -
            ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0
          if den = 0 then r ≤ 0 else (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1) ∧
        (∀ j : Fin c.cols,
          let r := (∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) -
            ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0
          if den = 0 then r ≤ 0 else (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1) :=
  Iff.rfl

/-- Every exact rational Nash equilibrium satisfies `IsRationalPolyApproxNash num den`. -/
theorem IsRationalNash.isRationalPolyApproxNash {c : BimatrixCode} {x y : List ℚ}
    (h : c.IsRationalNash x y) (num den : ℕ) :
    c.IsRationalPolyApproxNash num den x y := by
  obtain ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, hbr1, hbr2⟩ := h
  refine ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, fun i => ?_, fun j => ?_⟩
  · have hle : (∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) -
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0 ≤ 0 :=
      sub_nonpos.2 (hbr1 i)
    dsimp only
    split_ifs with hden
    · exact hle
    · rw [max_eq_left hle, zero_pow hden, mul_zero]
      exact zero_le_one
  · have hle : (∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) -
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0 ≤ 0 :=
      sub_nonpos.2 (hbr2 j)
    dsimp only
    split_ifs with hden
    · exact hle
    · rw [max_eq_left hle, zero_pow hden, mul_zero]
      exact zero_le_one

private lemma cast_regret_row {c : BimatrixCode} (x y : List ℚ) (i : Fin c.rows) :
    (((∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) -
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0 : ℚ) :
        ℝ) =
      (c.toGame.A *ᵥ strategyVec y) i - c.toGame.payoff₁ (strategyVec x) (strategyVec y) := by
  simp only [BimatrixGame.payoff₁_eq_dotProduct, toGame, Matrix.mulVec, dotProduct,
    Matrix.map_apply, strategyVec_apply, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum,
    mul_assoc]

private lemma cast_regret_col {c : BimatrixCode} (x y : List ℚ) (j : Fin c.cols) :
    (((∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) -
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0 : ℚ) :
        ℝ) =
      (strategyVec x ᵥ* c.toGame.B) j - c.toGame.payoff₂ (strategyVec x) (strategyVec y) := by
  simp only [BimatrixGame.payoff₂_eq_dotProduct, toGame, Matrix.vecMul, dotProduct,
    Matrix.map_apply, strategyVec_apply, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- For `0 < den`, a rational solution to `IsRationalPolyApproxNash num den` is an
`n ^ (-(num / den))`-approximate Nash equilibrium of `c.toGame`. -/
theorem IsRationalPolyApproxNash.toGame_isApproxNash {num den : ℕ} {c : BimatrixCode}
    {x y : List ℚ} (hden : 0 < den)
    (h : c.IsRationalPolyApproxNash num den x y) :
    c.toGame.IsApproxNash ((c.rows : ℝ) ^ (-((num : ℝ) / (den : ℝ))))
      (strategyVec x) (strategyVec y) := by
  obtain ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, hbr1, hbr2⟩ := h
  have hrows : 0 < c.rows := Nat.pos_of_ne_zero fun h0 => by
    simp [List.eq_nil_of_length_eq_zero (hxlen.trans h0)] at hxsum
  have hnpos : (0 : ℝ) < (c.rows : ℝ) := by positivity
  set ε : ℝ := (c.rows : ℝ) ^ (-((num : ℝ) / (den : ℝ)))
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hnpos _
  have hεpow : (c.rows : ℝ) ^ num * ε ^ den = 1 := by
    rw [← Real.rpow_natCast ε den, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast (c.rows : ℝ) num,
      ← Real.rpow_add hnpos]
    have hdenne : (den : ℝ) ≠ 0 := by positivity
    rw [show (num : ℝ) + -((num : ℝ) / (den : ℝ)) * (den : ℝ) = 0 by
        field_simp [hdenne]
        ring,
      Real.rpow_zero]
  have step (r : ℚ) (hr : (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1) : (r : ℝ) ≤ ε := by
    have hrR : (c.rows : ℝ) ^ num * (max 0 (r : ℝ)) ^ den ≤ (c.rows : ℝ) ^ num * ε ^ den := by
      rw [hεpow]
      have hcast : (((c.rows : ℚ) ^ num * (max 0 r) ^ den : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hr
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero]
        using hcast
    have hpow : (max 0 (r : ℝ)) ^ den ≤ ε ^ den :=
      le_of_mul_le_mul_left hrR (by positivity)
    have hmax : max 0 (r : ℝ) ≤ ε := by
      by_contra hlt
      exact not_lt.2 hpow (pow_lt_pow_left₀ (not_le.1 hlt) hεpos.le hden.ne')
    exact (le_max_right 0 (r : ℝ)).trans hmax
  refine BimatrixGame.isApproxNash_iff_pure.2
    ⟨⟨isMixedStrategy_strategyVec hxlen hxnn hxsum, fun i => ?_⟩,
     ⟨isMixedStrategy_strategyVec hylen hynn hysum, fun j => ?_⟩⟩
  · have hi := hbr1 i
    simp only [hden.ne', ↓reduceIte] at hi
    linarith [step _ hi, cast_regret_row x y i]
  · have hj := hbr2 j
    simp only [hden.ne', ↓reduceIte] at hj
    linarith [step _ hj, cast_regret_col x y j]

/-- Specialization of `toGame_isApproxNash` to integer exponents (`den = 1`):
`maxRegret ≤ 1 / n ^ num`. -/
theorem IsRationalPolyApproxNash.toGame_isApproxNash_nat {num : ℕ} {c : BimatrixCode}
    {x y : List ℚ} (h : c.IsRationalPolyApproxNash num 1 x y) :
    c.toGame.IsApproxNash (1 / (c.rows : ℝ) ^ num) (strategyVec x) (strategyVec y) := by
  have h1 := h.toGame_isApproxNash Nat.one_pos
  have heq : (c.rows : ℝ) ^ (-((num : ℝ) / ((1 : ℕ) : ℝ))) = 1 / (c.rows : ℝ) ^ num := by
    rw [Nat.cast_one, div_one, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]
  rwa [heq] at h1

/-- **`PolyBimatrixNash num den` search problem** (`Poly_{num/den}-Bimatrix` of
[ChenDengTeng2009], Section 2, p. 12): given a positively normalized square rational bimatrix game
`c`, find a polynomially bounded canonical rational strategy pair `s` forming an
`n ^ (-(num / den))`-approximate Nash equilibrium (or `[]` when not positively normalized). -/
def PolyBimatrixNash (num den : ℕ) (c : BimatrixCode) (w : List Bool) : Prop :=
  if c.isPosNormalizedB then
    w.length ≤ witnessPoly.eval (encBimatrix c).length ∧
      ∃ s : StrategyPair, w = encWitness s ∧ c.IsRationalPolyApproxNash num den s.x s.y
  else w = []

theorem polyBimatrixNash_of_isPosNormalized {num den : ℕ} {c : BimatrixCode}
    (hc : c.IsPosNormalized) (w : List Bool) :
    PolyBimatrixNash num den c w ↔
      w.length ≤ witnessPoly.eval (encBimatrix c).length ∧
        ∃ s : StrategyPair, w = encWitness s ∧ c.IsRationalPolyApproxNash num den s.x s.y := by
  simp [PolyBimatrixNash, (isPosNormalized_iff_isPosNormalizedB c).1 hc]

theorem polyBimatrixNash_of_not_isPosNormalized {num den : ℕ} {c : BimatrixCode}
    (hc : ¬ c.IsPosNormalized) (w : List Bool) :
    PolyBimatrixNash num den c w ↔ w = [] := by
  have hf : c.isPosNormalizedB = false :=
    Bool.eq_false_iff.2 fun h => hc ((isPosNormalized_iff_isPosNormalizedB c).2 h)
  simp [PolyBimatrixNash, hf]

section Verification

private def checkRegretB (num den n : ℕ) (mix : ℚ) (pays : List ℚ) : Bool :=
  let scale : ℚ := (n : ℚ) ^ num
  pays.all fun p =>
    let r := p - mix
    if den = 0 then decide (r ≤ 0) else decide (scale * (max 0 r) ^ den ≤ 1)

private def verifyPolyApproxDecoded (num den : ℕ) (c : BimatrixCode) (w : List Bool)
    (s : StrategyPair) : Bool :=
  let pA := ratRowPayoffs c s.y
  let pB := ratColPayoffs c s.x
  let mixA := ((List.range c.rows).map fun i => s.x.getD i 0 * pA.getD i 0).sum
  let mixB := ((List.range c.cols).map fun j => s.y.getD j 0 * pB.getD j 0).sum
  decide (encWitness s = w) &&
    decide (s.x.length = c.rows) && decide (s.y.length = c.cols) &&
    s.x.all (fun q => decide ((0 : ℚ) ≤ q)) && decide (s.x.sum = 1) &&
    s.y.all (fun q => decide ((0 : ℚ) ≤ q)) && decide (s.y.sum = 1) &&
    checkRegretB num den c.rows mixA pA &&
    checkRegretB num den c.rows mixB pB

private def verifyPolyBimatrixNash (num den : ℕ) (p : BimatrixCode × List Bool) : Bool :=
  if !p.1.isPosNormalizedB then p.2.isEmpty
  else verifyPolyApproxDecoded num den p.1 p.2 (strategyPairDecoder.decode p.2)

@[local fun_prop]
private theorem checkRegretB_polytime (num den : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mix : α → ℚ} {pays : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hmix : ComputableInPolyTime mix encIn encRat)
    (hpays : ComputableInPolyTime pays encIn (encList encRat)) :
    ComputableInPolyTime (fun a => checkRegretB num den (n a) (mix a) (pays a))
      encIn encBool := by
  have _ : ComputableInPolyTime (fun a => (n a : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hn)
  have _ : ComputableInPolyTime (fun _ : α => num) encIn encUnary := const num
  have _ : ComputableInPolyTime (fun _ : α => den) encIn encUnary := const den
  polytime [checkRegretB]

private theorem verifyPolyBimatrixNash_polytime (num den : ℕ) :
    ComputableInPolyTime (verifyPolyBimatrixNash num den)
      (encProd encBimatrix encBits) encBool := by
  have _ : ComputableInPolyTime (fun s : StrategyPair => encWitness s) encWitness encBits :=
    of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : BimatrixCode × List Bool =>
      strategyPairDecoder.decode p.2) (encProd encBimatrix encBits) encWitness :=
    strategyPairDecoder.computableInPolyTime.comp (snd encBimatrix encBits)
  polytime [verifyPolyBimatrixNash, verifyPolyApproxDecoded]

private lemma verifyPolyApproxDecoded_iff (num den : ℕ) (c : BimatrixCode) (w : List Bool)
    (s : StrategyPair) :
    verifyPolyApproxDecoded num den c w s = true ↔
      w = encWitness s ∧ c.IsRationalPolyApproxNash num den s.x s.y := by
  have hpA_len : (ratRowPayoffs c s.y).length = c.rows := by simp [ratRowPayoffs]
  have hpB_len : (ratColPayoffs c s.x).length = c.cols := by simp [ratColPayoffs]
  have hpA_get (i : Fin c.rows) : (ratRowPayoffs c s.y).getD i.val 0 =
      ∑ j : Fin c.cols, c.toMatA i j * s.y.getD j.val 0 := by
    rw [ratRowPayoffs, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
      List.getElem_range, List.sum_map_range]
    rfl
  have hpB_get (j : Fin c.cols) : (ratColPayoffs c s.x).getD j.val 0 =
      ∑ i : Fin c.rows, s.x.getD i.val 0 * c.toMatB i j := by
    rw [ratColPayoffs, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
      List.getElem_range, List.sum_map_range]
    rfl
  have hmixA : ((List.range c.rows).map fun i => s.x.getD i 0 *
      (ratRowPayoffs c s.y).getD i 0).sum =
      ∑ a : Fin c.rows, ∑ j : Fin c.cols, s.x.getD a.val 0 * c.toMatA a j * s.y.getD j.val 0 := by
    rw [List.sum_map_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpA_get a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmixB : ((List.range c.cols).map fun j => s.y.getD j 0 *
      (ratColPayoffs c s.x).getD j 0).sum =
      ∑ i : Fin c.rows, ∑ b : Fin c.cols, s.x.getD i.val 0 * c.toMatB i b * s.y.getD b.val 0 := by
    rw [List.sum_map_range, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpB_get b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hchk (k : ℕ) (mix : ℚ) (pays : List ℚ) (hlen : pays.length = k) :
      checkRegretB num den c.rows mix pays = true ↔
        ∀ idx : Fin k, let r := pays.getD idx.val 0 - mix
          if den = 0 then r ≤ 0 else (c.rows : ℚ) ^ num * (max 0 r) ^ den ≤ 1 := by
    simp only [checkRegretB, List.all_eq_true]
    constructor
    · intro h idx
      have hi := h _ (List.getD_mem 0 (by omega : idx.val < pays.length))
      split_ifs at hi ⊢ <;> exact of_decide_eq_true hi
    · intro h p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      have hidx := h ⟨i, hlen ▸ hi⟩
      rw [List.getD_eq_getElem _ _ hi] at hidx
      split_ifs at hidx ⊢ <;> exact decide_eq_true hidx
  simp only [verifyPolyApproxDecoded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    hchk c.rows _ _ hpA_len, hchk c.cols _ _ hpB_len, hpA_get, hpB_get, hmixA, hmixB,
    IsRationalPolyApproxNash, eq_comm (a := encWitness s), and_assoc]

private lemma verifyPolyBimatrixNash_eq_true_iff (num den : ℕ) (c : BimatrixCode) (w : List Bool) :
    verifyPolyBimatrixNash num den (c, w) = true ↔
      if c.isPosNormalizedB then
        ∃ s : StrategyPair, w = encWitness s ∧ c.IsRationalPolyApproxNash num den s.x s.y
      else w = [] := by
  by_cases hpn : c.isPosNormalizedB = true
  · simp only [verifyPolyBimatrixNash, hpn, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [verifyPolyApproxDecoded_iff]
    exact ⟨fun ⟨hw, hr⟩ => ⟨_, hw, hr⟩, fun ⟨s, hw, hr⟩ => by
      subst hw
      rw [strategyPairDecoder.decode_enc]
      exact ⟨rfl, hr⟩⟩
  · have hf : c.isPosNormalizedB = false := Bool.eq_false_iff.2 hpn
    simp only [verifyPolyBimatrixNash, hf, Bool.not_false, ite_true, List.isEmpty_iff,
      Bool.false_eq_true, ite_false]

end Verification

/-- **`PolyBimatrixNash num den` is in `FNP`** under `encBimatrix`. -/
theorem PolyBimatrixNash_mem_FNP (num den : ℕ) : PolyBimatrixNash num den ∈ FNP encBimatrix := by
  rw [mem_FNP_iff_exists_bounded]
  refine ⟨witnessPoly, verifyPolyBimatrixNash num den, verifyPolyBimatrixNash_polytime num den,
    fun c w => ?_⟩
  rw [verifyPolyBimatrixNash_eq_true_iff]
  by_cases hpn : c.isPosNormalizedB = true
  · simp only [PolyBimatrixNash, hpn, ite_true]
  · have hf : c.isPosNormalizedB = false := Bool.eq_false_iff.2 hpn
    simp only [PolyBimatrixNash, hf, Bool.false_eq_true, ite_false]
    exact ⟨fun hw => ⟨by
        subst hw
        simp,
      hw⟩, fun h => h.2⟩

/-- `PolyBimatrixNash num den` search-reduces trivially to exact `BimatrixNash`. -/
theorem PolyBimatrixNash_searchReducible_BimatrixNash (num den : ℕ) :
    SearchReducible encBimatrix encBimatrix (PolyBimatrixNash num den) BimatrixNash := by
  refine .of_isTotalSearch BimatrixNash_isTotalSearch ComputableInPolyTime.id'
    (g := fun p => if p.1.isPosNormalizedB then p.2 else []) (by polytime) fun c w hw => ?_
  by_cases hpn : c.isPosNormalizedB = true
  · have hwf : c.wellFormedB = true :=
      (wellFormed_iff_wellFormedB c).1 ((isPosNormalized_iff_isPosNormalizedB c).2 hpn).1
    simp only [BimatrixNash, hwf, ite_true] at hw
    obtain ⟨hlen, s, rfl, hrat⟩ := hw
    simp only [PolyBimatrixNash, hpn, ite_true]
    exact ⟨hlen, s, rfl, hrat.isRationalPolyApproxNash num den⟩
  · have hf : c.isPosNormalizedB = false := Bool.eq_false_iff.2 hpn
    simp only [PolyBimatrixNash, hf, Bool.false_eq_true, ite_false]

/-- **`PolyBimatrixNash num den` is in `PPAD`.** -/
theorem PolyBimatrixNash_mem_PPAD (num den : ℕ) :
    PolyBimatrixNash num den ∈ PPAD encBimatrix :=
  (PolyBimatrixNash_searchReducible_BimatrixNash num den).mem_PPAD
    (PolyBimatrixNash_mem_FNP num den) BimatrixNash_mem_PPAD

/-- **`PolyBimatrixNash num den` is in `TFNP`.** -/
theorem PolyBimatrixNash_mem_TFNP (num den : ℕ) :
    PolyBimatrixNash num den ∈ TFNP encBimatrix :=
  PPAD_subset_TFNP (PolyBimatrixNash_mem_PPAD num den)

/-- **`PolyBimatrixNash num den` is a total search problem.** -/
theorem PolyBimatrixNash_isTotalSearch (num den : ℕ) :
    IsTotalSearch (PolyBimatrixNash num den) :=
  (PolyBimatrixNash_mem_TFNP num den).2

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

-- 2x2 coordination game with payoffs in `[0, 1]`: `A = B = [[1, 0], [0, 0]]`.
private abbrev samplePosNormGame : BimatrixCode :=
  ⟨[[1, 0], [0, 0]], [[1, 0], [0, 0]]⟩

private lemma samplePosNormGame_isPosNormalized : samplePosNormGame.IsPosNormalized := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩, rfl, ?_, ?_⟩ <;>
    intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> rfl
  · rcases hr with rfl | rfl <;> rfl
  · rcases hr with rfl | rfl <;> intro q hq <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;> norm_num
  · rcases hr with rfl | rfl <;> intro q hq <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;> norm_num

private lemma sum_sample_rows {α : Type*} [AddCommMonoid α] (f : Fin samplePosNormGame.rows → α) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h := Fintype.sum_equiv (finCongr (show samplePosNormGame.rows = 2 from rfl)) f
    (fun i => f ⟨i.val, i.isLt⟩) fun _ => rfl
  rw [h, Fin.sum_univ_two]
  rfl

private lemma sum_sample_cols {α : Type*} [AddCommMonoid α] (f : Fin samplePosNormGame.cols → α) :
    ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h := Fintype.sum_equiv (finCongr (show samplePosNormGame.cols = 2 from rfl)) f
    (fun j => f ⟨j.val, j.isLt⟩) fun _ => rfl
  rw [h, Fin.sum_univ_two]
  rfl

private lemma sampleMat_eval (i : Fin samplePosNormGame.rows) (j : Fin samplePosNormGame.cols) :
    samplePosNormGame.toMatA i j = (if i.val = 0 ∧ j.val = 0 then 1 else 0) ∧
      samplePosNormGame.toMatB i j = (if i.val = 0 ∧ j.val = 0 then 1 else 0) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hi2 : i = 0 ∨ i = 1 := by
    have : i < 2 := hi
    omega
  have hj2 : j = 0 ∨ j = 1 := by
    have : j < 2 := hj
    omega
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> simp [toMatA, toMatB]

private example :
    PolyBimatrixNash 1 1 samplePosNormGame (encWitness ⟨[1, 0], [1, 0]⟩) := by
  rw [polyBimatrixNash_of_isPosNormalized samplePosNormGame_isPosNormalized]
  have hlen : (encWitness ⟨[1, 0], [1, 0]⟩).length ≤
      witnessPoly.eval (encBimatrix samplePosNormGame).length := by
    have hL : 1 ≤ (encBimatrix samplePosNormGame).length := by
      have h1 : (encBimatrix samplePosNormGame).length =
          2 * (encList (encList encRat) samplePosNormGame.matA).length + 1 +
            (encList (encList encRat) samplePosNormGame.matB).length := by
        rw [encBimatrix_apply, length_encProd]
      omega
    have hw : (encWitness ⟨[1, 0], [1, 0]⟩).length ≤ 100 := by
      have h1 : (encRat (1 : ℚ)).length ≤ 6 := by
        rw [length_encRat]
        norm_num
      have h0 : (encRat (0 : ℚ)).length ≤ 6 := by
        rw [length_encRat]
        norm_num
      rw [encWitness_apply]
      change (encProd (encList encRat) (encList encRat) ([1, 0], [1, 0])).length ≤ 100
      rw [length_encProd, length_encList]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    rw [witnessPoly_eval]
    have hL3 : 1 ≤ (encBimatrix samplePosNormGame).length ^ 3 := Nat.one_le_pow _ _ hL
    omega
  refine ⟨hlen, ⟨[1, 0], [1, 0]⟩, rfl, rfl, rfl, ?_, by norm_num, ?_, by norm_num,
    fun i => ?_, fun j => ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · rcases i with ⟨i, hi⟩
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := hi
      omega
    rcases hi2 with rfl | rfl <;>
      simp only [sum_sample_rows, sum_sample_cols, (sampleMat_eval _ _).1] <;> norm_num [rows]
  · rcases j with ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by
      have : j < 2 := hj
      omega
    rcases hj2 with rfl | rfl <;>
      simp only [sum_sample_rows, sum_sample_cols, (sampleMat_eval _ _).2] <;> norm_num [rows]

private example :
    ¬ PolyBimatrixNash 1 1 samplePosNormGame (encWitness ⟨[0, 1], [1, 0]⟩) := by
  rw [polyBimatrixNash_of_isPosNormalized samplePosNormGame_isPosNormalized]
  rintro ⟨-, s, hs, hrat⟩
  have heq := encWitness.injective hs
  subst heq
  have hi := hrat.2.2.2.2.2.2.1 ⟨0, by decide⟩
  simp only [sum_sample_rows, sum_sample_cols, (sampleMat_eval _ _).1] at hi
  norm_num [rows] at hi

-- Non-positively-normalized game (entry `2 > 1`) accepts `[]` and rejects non-empty words.
private example : PolyBimatrixNash 1 1 ⟨[[2]], [[1]]⟩ [] := by
  have hnot : ¬ (⟨[[2]], [[1]]⟩ : BimatrixCode).IsPosNormalized := fun h => by
    have := h.2.2.1 [2] List.mem_cons_self 2 List.mem_cons_self
    norm_num at this
  exact (polyBimatrixNash_of_not_isPosNormalized hnot []).2 rfl

-- Witness that `([3/4, 1/4], [1, 0])` on `samplePosNormGame` is a `1/4`-approximate Nash
-- equilibrium (`maxRegret = 1/4`) that is NOT a `1/4`-well-supported Nash equilibrium (row 1
-- trails row 0 by `1 > 1/4` yet has weight `1/4 > 0`), while `approxToWellSupported` at `eps = 1`
-- maps it to the exact pure equilibrium `([1, 0], [1, 0])`.
private example :
    samplePosNormGame.toGame.IsApproxNash (1 / 4) (strategyVec [3 / 4, 1 / 4])
        (strategyVec [1, 0]) ∧
      ¬ samplePosNormGame.toGame.IsWellSupportedNash (1 / 4)
        (strategyVec [3 / 4, 1 / 4]) (strategyVec [1, 0]) ∧
      approxToWellSupported samplePosNormGame 1 ⟨[3 / 4, 1 / 4], [1, 0]⟩ = ⟨[1, 0], [1, 0]⟩ := by
  have hx : IsMixedStrategy (strategyVec (n := samplePosNormGame.rows) [3 / 4, 1 / 4]) :=
    isMixedStrategy_strategyVec rfl (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> norm_num) (by norm_num)
  have hy : IsMixedStrategy (strategyVec (n := samplePosNormGame.cols) [1, 0]) :=
    isMixedStrategy_strategyVec rfl (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> norm_num) (by norm_num)
  have hAy : ∀ i : Fin samplePosNormGame.rows,
      (samplePosNormGame.toGame.A *ᵥ strategyVec [1, 0]) i = if i.val = 0 then 1 else 0 := by
    rintro ⟨i, hi⟩
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := hi
      omega
    rcases hi2 with rfl | rfl <;>
      simp only [toGame, Matrix.mulVec, dotProduct, Matrix.map_apply, strategyVec_apply,
        sum_sample_cols, (sampleMat_eval _ _).1] <;> norm_num
  have hxB : ∀ j : Fin samplePosNormGame.cols,
      (strategyVec [3 / 4, 1 / 4] ᵥ* samplePosNormGame.toGame.B) j =
        if j.val = 0 then 3 / 4 else 0 := by
    rintro ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by
      have : j < 2 := hj
      omega
    rcases hj2 with rfl | rfl <;>
      simp only [toGame, Matrix.vecMul, dotProduct, Matrix.map_apply, strategyVec_apply,
        sum_sample_rows, (sampleMat_eval _ _).2] <;> norm_num
  have hp1 : samplePosNormGame.toGame.payoff₁ (strategyVec [3 / 4, 1 / 4])
      (strategyVec [1, 0]) = 3 / 4 := by
    rw [BimatrixGame.payoff₁_eq_dotProduct]
    simp only [dotProduct, sum_sample_rows, hAy, strategyVec_apply]
    norm_num
  have hp2 : samplePosNormGame.toGame.payoff₂ (strategyVec [3 / 4, 1 / 4])
      (strategyVec [1, 0]) = 3 / 4 := by
    rw [BimatrixGame.payoff₂_eq_dotProduct]
    simp only [dotProduct, sum_sample_cols, hxB, strategyVec_apply]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine BimatrixGame.isApproxNash_iff_pure.2 ⟨⟨hx, fun i => ?_⟩, ⟨hy, fun j => ?_⟩⟩
    · rw [hAy i, hp1]
      split_ifs <;> norm_num
    · rw [hxB j, hp2]
      split_ifs <;> norm_num
  · intro hws
    have h0 := hws.2.2.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by
      rw [hAy, hAy]
      norm_num)
    norm_num [strategyVec] at h0
  · simp only [approxToWellSupported, shiftRatList, ratRowPayoffs, ratColPayoffs, rows, cols]
    norm_num [List.range_succ]

end Witnesses

end BimatrixCode

end Cslib.GameTheory
