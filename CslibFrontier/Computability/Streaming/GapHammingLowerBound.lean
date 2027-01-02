/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.GapHamming.IndexBound
public import CslibFrontier.Computability.Streaming.GapHamming.OneWay
public import CslibFrontier.Computability.Streaming.GraphStream
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Woodruff's `Ω(ε⁻²)` streaming lower bounds for `F₀` and `F_k` via Gap-Hamming Distance

This module proves the unconditional `Ω(ε⁻²)` space lower bounds of Woodruff [Woodruff2004] for
one-pass randomized streaming algorithms that `(1 ± ε)`-approximate the number of distinct
elements `F₀` or any frequency moment `F_k` (`k ≠ 1`, including `F₂`), via the elementary one-way
Gap-Hamming Distance (`GHD_N`) reduction of Jayram, Kumar and Sivakumar
[JayramKumarSivakumar2008].

## Proof architecture

1. **Elementary one-way `INDEX` compression bound**
   (`CslibFrontier.Computability.Streaming.GapHamming.IndexBound`):
   `Cslib.Streaming.oneWay_index_lower_bound_exp` proves `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`
   whenever average coordinate error over `{0, 1}^ℓ × Fin ℓ` is at most `1 / 2 - 2 * η`.
2. **Jayram–Kumar–Sivakumar one-way `GHD_N` lower bound**
   (`CslibFrontier.Computability.Streaming.GapHamming.OneWay`):
   `Cslib.Streaming.oneWay_gapHamming_lower_bound` and
   `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third` [JayramKumarSivakumar2008] prove
   `N ≤ 7056 * b + 21312` for any `1 / 3`-error one-way `GHD_N` solver with gap `√N`.
3. **Woodruff's reduction to `F₀` and all `F_k` (`k ≠ 1`)** (proved below):
   (`Cslib.Streaming.solvesOneWayGapHamming_of_solves_freqMoment`,
   `Cslib.Streaming.le_of_approx_freqMoment_fin_one_third`,
   `Cslib.Streaming.inv_sq_le_of_approx_freqMoment_one_third`,
   `Cslib.Streaming.inv_sq_le_of_approx_distinctElements_one_third`, [Woodruff2004]):
   concatenating the graph streams `graphStream u ++ graphStream v` (`GraphStream.lean`) gives
   `F₀ = N + d(u, v)` and `F_k = 2 ^ k * (N - d(u, v)) + 2 * d(u, v)` for all `k`. Whenever
   `3 * ε * N < 2 * (1 - ε) * g` (in particular `9 * ε ^ 2 * N < 1` at `g = √N`, which forces
   `ε < 1 / 3` whenever `1 ≤ N`),
   any `(1 ± ε)`-approximator for `F_k` (`k ≠ 1`) separates the two `GHD_N` regimes with constants
   independent of `k`. Embedding `Fin N × Bool ↪ Fin M` yields `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`
   whenever `1 / (5 * ε ^ 2) ≤ M`, matching the `O(ε⁻² log n)` KMV sketch
   (`CslibFrontier.Computability.Streaming.DistinctElements`) and `O(ε⁻²)` AMS sketch
   (`CslibFrontier.Computability.Streaming.AMS`) up to the logarithmic factor.

## Scope

All streaming lower bounds hold directly on canonical `Cslib.Streaming.Randomized` algorithms
(arbitrary state type `σ`, free public randomness) and reuse canonical `Cslib.Streaming.freqMoment`
and `Cslib.Streaming.graphStream`. Under the free public-coin convention of
`Cslib.Streaming.Randomized`, an additive `Ω(log M)` lower bound for constant-error `F₀` does not
hold (public-coin subsampling achieves `O(ε⁻² + log log M)` memory without charging hash seeds);
the `Ω(log M)` distinct-elements barrier applies in seed-charged / private-coin models, whereas the
`Ω(min(M, ε⁻²))` barrier proved here holds unconditionally even with free public coins.

## Main definitions

* `Cslib.Streaming.SolvesOneWayGapHamming`: a public-coin one-way `(enc, dec)` solver for the
  `N`-bit Gap-Hamming Distance problem with gap `g` and error at most `δ`.

## Main results

* `Cslib.Streaming.oneWay_index_lower_bound_exp`: deterministic one-way `INDEX_ℓ` with average
  error at most `1 / 2 - 2 * η` satisfies `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.
* `Cslib.Streaming.oneWay_gapHamming_lower_bound`,
  `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`: Jayram–Kumar–Sivakumar `Ω(N)`
  one-way lower bound for Gap-Hamming Distance (`N ≤ 7056 * b + 21312` at gap `√N`, error `1 / 3`).
* `Cslib.Streaming.solvesOneWayGapHamming_of_solves_freqMoment`: Woodruff's reduction from
  `GHD_N` to `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) in one streaming pass.
* `Cslib.Streaming.le_of_approx_freqMoment_fin_one_third`,
  `Cslib.Streaming.inv_sq_le_of_approx_freqMoment_one_third`,
  `Cslib.Streaming.inv_sq_le_of_approx_distinctElements_one_third`: Woodruff's `Ω(min(M, ε⁻²))`
  space lower bounds for `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) and distinct elements `F₀`.

## References

* [T. S. Jayram, R. Kumar, D. Sivakumar, *The One-Way Communication Complexity of Hamming
  Distance*][JayramKumarSivakumar2008]
* [D. P. Woodruff, *Optimal Space Lower Bounds for All Frequency Moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset

/-! ### Part 3: Woodruff's reduction from `GHD_N` to `F₀` and all `F_k` (`k ≠ 1`) -/

/-- **Woodruff's threshold separation on concatenated graph streams** [Woodruff2004]: for `k ≠ 1`,
`0 ≤ ε < 1`, and `3 * ε * N < 2 * (1 - ε) * g`, any `(1 ± ε)`-approximation `ans` to
`freqMoment k (graphStream u ++ graphStream v)` separates `hammingDist u v ≤ N / 2 - g` (accepted
as `true`) from `N / 2 + g ≤ hammingDist u v` (rejected as `false`) around `(3 / 2) * N` (`k = 0`)
or `((2 ^ k + 2) / 2) * N` (`k ≥ 2`). -/
theorem freqMoment_graphStream_sep {N k : ℕ} {ε g : ℝ} (hk : k ≠ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hgap : 3 * ε * N < 2 * (1 - ε) * g) (u v : BitString N) (ans : ℝ)
    (hans : |ans - freqMoment k (graphStream u ++ graphStream v)| ≤
      ε * freqMoment k (graphStream u ++ graphStream v)) :
    let thresh : ℝ := if k = 0 then (3 / 2 : ℝ) * N else ((2 ^ k + 2 : ℝ) / 2) * N
    let accept : ℝ → Bool := fun a =>
      if k = 0 then decide (a ≤ thresh) else decide (thresh ≤ a)
    ((hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - g → accept ans = true) ∧
    ((N : ℝ) / 2 + g ≤ (hammingDist u v : ℝ) → accept ans = false) := by
  intro thresh accept
  have hsum_eqR : (#{i : Fin N | u i = v i} : ℝ) + (hammingDist u v : ℝ) = (N : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using card_filter_eq_add_hammingDist u v :
      #{i : Fin N | u i = v i} + hammingDist u v = N)
  have hfmR : (freqMoment k (graphStream u ++ graphStream v) : ℝ) =
      (2 : ℝ) ^ k * ((N : ℝ) - (hammingDist u v : ℝ)) + 2 * (hammingDist u v : ℝ) := by
    rw [freqMoment_graphStream_append_eq k u v, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [show (#{i : Fin N | u i = v i} : ℝ) = (N : ℝ) - (hammingDist u v : ℝ) by linarith]
  have hlo : (1 - ε) * (freqMoment k (graphStream u ++ graphStream v) : ℝ) ≤ ans := by
    linarith [(abs_le.1 hans).1]
  have hhi : ans ≤ (1 + ε) * (freqMoment k (graphStream u ++ graphStream v) : ℝ) := by
    linarith [(abs_le.1 hans).2]
  have hgpos : 0 < g := by
    have : 0 ≤ 3 * ε * (N : ℝ) := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hf0 : (freqMoment 0 (graphStream u ++ graphStream v) : ℝ) =
        (N : ℝ) + (hammingDist u v : ℝ) := by
      rw [hfmR]
      ring
    rw [hf0] at hlo hhi
    have hεg : (1 - ε) * g ≤ (1 + ε) * g := by nlinarith
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simp only [accept, thresh, ↓reduceIte, decide_eq_true_eq]
      nlinarith
    · simp only [accept, thresh, ↓reduceIte, decide_eq_false_iff_not, not_le]
      nlinarith
  · have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsep_k : ε * (((2 : ℝ) ^ k + 2) / 2 * (N : ℝ)) <
        (1 - ε) * (((2 : ℝ) ^ k - 2) * g) := by
      have h1 : ε * (((2 : ℝ) ^ k + 2) / 2 * (N : ℝ)) ≤
          ((2 : ℝ) ^ k - 2) / 2 * (3 * ε * (N : ℝ)) := by
        have : 0 ≤ ε * (N : ℝ) := by positivity
        nlinarith
      have h2 := mul_lt_mul_of_pos_left hgap (show (0 : ℝ) < ((2 : ℝ) ^ k - 2) / 2 by linarith)
      linarith
    have hεgk : (1 - ε) * (((2 : ℝ) ^ k - 2) * g) ≤ (1 + ε) * (((2 : ℝ) ^ k - 2) * g) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hgpos.le)
    have hk0 : k ≠ 0 := hkpos.ne'
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simp only [accept, thresh, hk0, ↓reduceIte, decide_eq_true_eq]
      have hfk_ge : ((2 : ℝ) ^ k + 2) / 2 * (N : ℝ) + ((2 : ℝ) ^ k - 2) * g ≤
          (freqMoment k (graphStream u ++ graphStream v) : ℝ) := by
        rw [hfmR]
        nlinarith
      nlinarith
    · simp only [accept, thresh, hk0, ↓reduceIte, decide_eq_false_iff_not, not_le]
      have hfk_le : (freqMoment k (graphStream u ++ graphStream v) : ℝ) ≤
          ((2 : ℝ) ^ k + 2) / 2 * (N : ℝ) - ((2 : ℝ) ^ k - 2) * g := by
        rw [hfmR]
        nlinarith
      nlinarith

/-- **Woodruff's `GHD_N → F_k` reduction** [Woodruff2004]: any randomized one-pass streaming
algorithm over `Fin N × Bool` that `(1 ± ε)`-approximates `F_k` (`k ≠ 1`, `0 ≤ ε < 1`) with error
at most `δ` on streams of length at most `2 * N` and uses at most `b` bits of memory on streams of
length at most `N` yields a public-coin one-way `b`-bit solver for `GHD_N` with gap `g` and error
at most `δ`, whenever `3 * ε * N < 2 * (1 - ε) * g`. -/
theorem solvesOneWayGapHamming_of_solves_freqMoment {σ : Type*} {N b k : ℕ} {ε g δ : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hgap : 3 * ε * N < 2 * (1 - ε) * g)
    (μ : Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves δ (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)),
      SolvesOneWayGapHamming ν g δ := by
  classical
  let thresh : ℝ := if k = 0 then (3 / 2 : ℝ) * N else ((2 ^ k + 2 : ℝ) / 2) * N
  let accept : ℝ → Bool := fun ans =>
    if k = 0 then decide (ans ≤ thresh) else decide (thresh ≤ ans)
  obtain ⟨ν, hν⟩ := μ.exists_oneWay_of_spaceLE hspace graphStream graphStream accept
  have hprob_le : ∀ (u v : BitString N) (target : Bool),
      (∀ ans : ℝ, |ans - freqMoment k (graphStream u ++ graphStream v)| ≤
        ε * freqMoment k (graphStream u ++ graphStream v) → accept ans = target) →
      (ν.toOuterMeasure {p | p.2 (p.1 u) v ≠ target}).toReal ≤ δ := by
    intro u v target htarget
    have hlen : (graphStream u ++ graphStream v).length ≤ 2 * N := by
      simp only [List.length_append, length_graphStream]
      omega
    refine le_trans ?_ (hμ (graphStream u ++ graphStream v) hlen)
    rw [hν u v (length_graphStream u).le (fun z => z ≠ target), Randomized.errorProb]
    exact Probability.PMF.toOuterMeasure_toReal_mono_on_support μ fun A _ hbad hgood =>
      hbad (htarget (A.run _) hgood)
  exact ⟨ν,
    fun u v hsmall => hprob_le u v true fun ans hans =>
      (freqMoment_graphStream_sep hk hε0 hε1 hgap u v ans hans).1 hsmall,
    fun u v hbig => hprob_le u v false fun ans hans =>
      (freqMoment_graphStream_sep hk hε0 hε1 hgap u v ans hans).2 hbig⟩

/-- When `0 < N`, `0 ≤ ε`, and `9 * ε ^ 2 * N < 1`, we automatically have `ε < 1` and the
Woodruff gap-separation condition `3 * ε * N < 2 * (1 - ε) * √N` at gap `g = √N`. -/
theorem gap_sep_of_nine_mul_sq_lt_one {N : ℕ} {ε : ℝ}
    (hNpos : 0 < N) (hε0 : 0 ≤ ε) (hNε : 9 * ε ^ 2 * N < 1) :
    ε < 1 ∧ 3 * ε * N < 2 * (1 - ε) * Real.sqrt N := by
  have hNR : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hNpos
  have h9ε2 : 9 * ε ^ 2 < 1 := by nlinarith [sq_nonneg ε]
  have hε_lt : ε < 1 / 3 := by nlinarith
  have h1 : 3 * ε * (N : ℝ) < Real.sqrt N := by
    have hsq : (3 * ε * (N : ℝ)) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have : (3 * ε * (N : ℝ)) ^ 2 = (9 * ε ^ 2 * (N : ℝ)) * (N : ℝ) := by ring
      rw [this]
      nlinarith
    nlinarith [Real.sqrt_nonneg N]
  exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg N]⟩

private theorem le_of_approx_freqMoment_one_third {σ : Type*} {N b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNε : 9 * ε ^ 2 * N < 1)
    (μ : Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · omega
  obtain ⟨hε1, hsep⟩ := gap_sep_of_nine_mul_sq_lt_one hNpos hε0 hNε
  obtain ⟨ν, hν⟩ :=
    solvesOneWayGapHamming_of_solves_freqMoment hk hε0 hε1 hsep μ hμ hspace
  exact oneWay_gapHamming_lower_bound_one_third ν hν

/-- Embed `Fin N × Bool` into `Fin M` whenever `2 * N ≤ M`. -/
def pairBoolEmbedding {N M : ℕ} (hNM : 2 * N ≤ M) : Fin N × Bool ↪ Fin M where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
  inj' := by
    rintro ⟨⟨a, ha⟩, ba⟩ ⟨⟨c, hc⟩, bc⟩ h
    simp only [Fin.mk.injEq] at h
    cases ba <;> cases bc <;> simp_all <;> omega

/-- **Woodruff's `Ω(N)` space lower bound over `Fin M` at error `1 / 3`**
[Woodruff2004][JayramKumarSivakumar2008]: for any `k ≠ 1`, `0 ≤ ε`, and `N` with `2 * N ≤ M` and
`9 * ε ^ 2 * N < 1`, any one-pass randomized streaming algorithm over `Fin M` that
`(1 ± ε)`-approximates `F_k` with error at most `1 / 3` on streams of length at most `2 * N` and
uses at most `b` bits of memory on streams of length at most `N` satisfies
`N ≤ 7056 * b + 21312`. -/
theorem le_of_approx_freqMoment_fin_one_third {σ : Type*} {M N b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNM : 2 * N ≤ M)
    (hNε : 9 * ε ^ 2 * N < 1) (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  let e := pairBoolEmbedding hNM
  let μ' : Randomized σ (Fin N × Bool) ℝ := μ.map fun A => A.reduce [] e id
  have hμ' : μ'.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s)
      (2 * N) := by
    intro s hs
    have hmap := Randomized.errorProb_map_reduce_le μ [] e id s
      (R := fun t ans => |ans - freqMoment k t| ≤ ε * freqMoment k t)
      (R' := fun t ans => |ans - freqMoment k t| ≤ ε * freqMoment k t)
      (fun ans ht => by simpa only [List.nil_append, id, freqMoment_map e.injective] using ht)
    exact hmap.trans (hμ (s.map e) (by simpa [List.length_map] using hs))
  have hspace' : μ'.SpaceLE N b :=
    Randomized.SpaceLE.map_reduce [] (by simpa only [List.length_nil, Nat.zero_add] using hspace)
      e id
  exact le_of_approx_freqMoment_one_third hk hε0 hNε μ' hμ' hspace'

/-- Floor-scaling step turning a linear lower bound `N ≤ B` for every `N` with `2 * N ≤ M` and
`9 * ε ^ 2 * N < 1` into `1 / (10 * ε ^ 2) ≤ B + 1` whenever `1 / (5 * ε ^ 2) ≤ M`. -/
theorem inv_sq_le_of_floor_bound {M B : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (hbound : ∀ N : ℕ, 2 * N ≤ M → 9 * ε ^ 2 * (N : ℝ) < 1 → N ≤ B) :
    1 / (10 * ε ^ 2) ≤ (B : ℝ) + 1 := by
  set N := ⌊1 / (10 * ε ^ 2)⌋₊
  have hN_le : (N : ℝ) ≤ 1 / (10 * ε ^ 2) := Nat.floor_le (by positivity)
  have h2NM : 2 * N ≤ M := by
    have hdiv : 2 * (1 / (10 * ε ^ 2)) = 1 / (5 * ε ^ 2) := by ring
    cast_linarith
  have hNε : 9 * ε ^ 2 * (N : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left hN_le (by positivity)).trans_lt (by
      field_simp
      norm_num)
  cast_linarith [hbound N h2NM hNε, Nat.lt_floor_add_one (1 / (10 * ε ^ 2))]

/-- **Woodruff's `Ω(ε⁻²)` space lower bound for all frequency moments `F_k` (`k ≠ 1`)**
[Woodruff2004][JayramKumarSivakumar2008]: over any universe `Fin M` of size `M ≥ 1 / (5 * ε ^ 2)`
(`0 < ε`), any one-pass randomized streaming algorithm `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) with
error at most `1 / 3` on streams of length at most `M` and using at most `b` bits of memory on
streams of length at most `M / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem inv_sq_le_of_approx_freqMoment_one_third {σ : Type*} {M b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE (M / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 := by
  have h := inv_sq_le_of_floor_bound hε0 hM fun N h2NM hNε =>
    le_of_approx_freqMoment_fin_one_third hk hε0.le h2NM hNε μ
      (hμ.mono le_rfl h2NM) (hspace.mono (by omega))
  cast_linarith [h]

/-- **Woodruff's `Ω(ε⁻²)` space lower bound for distinct elements (`F₀`)**
[Woodruff2004][JayramKumarSivakumar2008]: stated directly in terms of `s.toFinset.card`. Over any
universe `Fin M` of size `M ≥ 1 / (5 * ε ^ 2)` (`0 < ε`), any one-pass randomized streaming
algorithm `(1 ± ε)`-approximating the number of distinct elements `s.toFinset.card` with error at
most `1 / 3` on streams of length at most `M` and using at most `b` bits of memory on streams of
length at most `M / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem inv_sq_le_of_approx_distinctElements_one_third {σ : Type*} {M b : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - s.toFinset.card| ≤ ε * s.toFinset.card) M)
    (hspace : μ.SpaceLE (M / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 :=
  inv_sq_le_of_approx_freqMoment_one_third (k := 0) (by decide) hε0 hM μ
    (by simpa only [freqMoment_zero] using hμ) hspace

end Cslib.Streaming
