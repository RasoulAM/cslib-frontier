/-
Copyright (c) 2026 Vincent Liew, Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.Fin.CardFilter

/-!
# Correlation immunity, Siegenthaler's theorem, and the Fon-Der-Flaass bound

A Boolean function `f` is *`k`th-order correlation immune* if, read as signs, its Fourier
coefficients vanish on every nonempty set of at most `k` coordinates
(`Cslib.BitString.IsCorrelationImmune`); it is *`k`-resilient* if it is moreover unbiased,
`𝔼 x, signVal (f x) = 0` [O'Donnell, Definition 6.15][ODonnell2014]. Fixing at most `k`
coordinates of a correlation immune function then leaves the proportion of its true points
unchanged (`Cslib.BitString.IsCorrelationImmune.card_filter_mul_two_pow`), the direction
(1) ⇒ (2) of [O'Donnell, Corollary 6.14][ODonnell2014] for Boolean functions.

**Siegenthaler's Theorem** bounds the `𝔽₂`-degree of such functions: a `k`th-order correlation
immune function on `n` coordinates has `𝔽₂`-degree at most `n - k`
(`Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub`), and a `k`-resilient one with
`k < n - 1` has `𝔽₂`-degree at most `n - k - 1`
(`Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`)
[O'Donnell, Siegenthaler's Theorem and Proposition 6.24][ODonnell2014]. Both bounds hold for the
total degree over every commutative ring of characteristic two, of which `ZMod 2` is the instance
in the source.

For biased (`𝔼 x, signVal (f x) ≠ 0`), nonconstant `k`th-order correlation immune Boolean
functions on `n` coordinates, the **correlation-immunity bound** (Fon-Der-Flaass, 2007;
[O'Donnell, Theorem 6.25 and Exercise 6.14(b)][ODonnell2014]) gives `3 * (k + 1) ≤ 2 * n`,
i.e., `k + 1 ≤ (2 / 3) * n` (`Cslib.BitString.IsCorrelationImmune.three_mul_succ_le_two_mul_card`).
Its proof uses the multilinear squaring lemma
(`Cslib.BitString.fourierCoeff_sq_of_forall_card_gt_two_thirds`)
[O'Donnell, Exercise 6.14(a)][ODonnell2014]: if every nonzero Fourier coefficient of `p` on a
nonempty set has size strictly above `(2 / 3) * n`, then `(p ^ 2)^ (S) = 2 * p^(∅) * p^(S)` for
every `S` with `|S| > (2 / 3) * n`, because `#S + #T + #(T ∆ S) = 2 * #(S ∪ T) ≤ 2 * n` forbids
cross-terms. The printed statement of Theorem 6.25 omits the nonconstancy hypothesis, which is
necessary since constant functions are `k`th-order correlation immune and biased for every `k`.

Three explicit families witness the sharpness of Siegenthaler's Theorem, Proposition 6.24, and
Theorem 6.25 [O'Donnell, Exercise 6.15][ODonnell2014]:
* for every `k + 1 < n`, a `k`-resilient function on `Fin n` of `𝔽₂`-degree `n - k - 1`
  (`Cslib.BitString.exists_isCorrelationImmune_unbiased_totalDegree_eq`);
* for every `n ≥ 2` (in particular `n ≥ 3`), a `1`st-order correlation immune function on `Fin n`
  of `𝔽₂`-degree `n - 1` (`Cslib.BitString.exists_isCorrelationImmune_one_totalDegree_eq`);
* for every positive `n` divisible by `3`, a nonconstant biased `(2 * n / 3 - 1)`th-order
  correlation immune function on `Fin n`
  (`Cslib.BitString.exists_isCorrelationImmune_biased_two_thirds`).

The textbook definitions, statements, and exercises here are checked against the arXiv edition of
O'Donnell's book [ODonnell2014]. The book names the degree theorem after Siegenthaler
[Siegenthaler1984]; that 1984 paper was not read, so nothing here is checked against it.

## Main definitions

* `Cslib.BitString.IsCorrelationImmune`: `k`th-order correlation immunity.

## Main results

* `Cslib.BitString.IsCorrelationImmune.card_filter_mul_two_pow`: fixing at most `k` coordinates
  keeps the proportion of true points.
* `Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub`: Siegenthaler's Theorem.
* `Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`: Proposition 6.24.
* `Cslib.BitString.fourierCoeff_sq_of_forall_card_gt_two_thirds`: multilinear squaring lemma
  (Exercise 6.14(a)).
* `Cslib.BitString.IsCorrelationImmune.three_mul_succ_le_two_mul_card`: Theorem 6.25 and
  Exercise 6.14(b).
* `Cslib.BitString.exists_isCorrelationImmune_unbiased_totalDegree_eq`,
  `Cslib.BitString.exists_isCorrelationImmune_one_totalDegree_eq`,
  `Cslib.BitString.exists_isCorrelationImmune_biased_two_thirds`: Exercise 6.15(a)–(c).

## Usage

Open `Cslib.BitString`. The definition is exposed, so a client proves `IsCorrelationImmune k f`
by `fun S hS hk => …` from the vanishing of each coefficient; `fourierCoeff_signVal` turns a
coefficient into a Hamming distance to a parity, which `decide` evaluates for small fixed `ι`.
`k`-resilience is the pair of hypotheses `IsCorrelationImmune k f` and `𝔼 x, signVal (f x) = 0`
taken by `IsCorrelationImmune.totalDegree_le_card_sub_sub_one`; it has no separate name because
`Cslib.BitString.IsResilient` already names resilience against coalitions, a different notion.
The source states Siegenthaler's Theorem for `k < n`; with truncated subtraction the bound
`n - k` also holds for `k ≥ n`, where correlation immunity forces `f` to be constant. The
hypothesis `k < n - 1` of Proposition 6.24 is written `k + 1 < Fintype.card ι` and is needed: at
`k = n - 1` the parity of all coordinates is `k`-resilient and has `𝔽₂`-degree `1`. Theorem 6.25
requires `∃ x y, f x ≠ f y` (omitted in the printed statement); an inline example shows the
constant `false` on `Fin 1` violates `3 * (k + 1) ≤ 2 * n`. The checked clients in
[CslibFrontierTests/BooleanAnalysis.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysis.lean)
attain both Siegenthaler bounds: `(x₀ ⊕ x₁) ∧ (x₁ ⊕ x₂)`, the case `m = 1` of
[O'Donnell, Example 6.16][ODonnell2014], is first-order correlation immune, true on a quarter of
the cube and of `𝔽₂`-degree `2 = 3 - 1`, and `x₀ ⊕ x₁ ⊕ (x₂ ∧ x₃)` is `1`-resilient of
`𝔽₂`-degree `2 = 4 - 1 - 1`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [T. Siegenthaler, *Correlation-immunity of nonlinear combining functions for cryptographic
  applications*][Siegenthaler1984]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Boolean function is **`k`th-order correlation immune** if, read as signs, its Fourier
coefficients vanish on every nonempty set of at most `k` coordinates: it is `(0, k)`-regular
[O'Donnell, Definitions 6.11 and 6.15][ODonnell2014]. Not to be confused with
`Cslib.BitString.IsResilient`, resilience against coalitions. -/
@[expose] def IsCorrelationImmune (k : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S ≤ k → fourierCoeff (fun x => signVal (f x)) S = 0

/-- The uniform average of an indicator on the cube is its number of points over `2 ^ n`. -/
private theorem expect_ite_eq_card_div (p : (ι → Bool) → Prop) [DecidablePred p] :
    𝔼 x, (if p x then (1 : ℝ) else 0) = #{x | p x} / 2 ^ Fintype.card ι := by
  simpa [Set.indicator_apply, dens, Fintype.card_fun] using
    expect_indicator_one (K := ℝ) ({x | p x} : Finset (ι → Bool))

/-- **Fixing at most `k` coordinates keeps the proportion of true points**
[O'Donnell, Corollary 6.14, (1) ⇒ (2)][ODonnell2014]: if `f` is `k`th-order correlation immune
and `#K ≤ k`, the subcube where the coordinates in `K` agree with `b` holds a `2 ^ (-#K)` share of
the true points of `f`. The proof is Plancherel's identity against the indicator of the subcube,
whose Fourier coefficients vanish outside the subsets of `K`. -/
theorem IsCorrelationImmune.card_filter_mul_two_pow {k : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsCorrelationImmune k f) {K : Finset ι} (hK : #K ≤ k) (b : ι → Bool) :
    #{x | (∀ i ∈ K, x i = b i) ∧ f x = true} * 2 ^ #K = #{x | f x = true} := by
  have hcov : 𝔼 x, bitVal ℝ (f x) * (if ∀ i ∈ K, x i = b i then 1 else 0) =
      (𝔼 x, bitVal ℝ (f x)) * 2⁻¹ ^ #K := by
    rw [expect_mul_eq_sum_fourierCoeff_mul, sum_eq_single ∅, fourierCoeff_empty,
      fourierCoeff_empty, expect_ite_forall_mem_eq]
    · intro S _ hS
      by_cases hSK : S ⊆ K
      · have hS' := ne_empty_iff_nonempty.1 hS
        rw [fourierCoeff_bitVal_of_nonempty f hS', hf S hS' ((card_le_card hSK).trans hK),
          neg_zero, zero_div, zero_mul]
      · rw [fourierCoeff_ite_forall_mem_eq, ite_eq_right hSK, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  have hprod (x : ι → Bool) : bitVal ℝ (f x) * (if ∀ i ∈ K, x i = b i then 1 else 0) =
      if (∀ i ∈ K, x i = b i) ∧ f x = true then 1 else 0 := by
    cases f x <;> simp
  simp only [hprod] at hcov
  simp only [bitVal, expect_ite_eq_card_div] at hcov
  rw [div_mul_eq_mul_div, div_left_inj₀ (pow_ne_zero _ two_ne_zero), inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero _ two_ne_zero)] at hcov
  exact_mod_cast hcov

/-- **Siegenthaler's Theorem** [O'Donnell, Siegenthaler's Theorem][ODonnell2014], named there
after [Siegenthaler1984]: a `k`th-order correlation immune Boolean function on `n` coordinates has
`𝔽₂`-degree at most `n - k`. The source assumes `k < n`; for `k ≥ n` the bound `0` also holds. -/
theorem IsCorrelationImmune.totalDegree_le_card_sub {R : Type*} [CommRing R] [CharP R 2] {k : ℕ}
    {f : (ι → Bool) → Bool} (hf : IsCorrelationImmune k f) :
    totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι - k := by
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hSc : #Sᶜ < k := by rw [card_compl]; have := card_le_univ S; omega
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
  have hiS : i ∉ Sᶜ := fun h => mem_compl.1 h hi
  have h1 := hf.card_filter_mul_two_pow hSc.le fun _ => false
  have h2 := hf.card_filter_mul_two_pow (K := insert i Sᶜ)
    (by rw [card_insert_of_notMem hiS]; omega) fun _ => false
  rw [card_insert_of_notMem hiS, pow_succ', ← mul_assoc, ← h1] at h2
  rw [subsetMobius_bitVal_eq_zero_iff]
  exact ⟨_, (Nat.eq_of_mul_eq_mul_right (pow_pos two_pos _) h2).symm.trans (mul_two _)⟩

/-- **Resilient functions have lower `𝔽₂`-degree** [O'Donnell, Proposition 6.24][ODonnell2014]:
a `k`-resilient Boolean function, `k`th-order correlation immune and unbiased, on `n > k + 1`
coordinates has `𝔽₂`-degree at most `n - k - 1`. -/
theorem IsCorrelationImmune.totalDegree_le_card_sub_sub_one {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} {f : (ι → Bool) → Bool} (hf : IsCorrelationImmune k f)
    (hbal : 𝔼 x, signVal (f x) = 0) (hk : k + 1 < Fintype.card ι) :
    totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι - k - 1 := by
  have hw : #{x | f x = true} * 2 = 2 ^ Fintype.card ι := by
    have hs : ∑ x, signVal (f x) = 0 := by
      rw [expect_eq_sum_div_card, div_eq_zero_iff, card_univ] at hbal
      exact hbal.resolve_right (by exact_mod_cast Fintype.card_ne_zero)
    simpa [weight, Fintype.card_fun, Nat.mul_comm] using
      isBalanced_iff.mp (sum_signVal_eq_zero_iff.mp hs)
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hSc : #Sᶜ + 2 ≤ Fintype.card ι ∧ #Sᶜ ≤ k := by
    rw [card_compl]; have := card_le_univ S; omega
  have h1 := hf.card_filter_mul_two_pow hSc.2 fun _ => false
  rw [subsetMobius_bitVal_eq_zero_iff]
  refine ⟨2 ^ (Fintype.card ι - #Sᶜ - 2),
    Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (#Sᶜ + 1)) ?_⟩
  calc _ = #{x | f x = true} * 2 := by rw [pow_succ, ← mul_assoc, h1]
    _ = 2 ^ Fintype.card ι := hw
    _ = _ := by
      rw [← two_mul, ← pow_succ', ← pow_add]
      congr 1
      omega

omit [Fintype ι] in
/-- The sizes of `S`, `T`, and `T ∆ S` sum to `2 * #(S ∪ T)`. -/
private theorem card_add_card_add_card_symmDiff (S T : Finset ι) :
    #S + #T + #(T ∆ S) = 2 * #(S ∪ T) := by
  have hsd : #(T ∆ S) = #(T \ S) + #(S \ T) := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hST : #(S \ T) + #(S ∩ T) = #S := card_sdiff_add_card_inter S T
  have hTS : #(T \ S) + #(T ∩ S) = #T := card_sdiff_add_card_inter T S
  have hu : #(S ∪ T) + #(S ∩ T) = #S + #T := card_union_add_card_inter S T
  rw [inter_comm] at hTS
  omega

/-- **Multilinear squaring lemma** [O'Donnell, Exercise 6.14(a)][ODonnell2014]: if every nonzero
Fourier coefficient of `p` on a nonempty set has cardinality strictly above `(2 / 3) * n`, then
for any `S` with `#S > (2 / 3) * n` the Fourier coefficient of `p ^ 2` at `S` equals
`2 * p^(∅) * p^(S)` (no cross-terms can pair up to produce `S`). -/
theorem fourierCoeff_sq_of_forall_card_gt_two_thirds {p : (ι → Bool) → ℝ}
    (hp : ∀ T : Finset ι, T.Nonempty → fourierCoeff p T ≠ 0 → 2 * Fintype.card ι < 3 * #T)
    {S : Finset ι} (hScard : 2 * Fintype.card ι < 3 * #S) :
    fourierCoeff (fun x => p x ^ 2) S = 2 * fourierCoeff p ∅ * fourierCoeff p S := by
  have hS : S.Nonempty := card_pos.1 (by omega)
  have hsq : (fun x => p x ^ 2) = fun x => p x * p x := funext fun x => sq (p x)
  rw [hsq, fourierCoeff_mul]
  have hvanish : ∀ T ∈ (univ : Finset (Finset ι)), T ∉ ({∅, S} : Finset (Finset ι)) →
      fourierCoeff p T * fourierCoeff p (T ∆ S) = 0 := by
    intro T _ hT
    simp only [mem_insert, mem_singleton, not_or] at hT
    by_contra hne
    have hTne : T.Nonempty := ne_empty_iff_nonempty.1 hT.left
    have hTSne : (T ∆ S).Nonempty := ne_empty_iff_nonempty.1 fun h =>
      hT.right (symmDiff_eq_bot.1 h)
    have h1 := hp T hTne (left_ne_zero_of_mul hne)
    have h2 := hp (T ∆ S) hTSne (right_ne_zero_of_mul hne)
    have hsum := card_add_card_add_card_symmDiff S T
    have hle : #(S ∪ T) ≤ Fintype.card ι := card_le_univ _
    omega
  rw [← sum_subset (subset_univ ({∅, S} : Finset (Finset ι))) hvanish,
    sum_pair hS.ne_empty.symm, bot_eq_empty.symm, bot_symmDiff, symmDiff_self, bot_eq_empty]
  ring

/-- **Correlation-immunity bound for biased functions** (Fon-Der-Flaass, 2007;
[O'Donnell, Theorem 6.25 and Exercise 6.14(b)][ODonnell2014]): if `f` is a nonconstant, biased
(`𝔼 x, signVal (f x) ≠ 0`), `k`th-order correlation immune Boolean function on `n` coordinates,
then `3 * (k + 1) ≤ 2 * n` (i.e., `k + 1 ≤ (2 / 3) * n`). The printed statements of Theorem 6.25
and Exercise 6.14(b) omit the nonconstancy hypothesis, which is needed because constant functions
are `k`th-order correlation immune and biased for every `k`. -/
theorem IsCorrelationImmune.three_mul_succ_le_two_mul_card {k : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsCorrelationImmune k f) (hbias : 𝔼 x, signVal (f x) ≠ 0)
    (hnc : ∃ x y, f x ≠ f y) :
    3 * (k + 1) ≤ 2 * Fintype.card ι := by
  by_contra! hlt
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hex : ∃ S : Finset ι, S.Nonempty ∧ fourierCoeff F S ≠ 0 := by
    by_contra! hall
    obtain ⟨x, y, hxy⟩ := hnc
    have hconst (z : ι → Bool) : F z = fourierCoeff F ∅ := by
      rw [← sum_fourierCoeff_mul_chi F z, sum_eq_single ∅]
      · simp
      · intro S _ hS; rw [hall S (ne_empty_iff_nonempty.1 hS), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have heq : signVal (f x) = signVal (f y) := (hconst x).trans (hconst y).symm
    cases hx : f x <;> cases hy : f y <;> simp [hx, hy] at heq hxy <;> norm_num at heq
  obtain ⟨S, hSne, hScoeff⟩ := hex
  have hbig : ∀ T : Finset ι, T.Nonempty → fourierCoeff F T ≠ 0 →
      2 * Fintype.card ι < 3 * #T := by
    intro T hTne hTcoeff
    have hTk : k < #T := by
      by_contra! hle
      exact hTcoeff (hf T hTne hle)
    omega
  have hsq := fourierCoeff_sq_of_forall_card_gt_two_thirds hbig (hbig S hSne hScoeff)
  have hone : (fun x => F x ^ 2) = fun _ => (1 : ℝ) :=
    funext fun x => by simp [F, sq, signVal_mul_self]
  rw [hone, fourierCoeff_const, ite_eq_right hSne.ne_empty, fourierCoeff_empty] at hsq
  have hprod_ne : 2 * (𝔼 x, F x) * fourierCoeff F S ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hbias) hScoeff
  exact hprod_ne hsq.symm

/-! ### Sharpness constructions (Exercise 6.15) -/

/-- Two `Fin n` intervals `[a, b)` and `[c, d)` with `b ≤ c` are disjoint. -/
private theorem disjoint_filter_fin_Ico {n a b c d : ℕ} (hbc : b ≤ c) :
    Disjoint (univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b)
      (univ.filter fun i : Fin n => c ≤ i.val ∧ i.val < d) :=
  disjoint_left.2 fun _ h1 h2 => by
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- If every coordinate in `A` is `false`, then `parityOn A x = false`. -/
private theorem parityOn_eq_false_of_forall_false {A : Finset ι} {x : ι → Bool}
    (hx : ∀ i ∈ A, x i = false) : parityOn A x = false := by
  rw [parityOn_eq_sum]
  exact sum_eq_zero fun i hi => hx i hi

omit [Fintype ι] in
/-- Evaluating `parityOn T` on the single-coordinate indicator `fun i => decide (i = b0)` returns
`decide (b0 ∈ T)`. -/
private theorem parityOn_indicator_eq_decide (T : Finset ι) (b0 : ι) :
    parityOn T (fun i => decide (i = b0)) = decide (b0 ∈ T) := by
  rw [parityOn_eq_sum]
  by_cases hb : b0 ∈ T
  · rw [sum_eq_single b0]
    · simp [hb]
    · intro i _ hi; simp [hi, Bool.zero_eq_false]
    · intro h; exact absurd hb h
  · rw [sum_eq_zero fun i hi => by simp [show i ≠ b0 from fun h => hb (h ▸ hi), Bool.zero_eq_false]]
    simp [hb, Bool.zero_eq_false]

/-- If negating coordinate `j ∉ S` flips `f`, then the Fourier coefficient `f̂(S)` vanishes. -/
private theorem fourierCoeff_eq_zero_of_update_not {f : (ι → Bool) → Bool} {S : Finset ι} {j : ι}
    (hjS : j ∉ S) (hflip : ∀ x, f (Function.update x j (!x j)) = !f x) :
    fourierCoeff (fun x => signVal (f x)) S = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    Equiv.ofBijective (fun x => Function.update x j (!x j))
      (Function.Involutive.bijective fun x => by
        funext i; by_cases hi : i = j <;> simp [hi])
  have hsum_neg : ∑ x, signVal (f x) * chi ℝ S x = -(∑ x, signVal (f x) * chi ℝ S x) := by
    rw [← sum_neg_distrib, ← Fintype.sum_equiv flip _ _ fun x => ?_]
    change _ = signVal (f (Function.update x j (!x j))) * chi ℝ S (Function.update x j (!x j))
    rw [chi_update_of_notMem hjS x (!x j), hflip x, signVal_not, neg_mul]
  rw [fourierCoeff, expect_eq_sum_div_card, show ∑ x, signVal (f x) * chi ℝ S x = 0 by linarith,
    zero_div]

/-- A subset with an odd count of true points forces the `𝔽₂`-degree to be at least its size. -/
private theorem card_le_totalDegree_of_odd_subcube {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} {S : Finset ι}
    (hodd : Odd #{x | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true}) :
    #S ≤ totalDegree (fun x => bitVal R (f x)) := by
  by_contra! hlt
  have hzero := mem_lowDegree_iff_subsetMobius_eq_zero.1
    (mem_lowDegree_totalDegree (fun x => bitVal R (f x))) S hlt
  rw [subsetMobius_bitVal_eq_zero_iff] at hzero
  exact Nat.not_even_iff_odd.2 hodd hzero

/-- **Sharpness of Proposition 6.24** [O'Donnell, Exercise 6.15(a)][ODonnell2014]: for every
`k + 1 < n`, there exists a `k`-resilient Boolean function on `Fin n` of `𝔽₂`-degree `n - k - 1`,
namely `(⨁_{i ≤ k} x_i) ⊕ (⋀_{i > k} x_i)`. -/
theorem exists_isCorrelationImmune_unbiased_totalDegree_eq {R : Type*} [CommRing R] [CharP R 2]
    {n k : ℕ} (hk : k + 1 < n) :
    ∃ f : (Fin n → Bool) → Bool,
      IsCorrelationImmune k f ∧ 𝔼 x, signVal (f x) = 0 ∧
        totalDegree (fun x => bitVal R (f x)) = n - k - 1 := by
  let A : Finset (Fin n) := univ.filter fun i => 0 ≤ i.val ∧ i.val < k + 1
  let B : Finset (Fin n) := Aᶜ
  have hAcard : #A = k + 1 :=
    (Fin.card_filter_val_Ico (n := n) (a := 0) (b := k + 1) (by omega)).trans (Nat.sub_zero _)
  have hBcard : #B = n - k - 1 := by rw [card_compl, Fintype.card_fin, hAcard]; omega
  let f : (Fin n → Bool) → Bool := fun x => parityOn A x ^^ decide (∀ i ∈ B, x i = true)
  have hcoeff_zero : ∀ S : Finset (Fin n), #S ≤ k →
      fourierCoeff (fun x => signVal (f x)) S = 0 := by
    intro S hSk
    have hdiff : (A \ S).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter A S
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := S))
      omega
    obtain ⟨j, hj⟩ := hdiff
    have hjA : j ∈ A := (mem_sdiff.1 hj).left
    have hjS : j ∉ S := (mem_sdiff.1 hj).right
    have hjB : j ∉ B := fun h => (mem_compl.1 h) hjA
    refine fourierCoeff_eq_zero_of_update_not hjS fun x => ?_
    have hB_eq : (∀ i ∈ B, Function.update x j (!x j) i = true) ↔ (∀ i ∈ B, x i = true) :=
      forall₂_congr fun i hi => by
        have hij : i ≠ j := fun h => hjB (h ▸ hi)
        simp [hij]
    simp only [f, parityOn_update_not hjA x, hB_eq]
    cases parityOn A x <;> cases decide (∀ i ∈ B, x i = true) <;> rfl
  have hci : IsCorrelationImmune k f := fun S _ hSk => hcoeff_zero S hSk
  have hbal : 𝔼 x, signVal (f x) = 0 := by
    simpa [fourierCoeff_empty] using hcoeff_zero ∅ (Nat.zero_le k)
  refine ⟨f, hci, hbal, le_antisymm ?_ ?_⟩
  · simpa [Fintype.card_fin] using hci.totalDegree_le_card_sub_sub_one (R := R) hbal (by simpa)
  · rw [← hBcard]
    refine card_le_totalDegree_of_odd_subcube (R := R) ?_
    have hcard : #{x : Fin n → Bool | (∀ i ∈ Bᶜ, x i = false) ∧ f x = true} = 1 := by
      rw [← card_singleton (fun i => decide (i ∈ B))]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, compl_compl, B]
      constructor
      · rintro ⟨hA0, hfx⟩
        simp only [f, parityOn_eq_false_of_forall_false hA0, Bool.false_xor,
          decide_eq_true_eq] at hfx
        funext i
        by_cases hi : i ∈ A
        · simp [hA0 i hi, hi]
        · have hiB : i ∈ Aᶜ := mem_compl.2 hi
          simp [hfx i hiB, hiB]
      · rintro rfl
        have hA0 : ∀ i ∈ A, decide (i ∈ Aᶜ) = false := fun i hi => by simp [hi]
        refine ⟨hA0, ?_⟩
        dsimp only [f]
        rw [parityOn_eq_false_of_forall_false hA0]
        simp [B]
    convert odd_one using 1
    convert hcard

/-- **Sharpness of Siegenthaler's Theorem at `k = 1`** [O'Donnell, Exercise 6.15(b)][ODonnell2014]:
for every `n ≥ 2` (in particular `n ≥ 3`), the indicator of `{0ⁿ, 1ⁿ}` on `Fin n` is a nonconstant
`1`st-order correlation immune Boolean function of `𝔽₂`-degree `n - 1`. -/
theorem exists_isCorrelationImmune_one_totalDegree_eq {R : Type*} [CommRing R] [CharP R 2]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      IsCorrelationImmune 1 f ∧ totalDegree (fun x => bitVal R (f x)) = n - 1 ∧
        ∃ x y, f x ≠ f y := by
  let z0 : Fin n → Bool := fun _ => false
  let z1 : Fin n → Bool := fun _ => true
  have hz01 : z0 ≠ z1 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [z0, z1] at this
  let f : (Fin n → Bool) → Bool := fun x => decide (x = z0) || decide (x = z1)
  have hci : IsCorrelationImmune 1 f := by
    intro S hSne hS1
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hS1 (card_pos.2 hSne))
    have hbit : fourierCoeff (fun x => bitVal ℝ (f x)) {i} = 0 := by
      rw [fourierCoeff, expect_eq_sum_div_card]
      have hsum : ∑ x : Fin n → Bool, bitVal ℝ (f x) * chi ℝ {i} x = 0 := by
        rw [← sum_subset (subset_univ ({z0, z1} : Finset (Fin n → Bool)))]
        · rw [sum_pair hz01]
          simp [f, z0, z1, chi]
        · intro x _ hx
          simp only [mem_insert, mem_singleton, not_or] at hx
          simp [f, hx.left, hx.right]
      rw [hsum, zero_div]
    rw [fourierCoeff_bitVal_of_nonempty f (singleton_nonempty i)] at hbit
    linarith
  have hnc : ∃ x y, f x ≠ f y := by
    let w : Fin n → Bool := fun i => decide (i.val = 0)
    have hw0 : w ≠ z0 := fun h => by simpa [w, z0] using congrFun h ⟨0, by omega⟩
    have hw1 : w ≠ z1 := fun h => by simpa [w, z1] using congrFun h ⟨1, by omega⟩
    exact ⟨z0, w, by simp [f, hw0, hw1]⟩
  refine ⟨f, hci, le_antisymm ?_ ?_, hnc⟩
  · simpa [Fintype.card_fin] using hci.totalDegree_le_card_sub (R := R)
  · let i0 : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := univ.erase i0
    have hScard : #S = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← hScard]
    refine card_le_totalDegree_of_odd_subcube (R := R) ?_
    have hcard : #{x : Fin n → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} = 1 := by
      rw [← card_singleton z0]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hx0, hfx⟩
        have hxi0 : x i0 = false := hx0 i0 (by simp [S])
        simp only [f, Bool.or_eq_true, decide_eq_true_eq] at hfx
        rcases hfx with rfl | rfl
        · rfl
        · exact absurd hxi0 (by simp [z1])
      · rintro rfl
        exact ⟨fun _ _ => rfl, by simp [f]⟩
    convert odd_one using 1
    convert hcard

/-- **Sharpness of Theorem 6.25** [O'Donnell, Exercise 6.15(c)][ODonnell2014]: for every positive
`n` divisible by `3`, there exists a nonconstant biased `(2 * n / 3 - 1)`th-order correlation
immune Boolean function on `Fin n`, built from three equal blocks of size `n / 3`. -/
theorem exists_isCorrelationImmune_biased_two_thirds {n : ℕ} (hn0 : 0 < n) (h3 : 3 ∣ n) :
    ∃ f : (Fin n → Bool) → Bool,
      IsCorrelationImmune (2 * n / 3 - 1) f ∧ 𝔼 x, signVal (f x) ≠ 0 ∧ ∃ x y, f x ≠ f y := by
  obtain ⟨m, rfl⟩ := h3
  have hm : 0 < m := by omega
  let A : Finset (Fin (3 * m)) := univ.filter fun i => 0 ≤ i.val ∧ i.val < m
  let B : Finset (Fin (3 * m)) := univ.filter fun i => m ≤ i.val ∧ i.val < 2 * m
  let C : Finset (Fin (3 * m)) := univ.filter fun i => 2 * m ≤ i.val ∧ i.val < 3 * m
  have hAB : Disjoint A B := disjoint_filter_fin_Ico le_rfl
  have hBC : Disjoint B C := disjoint_filter_fin_Ico le_rfl
  have hAC : Disjoint A C := disjoint_filter_fin_Ico (by omega)
  have hAcard : #A = m :=
    (Fin.card_filter_val_Ico (n := 3 * m) (a := 0) (b := m) (by omega)).trans (Nat.sub_zero _)
  have hBcard : #B = m :=
    (Fin.card_filter_val_Ico (n := 3 * m) (a := m) (b := 2 * m) (by omega)).trans (by omega)
  have hCcard : #C = m :=
    (Fin.card_filter_val_Ico (n := 3 * m) (a := 2 * m) (b := 3 * m) le_rfl).trans (by omega)
  let f : (Fin (3 * m) → Bool) → Bool := fun x =>
    (parityOn A x ^^ parityOn B x) && (parityOn B x ^^ parityOn C x)
  have hsign : ∀ x, signVal (f x) =
      (1 + chi ℝ (A ∪ B) x + chi ℝ (B ∪ C) x - chi ℝ (A ∪ C) x) / 2 := fun x => by
    have hpair : ∀ {U V : Finset (Fin (3 * m))}, Disjoint U V →
        chi ℝ (U ∪ V) x = signVal (parityOn U x ^^ parityOn V x) := fun hUV => by
      rw [chi_eq_signVal_parityOn, parityOn_union hUV]
    rw [hpair hAB, hpair hBC, hpair hAC]
    simp only [f]
    cases parityOn A x <;> cases parityOn B x <;> cases parityOn C x <;> norm_num
  have hfc : ∀ S : Finset (Fin (3 * m)),
      fourierCoeff (fun x => signVal (f x)) S =
        ((if S = ∅ then (1 : ℝ) else 0) + (if A ∪ B = S then 1 else 0) +
          (if B ∪ C = S then 1 else 0) - (if A ∪ C = S then 1 else 0)) / 2 := fun S => by
    simp_rw [hsign]
    rw [fourierCoeff]
    simp only [div_mul_eq_mul_div, add_mul, sub_mul, one_mul]
    rw [← expect_div, expect_sub_distrib, expect_add_distrib, expect_add_distrib, expect_chi,
      expect_chi_mul_chi, expect_chi_mul_chi, expect_chi_mul_chi]
  have hABc : #(A ∪ B) = 2 * m := (card_union_of_disjoint hAB).trans (by omega)
  have hBCc : #(B ∪ C) = 2 * m := (card_union_of_disjoint hBC).trans (by omega)
  have hACc : #(A ∪ C) = 2 * m := (card_union_of_disjoint hAC).trans (by omega)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro S hSne hSk
    have hne : ∀ {U : Finset (Fin (3 * m))}, #U = 2 * m → U ≠ S := fun hU h => by
      subst h
      omega
    rw [hfc S, ite_eq_right hSne.ne_empty, ite_eq_right (hne hABc), ite_eq_right (hne hBCc),
      ite_eq_right (hne hACc)]
    norm_num
  · rw [← fourierCoeff_empty, hfc ∅]
    have hne : ∀ {U : Finset (Fin (3 * m))}, #U = 2 * m → U ≠ ∅ := fun hU h => by
      subst h
      simp at hU
      omega
    rw [ite_eq_left rfl, ite_eq_right (hne hABc), ite_eq_right (hne hBCc), ite_eq_right (hne hACc)]
    norm_num
  · let b0 : Fin (3 * m) := ⟨m, by omega⟩
    refine ⟨fun _ => false, fun i => decide (i = b0), ?_⟩
    have hbA : b0 ∉ A := by simp [A, b0]
    have hbB : b0 ∈ B := by simp [B, b0, hm]
    have hbC : b0 ∉ C := by simp [C, b0, show ¬2 * m ≤ m by omega]
    simp [f, parityOn_eq_false_of_forall_false, parityOn_indicator_eq_decide, hbA, hbB, hbC]

/-! ### Boundary witness -/

/-- The nonconstancy hypothesis in `IsCorrelationImmune.three_mul_succ_le_two_mul_card`
(O'Donnell, Theorem 6.25) is necessary: the constant `false` on `Fin 1` is `0`th-order correlation
immune and biased (`𝔼 x, signVal false = 1 ≠ 0`), yet `3 * (0 + 1) = 3 > 2 = 2 * 1`. -/
private example :
    IsCorrelationImmune 0 (fun _ : Fin 1 → Bool => false) ∧
      (𝔼 _x : Fin 1 → Bool, signVal false) ≠ 0 ∧
      ¬ (3 * (0 + 1) ≤ 2 * Fintype.card (Fin 1)) := by
  refine ⟨fun S hS hk => absurd (Nat.le_zero.1 hk) (card_pos.2 hS).ne', ?_, by simp⟩
  norm_num [expect_const univ_nonempty]

end Cslib.BitString
