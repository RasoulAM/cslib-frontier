/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming balls, the Hamming bound and the Gilbert–Varshamov bound

The words `∀ i, β i` at Hamming distance exactly `r` from a word `x` are obtained by choosing the
`r` positions where they differ and a different letter at each, so there are
`∑_{|S| = r} ∏_{i ∈ S} (|β i| - 1)` of them, whatever `x` is
(`Cslib.Code.card_filter_hammingDist_eq`); over an alphabet of `q` letters at each of `n` positions
this is `C(n, r) (q - 1) ^ r` (`Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow`). Balls of
radius `r` around the words of a code of minimum distance `Cslib.Code.minDist` more than `2 r` are
disjoint, so the code has at most `q ^ n / V` words, where `V` is the size of a ball: the
**Hamming bound** (`Cslib.Code.card_mul_card_filter_hammingDist_le_le_prod`,
`Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist`) [Hamming1950],
[MacWilliams and Sloane, Chapter 1, Theorem 6][MacWilliamsSloane1977]. Equality holds exactly
when every word is within distance `r` of a codeword, that is, when the code is perfect
(`Cslib.Code.card_mul_card_filter_hammingDist_le_eq_prod_iff`). Conversely, the balls of
radius `d - 1` around a largest code of minimum distance at least `d` cover every word, so some
code of minimum distance at least `d` has at least `q ^ n / V` words, where `V` is the size of a
ball of radius `d - 1`: the **Gilbert–Varshamov bound**
(`Cslib.Code.exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt`,
`Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose`) [Gilbert1952], by Gilbert's greedy
argument; Varshamov proved the same bound for linear codes [Varshamov1957]. The same greedy argument
covers any finite set of words by the balls of radius `r` around a subset whose words are pairwise
more than `r` apart (`Cslib.Code.exists_subset_pairwise_lt_hammingDist_forall_exists_le`). Over
`16` letters the
balls of radius less than `⌈L / 2⌉` have at most `8 ^ L` words, so some code of length `L` has
`2 ^ L` words any two of which differ in at least half of the positions
(`Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist`).

## Main results

* `Cslib.Code.card_filter_hammingDist_eq`: the size of a Hamming sphere.
* `Cslib.Code.card_filter_hammingDist_le_eq_sum`: the size of a Hamming ball, as a sum of sphere
  sizes.
* `Cslib.Code.card_filter_hammingDist_le_le_pow`: a Hamming ball of radius `r` over `q` letters at
  `n` positions has at most `(n (q - 1) + 1) ^ r` words.
* `Cslib.Code.card_mul_card_filter_hammingDist_le_le_prod`: the Hamming bound.
* `Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist`: the Hamming bound over a `q`-letter
  alphabet.
* `Cslib.Code.card_mul_card_filter_hammingDist_le_eq_prod_iff`: equality in the Hamming bound holds
  exactly when the balls of radius `r` around the codewords cover every word.
* `Cslib.Code.exists_subset_pairwise_lt_hammingDist_forall_exists_le`: a finite set of words is
  covered by the balls of radius `r` around a subset of words pairwise more than `r` apart.
* `Cslib.Code.exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt`: the
  Gilbert–Varshamov bound.
* `Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose`: the Gilbert–Varshamov bound over a
  `q`-letter alphabet.
* `Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist`: `2 ^ L` words of length `L` over
  `16` letters, any two differing in at least half of the positions.
* `Cslib.Code.c_mul_sum_choose_mul_le`: binary Hamming-ball volume bound
  `c * ((∑ i ≤ K / 16, C(K, i)) * N) ≤ 2 ^ K` when `c ^ 4 ≤ 2 ^ K` and `N ^ 4 ≤ 2 ^ K`.

## References

* [R. W. Hamming, *Error detecting and error correcting codes*][Hamming1950]
* [E. N. Gilbert, *A comparison of signalling alphabets*][Gilbert1952]
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Finset

section

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- Gilbert's greedy code [GuruswamiRudraSudan2025, Algorithm 4.2.1]. Scan the
candidate list from right to left, keeping a word exactly when every word kept
so far is farther than `r` away. The target minimum distance is `r + 1`. -/
@[expose] def gilbertGreedy (r : ℕ) : List (∀ i, β i) → Finset (∀ i, β i)
  | [] => ∅
  | x :: xs =>
    let C := gilbertGreedy r xs
    if ∀ y ∈ C, r < hammingDist y x then insert x C else C

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

/-- The words differing from `x` exactly at the positions `S`: a different letter at each position
of `S`. -/
theorem card_filter_filter_ne_eq (x : ∀ i, β i) (S : Finset ι) :
    #{y : ∀ i, β i | ({i | x i ≠ y i} : Finset ι) = S} = ∏ i ∈ S, (Fintype.card (β i) - 1) := by
  have h : #{y : ∀ i, β i | ({i | x i ≠ y i} : Finset ι) = S} =
      Fintype.card (∀ i, {b : β i // (i ∈ S ↔ x i ≠ b)}) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight fun y => by
      simp [Finset.ext_iff, iff_comm]).trans Equiv.subtypePiEquivPi)
  have hi (i : ι) : Fintype.card {b : β i // (i ∈ S ↔ x i ≠ b)} =
      if i ∈ S then Fintype.card (β i) - 1 else 1 := by
    by_cases hiS : i ∈ S <;> simp [hiS, Fintype.card_subtype_compl]
  simp [h, Fintype.card_pi, hi]

/-- **The size of a Hamming sphere**: the words at distance `r` from `x`. It does not depend on
`x`. -/
theorem card_filter_hammingDist_eq (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y = r} =
      ∑ S ∈ powersetCard r (univ : Finset ι), ∏ i ∈ S, (Fintype.card (β i) - 1) := by
  rw [← sum_congr rfl fun S _ => card_filter_filter_ne_eq x S, ← card_biUnion
    fun S _ T _ hST => disjoint_left.2 fun y hS hT =>
      hST ((mem_filter.1 hS).2.symm.trans (mem_filter.1 hT).2)]
  exact congrArg card (Finset.ext fun y => by simp [hammingDist, mem_powersetCard])

/-- Over an alphabet of `q` letters at each of `n` positions, a Hamming sphere of radius `r` has
`C(n, r) (q - 1) ^ r` words. -/
theorem card_filter_hammingDist_eq_choose_mul_pow {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y = r} = (Fintype.card ι).choose r * (q - 1) ^ r := by
  rw [card_filter_hammingDist_eq, sum_congr rfl fun S hS => by
    rw [prod_congr rfl fun i _ => by rw [hq i], prod_const, (mem_powersetCard.1 hS).2],
    sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- The number of words of weight `r` over a finite alphabet with a zero symbol. -/
theorem card_filter_hammingNorm_eq_choose_mul_pow {α : Type*} [Zero α] [Fintype α]
    [DecidableEq α] (r : ℕ) :
    #{y : ι → α | hammingNorm y = r} =
      (Fintype.card ι).choose r * (Fintype.card α - 1) ^ r := by
  simpa only [hammingDist_zero_left] using
    card_filter_hammingDist_eq_choose_mul_pow (fun _ => rfl) (0 : ι → α) r

/-- **The size of a Hamming ball** is the sum of the sizes of the spheres. -/
theorem card_filter_hammingDist_le_eq_sum (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y ≤ r} =
      ∑ j ∈ range (r + 1), #{y : ∀ i, β i | hammingDist x y = j} := by
  rw [← card_biUnion fun i _ j _ hij => disjoint_left.2 fun y hi hj =>
    hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)]
  exact congrArg card (Finset.ext fun y => by simp)

/-- Over an alphabet of `q` letters at each of `n` positions, a closed Hamming ball of
radius `r` has `∑_{j ≤ r} C(n, j) (q - 1) ^ j` words. -/
theorem card_filter_hammingDist_le_eq_sum_choose_mul_pow {q : ℕ}
    (hq : ∀ i, Fintype.card (β i) = q) (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y ≤ r} =
      ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (q - 1) ^ j := by
  rw [card_filter_hammingDist_le_eq_sum]
  exact sum_congr rfl fun j _ => card_filter_hammingDist_eq_choose_mul_pow hq x j

/-- The words of weight at most `s` on `ι ⊕ κ` that are nonzero on `ι`: the whole Hamming ball
without the ball on `κ`. -/
theorem card_filter_comp_inl_ne_zero_hammingNorm_le {κ α : Type*} [Fintype κ] [DecidableEq κ]
    [Zero α] [Fintype α] [DecidableEq α] (s : ℕ) :
    #{y : ι ⊕ κ → α | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ s} =
      (∑ j ∈ range (s + 1), (Fintype.card ι + Fintype.card κ).choose j *
        (Fintype.card α - 1) ^ j) -
        ∑ j ∈ range (s + 1), (Fintype.card κ).choose j * (Fintype.card α - 1) ^ j := by
  have hU := card_filter_hammingDist_le_eq_sum_choose_mul_pow
    (β := fun _ : ι ⊕ κ => α) (fun _ => rfl) 0 s
  have hV := card_filter_hammingDist_le_eq_sum_choose_mul_pow
    (β := fun _ : κ => α) (fun _ => rfl) 0 s
  simp only [hammingDist_zero_left, Fintype.card_sum] at hU hV
  have hzero : #{y : ι ⊕ κ → α | hammingNorm y ≤ s ∧ y ∘ Sum.inl = 0} =
      #{v : κ → α | hammingNorm v ≤ s} := by
    refine card_nbij' (· ∘ Sum.inr) (Sum.elim 0) ?_ ?_ ?_ fun _ _ => rfl
    · intro y hy
      obtain ⟨h, -⟩ := (mem_filter.mp hy).2
      rw [hammingNorm_sum_type] at h
      exact mem_filter.mpr ⟨mem_univ _, (Nat.le_add_left _ _).trans h⟩
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_, Sum.elim_comp_inl _ _⟩
      rw [hammingNorm_sum_type]
      change hammingNorm (0 : ι → α) + hammingNorm v ≤ s
      rw [hammingNorm_zero, zero_add]
      exact (mem_filter.mp hv).2
    · intro y hy
      rw [← (mem_filter.mp hy).2.2]
      exact Sum.elim_comp_inl_inr y
  have h := card_filter_add_card_filter_not (s := {y : ι ⊕ κ → α | hammingNorm y ≤ s})
    (fun y => y ∘ Sum.inl = 0)
  rw [filter_filter, filter_filter, hzero, hU, hV] at h
  simp only [ne_eq, and_comm (a := ¬ _)]
  omega

/-- A radius-one Hamming ball consists of its center and all single-symbol changes. -/
theorem card_filter_hammingDist_le_one {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) :
    #{y : ∀ i, β i | hammingDist x y ≤ 1} = Fintype.card ι * (q - 1) + 1 := by
  rw [card_filter_hammingDist_le_eq_sum_choose_mul_pow hq, sum_range_succ, sum_range_one]
  simp [add_comm]

/-- Over an alphabet of `q` letters at each of `n` positions, a Hamming ball of radius `r` has at
most `(n (q - 1) + 1) ^ r` words: by the binomial theorem this dominates
`∑_{j ≤ r} C(n, j) (q - 1) ^ j`. -/
theorem card_filter_hammingDist_le_le_pow {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y ≤ r} ≤ (Fintype.card ι * (q - 1) + 1) ^ r := by
  rw [card_filter_hammingDist_le_eq_sum, add_pow]
  refine sum_le_sum fun j hj => ?_
  rw [card_filter_hammingDist_eq_choose_mul_pow hq x j, one_pow, mul_one, mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ j)).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))))

/-- The balls of radius `r` around the words of a code of minimum distance more than `2 r` are
disjoint and have the same size, so together they have `#C` times the size of one ball. -/
private theorem card_mul_card_filter_hammingDist_le_eq_card_biUnion {C : Finset (∀ i, β i)}
    {r : ℕ} (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} =
      #(C.biUnion fun x => {y : ∀ i, β i | hammingDist x y ≤ r}) := by
  rw [card_biUnion (t := fun x => {y : ∀ i, β i | hammingDist x y ≤ r})
      fun _ hx _ hy hxy => disjoint_left.2 fun _ hzx hzy =>
        hxy (eq_of_hammingDist_le_of_two_mul_lt_minDist hC hx hy (mem_filter.1 hzx).2
          (mem_filter.1 hzy).2),
    sum_congr rfl fun x _ => (by
      simp only [card_filter_hammingDist_le_eq_sum, card_filter_hammingDist_eq] :
        #{y | hammingDist x y ≤ r} = #{y | hammingDist x₀ y ≤ r}),
    sum_const, smul_eq_mul]

/-- **The Hamming bound**: a code of minimum distance more than `2 r` has at most `∏ i, |β i|`
words in all of its balls of radius `r` together. -/
theorem card_mul_card_filter_hammingDist_le_le_prod {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} ≤ ∏ i, Fintype.card (β i) := by
  rw [card_mul_card_filter_hammingDist_le_eq_card_biUnion hC x₀, ← Fintype.card_pi]
  exact card_le_univ _

/-- **Equality in the Hamming bound**: a code of minimum distance more than `2 r` attains the
Hamming bound exactly when every word lies within distance `r` of a codeword, that is, when the
balls of radius `r` around the codewords partition the space. Codes with this property are called
*perfect*. -/
theorem card_mul_card_filter_hammingDist_le_eq_prod_iff {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} = ∏ i, Fintype.card (β i) ↔
      ∀ y : ∀ i, β i, ∃ x ∈ C, hammingDist x y ≤ r := by
  rw [card_mul_card_filter_hammingDist_le_eq_card_biUnion hC x₀, ← Fintype.card_pi,
    card_eq_iff_eq_univ, eq_univ_iff_forall]
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]

omit [DecidableEq ι] in
/-- **The Hamming bound** [Hamming1950] over a `q`-letter alphabet at each of `n` positions: a code
of minimum distance more than `2 r` has at most `q ^ n / V` words, where
`V = ∑_{j ≤ r} C(n, j) (q - 1) ^ j` is the size of a ball of radius `r`. -/
theorem card_mul_sum_choose_le_of_two_mul_lt_minDist {q : ℕ}
    (hq : ∀ i, Fintype.card (β i) = q) {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) :
    #C * ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (q - 1) ^ j ≤ q ^ Fintype.card ι := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  have h := card_mul_card_filter_hammingDist_le_le_prod hC x₀
  rwa [card_filter_hammingDist_le_eq_sum, sum_congr rfl fun j _ =>
    card_filter_hammingDist_eq_choose_mul_pow hq x₀ j, prod_congr rfl fun i _ => hq i,
    prod_const, card_univ] at h

/-- The distance-five binary sphere-packing specialization in [Roth2006], Example 4.3.
A length-`2^m-1` code with at least `2^k` words requires `k + 2m ≤ 2^m`. -/
theorem add_two_mul_le_of_binary_distance_five {m k : ℕ}
    {C : Finset (Fin (2 ^ m - 1) → Bool)} (hcard : 2 ^ k ≤ C.card)
    (hd : 5 ≤ minDist (C : Set (Fin (2 ^ m - 1) → Bool))) : k + 2 * m ≤ 2 ^ m := by
  let n := 2 ^ m - 1
  have hpack := card_mul_sum_choose_le_of_two_mul_lt_minDist
    (β := fun _ : Fin n => Bool) (q := 2) (C := C) (r := 2)
    (fun _ => Fintype.card_bool) ((by norm_num : (2 : ℕ∞) * 2 < 5).trans_le hd)
  simp only [Fintype.card_fin, Nat.reduceSub, one_pow, mul_one, Nat.reduceAdd,
    sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right, zero_add] at hpack
  have hpack := (Nat.mul_le_mul_right (1 + n + n.choose 2) hcard).trans hpack
  by_cases hm : m = 0
  · subst m
    have hk : k ≤ 0 := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (by simpa [n] using hpack)
    omega
  let j := 2 ^ (m - 1)
  have hj : 0 < j := by dsimp only [j]; positivity
  have hpow : 2 ^ m = 2 * j := by
    dsimp only [j]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hn : n + 1 = 2 * j := by
    dsimp only [n]
    omega
  have hvol : j * j < 1 + n + n.choose 2 := by
    have hnj : j ≤ n := by omega
    have hdouble : 2 * (j * j) ≤ n * n + n := by
      calc
        _ = (2 * j) * j := by ring
        _ ≤ (2 * j) * n := Nat.mul_le_mul_left _ hnj
        _ = _ := by rw [← hn, Nat.add_mul, one_mul]
    have hchoose : 2 * n.choose 2 + n = n * n := by
      calc
        _ = n * (n - 1) + n * 1 := by rw [Nat.two_mul_choose_two, Nat.mul_one]
        _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have hjexp : j * j = 2 ^ (2 * (m - 1)) := by
    rw [two_mul, pow_add]
  by_contra! hk
  have hle : n ≤ k + 2 * (m - 1) := by omega
  have hlt := mul_lt_mul_of_pos_left hvol (by positivity : 0 < 2 ^ k)
  rw [hjexp, ← pow_add] at hlt
  exact (not_lt_of_ge hpack) ((Nat.pow_le_pow_right (by decide) hle).trans_lt hlt)

/-- The sphere-covering bound: if the balls of radius `r` around the codewords cover
the ambient space, the size of the space is at most the sum of the ball sizes. -/
theorem prod_le_card_mul_card_filter_hammingDist_le_of_cover {C : Finset (∀ i, β i)} {r : ℕ}
    (hcover : ∀ y, ∃ x ∈ C, hammingDist x y ≤ r) (x₀ : ∀ i, β i) :
    ∏ i, Fintype.card (β i) ≤ #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} := by
  classical
  rw [← Fintype.card_pi, ← card_univ]
  refine (card_le_card fun y _ => ?_).trans
    (card_biUnion_le_card_mul C (fun x => {y | hammingDist x y ≤ r}) _ fun _ _ => by
      simp only [card_filter_hammingDist_le_eq_sum, card_filter_hammingDist_eq, le_refl])
  obtain ⟨x, hx, hxy⟩ := hcover y
  exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ y, hxy⟩⟩

omit [DecidableEq ι] in
/-- A code over a `q`-letter alphabet whose radius-`r` balls cover the ambient space
has size at least `q ^ n / V_q(n,r)`. -/
theorem pow_le_card_mul_sum_choose_of_cover {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    {C : Finset (∀ i, β i)} {r : ℕ} (hcover : ∀ y, ∃ x ∈ C, hammingDist x y ≤ r) :
    q ^ Fintype.card ι ≤ #C * ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (q - 1) ^ j := by
  classical
  have hprod : ∏ i, Fintype.card (β i) = q ^ Fintype.card ι := by
    simp only [hq, prod_const, card_univ]
  rcases isEmpty_or_nonempty (∀ i, β i) with hempty | hne
  · simp only [← hprod, ← Fintype.card_pi, Fintype.card_of_isEmpty, Nat.zero_le]
  obtain ⟨x₀⟩ := hne
  have h := prod_le_card_mul_card_filter_hammingDist_le_of_cover hcover x₀
  rwa [card_filter_hammingDist_le_eq_sum, sum_congr rfl fun j _ =>
    card_filter_hammingDist_eq_choose_mul_pow hq x₀ j, hprod] at h

/-- The balls of radius less than `d ≥ 1` all have the size of the ball of radius `d - 1`. -/
private theorem card_filter_hammingDist_lt_eq_sum {d : ℕ} (hd : 0 < d) (x : ∀ i, β i) :
    #{y : ∀ i, β i | hammingDist x y < d} =
      ∑ j ∈ range d, #{y : ∀ i, β i | hammingDist x y = j} := by
  simp only [Nat.lt_iff_le_pred hd, card_filter_hammingDist_le_eq_sum, Nat.sub_add_cancel hd]

omit [DecidableEq ι] [∀ i, Fintype (β i)] in
/-- The greedy code is a separated subset whose radius-`r` balls cover the input.
The enumeration may have duplicates and need not contain every word. -/
theorem gilbertGreedy_spec (r : ℕ) (xs : List (∀ i, β i)) :
    gilbertGreedy r xs ⊆ xs.toFinset ∧
      (gilbertGreedy r xs : Set (∀ i, β i)).Pairwise (fun x y => r < hammingDist x y) ∧
      ∀ y ∈ xs, ∃ x ∈ gilbertGreedy r xs, hammingDist x y ≤ r := by
  induction xs with
  | nil => simp [gilbertGreedy]
  | cons a xs ih =>
    obtain ⟨hs, hp, hc⟩ := ih
    rw [gilbertGreedy, List.toFinset_cons]
    dsimp only
    split_ifs with h
    · refine ⟨insert_subset_insert a hs, ?_, ?_⟩
      · rw [coe_insert]
        exact hp.insert fun x hx _ => ⟨hammingDist_comm x a ▸ h x hx, h x hx⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨y, mem_insert_self _ _, by simp⟩
        obtain ⟨x, hx, hd⟩ := hc y hy
        exact ⟨x, mem_insert_of_mem hx, hd⟩
    · refine ⟨hs.trans (subset_insert _ _), hp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · push Not at h
        exact h
      exact hc y hy

omit [DecidableEq ι] [∀ i, Fintype (β i)] in
/-- Every finite set of words contains a maximal separated subset. -/
theorem exists_subset_pairwise_lt_hammingDist_forall_exists_le (L : Finset (∀ i, β i)) (r : ℕ) :
    ∃ C ⊆ L, (C : Set (∀ i, β i)).Pairwise (fun x y => r < hammingDist x y) ∧
      ∀ y ∈ L, ∃ x ∈ C, hammingDist x y ≤ r := by
  obtain ⟨hs, hp, hc⟩ := gilbertGreedy_spec r L.toList
  exact ⟨_, by simpa using hs, hp, by simpa using hc⟩

/-- **The Gilbert–Varshamov bound** [Gilbert1952]: for `d ≥ 1` there is a code of minimum distance
at least `d` which has at least `∏ i, |β i| / V` words, where `V` is the size of a ball of radius
`d - 1`. A largest such code works: its balls of radius `d - 1` cover every word, since a word at
distance at least `d` from every codeword could be added to it. -/
theorem exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt {d : ℕ} (hd : 0 < d)
    (x₀ : ∀ i, β i) :
    ∃ C : Finset (∀ i, β i), (d : ℕ∞) ≤ minDist (C : Set (∀ i, β i)) ∧
      ∏ i, Fintype.card (β i) ≤ #C * #{y : ∀ i, β i | hammingDist x₀ y < d} := by
  classical
  obtain ⟨C, -, hCd, hcov⟩ := exists_subset_pairwise_lt_hammingDist_forall_exists_le
    (univ : Finset (∀ i, β i)) (d - 1)
  refine ⟨C, le_minDist_iff.2 fun x hx y hy hxy =>
      Nat.cast_le.2 (Nat.sub_add_cancel hd ▸ hCd hx hy hxy), ?_⟩
  simpa only [Nat.lt_iff_le_pred hd] using
    prod_le_card_mul_card_filter_hammingDist_le_of_cover (fun y => hcov y (mem_univ y)) x₀

omit [DecidableEq ι] in
/-- **The Gilbert–Varshamov bound** [Gilbert1952] over a `q`-letter alphabet at each of `n`
positions: for `d ≥ 1` some code of minimum distance at least `d` has at least `q ^ n / V` words,
where `V = ∑_{j < d} C(n, j) (q - 1) ^ j` is the size of a ball of radius `d - 1`. -/
theorem exists_le_minDist_and_pow_le_card_mul_sum_choose {q : ℕ}
    (hq : ∀ i, Fintype.card (β i) = q) {d : ℕ} (hd : 0 < d) :
    ∃ C : Finset (∀ i, β i), (d : ℕ∞) ≤ minDist (C : Set (∀ i, β i)) ∧
      q ^ Fintype.card ι ≤ #C * ∑ j ∈ range d, (Fintype.card ι).choose j * (q - 1) ^ j := by
  classical
  have hprod : ∏ i, Fintype.card (β i) = q ^ Fintype.card ι := by simp [hq]
  rcases isEmpty_or_nonempty (∀ i, β i) with hempty | hne
  · exact ⟨∅, by simp, by simp [← hprod, ← Fintype.card_pi]⟩
  obtain ⟨x₀⟩ := hne
  obtain ⟨C, hCd, hC⟩ := exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt hd x₀
  exact ⟨C, hCd, by rwa [card_filter_hammingDist_lt_eq_sum hd, sum_congr rfl fun j _ =>
    card_filter_hammingDist_eq_choose_mul_pow hq x₀ j, hprod] at hC⟩

/-- Over `16` letters, the balls of radius less than `⌈L / 2⌉` have at most `8 ^ L` words: each
sphere of radius `j < ⌈L / 2⌉` has `C(L, j) 15 ^ j ≤ C(L, j) 4 ^ L` words. -/
private theorem sum_range_choose_mul_fifteen_pow_le (L : ℕ) :
    ∑ j ∈ range ((L + 1) / 2), L.choose j * 15 ^ j ≤ 8 ^ L := by
  calc ∑ j ∈ range ((L + 1) / 2), L.choose j * 15 ^ j
      ≤ ∑ j ∈ range ((L + 1) / 2), L.choose j * 4 ^ L :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left (by decide : 15 ≤ 4 ^ 2) j).trans <|
            (pow_mul 4 2 j).symm.trans_le <| Nat.pow_le_pow_right (by decide) <| by
              have := mem_range.1 hj
              omega
    _ = (∑ j ∈ range ((L + 1) / 2), L.choose j) * 4 ^ L := (sum_mul ..).symm
    _ ≤ (∑ j ∈ range (L + 1), L.choose j) * 4 ^ L :=
        Nat.mul_le_mul_right _ (sum_le_sum_of_subset (range_mono (by omega)))
    _ = 8 ^ L := (congrArg (· * 4 ^ L) (Nat.sum_range_choose L)).trans (mul_pow 2 4 L).symm

/-- **A code of rate `1 / 4` and relative distance `1 / 2`**: some code of length `L` over `16`
letters has at least `2 ^ L` words, any two of which differ in at least half of the positions. By
the Gilbert–Varshamov bound, since the balls of radius less than `⌈L / 2⌉` have at most `8 ^ L`
words. -/
theorem exists_two_pow_le_card_and_le_two_mul_hammingDist (L : ℕ) :
    ∃ C : Finset (Fin L → Fin 16), 2 ^ L ≤ #C ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → L ≤ 2 * hammingDist x y := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨{fun i => i.elim0}, by simp, by simp⟩
  obtain ⟨C, hCd, hC⟩ := exists_le_minDist_and_pow_le_card_mul_sum_choose
    (ι := Fin L) (β := fun _ => Fin 16) (q := 16) (fun _ => Fintype.card_fin 16)
    (d := (L + 1) / 2) (by omega)
  rw [Fintype.card_fin, show (16 : ℕ) ^ L = 2 ^ L * 8 ^ L from mul_pow 2 8 L] at hC
  refine ⟨C, Nat.le_of_mul_le_mul_right
    (hC.trans (Nat.mul_le_mul_left #C (sum_range_choose_mul_fifteen_pow_le L))) (by positivity),
    fun x hx y hy hxy => ?_⟩
  have h' : (L + 1) / 2 ≤ hammingDist x y := by exact_mod_cast le_minDist_iff.1 hCd x hx y hy hxy
  omega

/-- Binary Hamming-ball volume bound:
`c * ((∑_{i ≤ K / 16} C(K, i)) * N) ≤ 2 ^ K` whenever `c ^ 4 ≤ 2 ^ K` and `N ^ 4 ≤ 2 ^ K`. -/
theorem c_mul_sum_choose_mul_le {c K N : ℕ}
    (hc : c ^ 4 ≤ 2 ^ K) (hN : N ^ 4 ≤ 2 ^ K) :
    c * ((∑ i ∈ range (K / 16 + 1), K.choose i) * N) ≤ 2 ^ K := by
  set e := K / 16
  set V := ∑ i ∈ range (e + 1), K.choose i
  have hV : V * (2 ^ K) ^ 4 ≤ 17 ^ K * 16 ^ e := by
    simpa only [mul_comm, show (16 : ℕ) ^ K = (2 ^ K) ^ 4 from pow_right_comm 2 4 K] using
      sum_range_choose_mul_pow_le 16 K e
  have he4 : (16 ^ e) ^ 4 ≤ 2 ^ K := by
    simpa only [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul] using
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 * e * 4 ≤ K)
  have h17 : (17 ^ K) ^ 4 ≤ (2 ^ K) ^ 17 := by
    simpa only [← pow_mul, mul_comm K] using Nat.pow_le_pow_left (by decide : 17 ^ 4 ≤ 2 ^ 17) K
  have h4 : (c * (V * N)) ^ 4 * (2 ^ K) ^ 16 ≤ (2 ^ K) ^ 4 * (2 ^ K) ^ 16 := calc
    (c * (V * N)) ^ 4 * (2 ^ K) ^ 16 = c ^ 4 * (V * (2 ^ K) ^ 4) ^ 4 * N ^ 4 := by ring
      _ ≤ 2 ^ K * (17 ^ K * 16 ^ e) ^ 4 * 2 ^ K := by gcongr
      _ = (17 ^ K) ^ 4 * (16 ^ e) ^ 4 * (2 ^ K) ^ 2 := by ring
      _ ≤ (2 ^ K) ^ 17 * 2 ^ K * (2 ^ K) ^ 2 := by gcongr
      _ = (2 ^ K) ^ 4 * (2 ^ K) ^ 16 := by ring
  exact (Nat.pow_le_pow_iff_left (by decide)).mp
    (Nat.le_of_mul_le_mul_right h4 (by positivity))

end Cslib.Code
