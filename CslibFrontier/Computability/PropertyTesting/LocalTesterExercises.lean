/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Property
public import CslibFrontier.Foundations.BooleanAnalysis.HastadTest
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local-testing exercises: matching halves, query lower bounds, and AND-homomorphism

Formalizes four property-testing exercises from Chapter 7 of
[O'Donnell, *Analysis of Boolean Functions*, §7.5, pp. 195–196][ODonnell2014] in the
`Cslib.PCP.LocalTest` model:

* **Exercise 7.2** (`Cslib.BitString.matchingHalvesTest`,
  `Cslib.BitString.isLocalTester_matchingHalvesTest`): testing whether a `2n`-bit string's first
  half matches its second half (`Cslib.BitString.matchingHalves`) has a 2-query local tester with
  rejection rate `2` (and hence `1`).
* **Exercise 7.5** (`Cslib.BitString.acceptProb_eq_one_of_card_lt_oddWeightStrings`,
  `Cslib.BitString.not_isLocalTester_oddWeightStrings_of_card_lt`): any `(n - 1)`-query test that
  accepts every odd-weight string (`Cslib.BitString.oddWeightStrings`) with probability `1` accepts
  every string with probability `1` (even though every even-weight string is at distance `1 / n`
  from `oddWeightStrings`), so locally testing odd Hamming weight requires `n` queries.
* **Exercise 7.6** (`Cslib.BitString.acceptProb_strictMajorityOn_eq_one_of_card_le_two`,
  `Cslib.BitString.not_isLocalTester_dictators_of_card_le_two`): any 2-query test that accepts
  every dictator with probability `1` also accepts `strictMajorityOn S` on every odd-sized subset
  `S` with probability `1`, so there is no 2-query local tester for dictators when `|ι| > 2`.
* **Exercise 7.8** (`Cslib.BitString.andHomTest`, `Cslib.BitString.acceptProb_andHomTest_parityOn`,
  `Cslib.BitString.oddBlrPlusAndHomTest`, `Cslib.BitString.isLocalTester_oddBlrPlusAndHomTest`):
  the 3-query AND-homomorphism test `f(x) ∧ f(y) = f(x ∧ y)` accepts `parityOn S` with exact
  probability `1 / 2 + (3 / 4 - 1 / 4 * (-1) ^ |S|) * 2 ^ (-|S|) ≤ 1 / 2 + 2 ^ (-|S|)` (and `1`
  for `|S| ≤ 1`), and mixing it uniformly with the Odd BLR test yields a 3-query local tester for
  dictators with rejection rate `1 / 40`.

## Main definitions

* `Cslib.BitString.matchingHalves`, `Cslib.BitString.matchingHalvesTest`: matching-halves string
  property and its 2-query local tester.
* `Cslib.BitString.oddWeightStrings`: the property of strings with odd Hamming weight.
* `Cslib.BitString.andHomTest`: the 3-query AND-homomorphism test `f(x) ∧ f(y) = f(x ∧ y)`.
* `Cslib.BitString.oddBlrTest`: the 3-query Odd BLR test as a `LocalTest`.
* `Cslib.BitString.oddBlrPlusAndHomTest`: the 3-query 50/50 mixture of `oddBlrTest` and
  `andHomTest`.

## Main results

* `Cslib.BitString.isLocalTester_matchingHalvesTest_two`,
  `Cslib.BitString.isLocalTester_matchingHalvesTest`: Exercise 7.2.
* `Cslib.BitString.acceptProb_eq_one_of_card_lt_oddWeightStrings`,
  `Cslib.BitString.exists_hammingDist_oddWeightStrings_eq_one`,
  `Cslib.BitString.not_isLocalTester_oddWeightStrings_of_card_lt`: Exercise 7.5.
* `Cslib.BitString.acceptProb_strictMajorityOn_eq_one_of_card_le_two`,
  `Cslib.BitString.not_isLocalTester_dictators_of_card_le_two`: Exercise 7.6.
* `Cslib.BitString.acceptProb_andHomTest_parityOn`,
  `Cslib.BitString.acceptProb_andHomTest_parityOn_le`,
  `Cslib.BitString.expect_andHom_parityOn_le`,
  `Cslib.BitString.acceptProb_andHomTest_le_add_two_mul_hammingDist`,
  `Cslib.BitString.isLocalTester_oddBlrPlusAndHomTest`: Exercise 7.8.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.5, Exercises 7.2, 7.5, 7.6, and 7.8,
  pp. 195–196][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset PCP
open scoped BigOperators

/-! ### Exercise 7.2: 2-query local tester for matching halves -/

section MatchingHalves

/-- The **matching-halves property** `ℳ = {(x, y) ∈ {0, 1}^{2n} : x = y}`
[O'Donnell, Exercise 7.2, p. 195][ODonnell2014]: strings over `ι ⊕ ι` whose first half agrees
coordinatewise with their second half. -/
@[expose] def matchingHalves (ι : Type*) : Set (ι ⊕ ι → Bool) :=
  {w | ∀ i, w (.inl i) = w (.inr i)}

/-- The **2-query matching-halves tester** [O'Donnell, Exercise 7.2][ODonnell2014]: picks a
uniformly random coordinate `i : ι`, queries `w (.inl i)` and `w (.inr i)`, and accepts iff they
are equal. -/
@[expose] def matchingHalvesTest (ι : Type*) : LocalTest (ι ⊕ ι) ι (Fin 2) Bool where
  query i := ![.inl i, .inr i]
  Accepts _ a := a 0 = a 1

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Exact acceptance probability of `matchingHalvesTest`: the fraction of coordinates `i : ι` where
the two halves agree. -/
theorem acceptProb_matchingHalvesTest (w : ι ⊕ ι → Bool) :
    (matchingHalvesTest ι).acceptProb w =
      1 - (#{i : ι | w (.inl i) ≠ w (.inr i)} : ℝ) / Fintype.card ι := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [LocalTest.acceptProb_eq_card_div]
  have hpass : #{i : ι | (matchingHalvesTest ι).Passes w i} =
      #{i : ι | w (.inl i) = w (.inr i)} :=
    congrArg Finset.card (Finset.filter_congr fun i _ => by
      simp only [LocalTest.Passes, matchingHalvesTest, Matrix.cons_val_zero, Matrix.cons_val_one])
  have hsplit : #{i : ι | (matchingHalvesTest ι).Passes w i} +
      #{i : ι | w (.inl i) ≠ w (.inr i)} = Fintype.card ι := by
    rw [hpass]
    simpa only [ne_eq, card_univ] using
      card_filter_add_card_filter_not (s := univ) (fun i : ι => w (.inl i) = w (.inr i))
  have hR : (#{i : ι | (matchingHalvesTest ι).Passes w i} : ℝ) +
      #{i : ι | w (.inl i) ≠ w (.inr i)} = Fintype.card ι := by exact_mod_cast hsplit
  rw [eq_sub_iff_add_eq, ← add_div, hR, div_self hcard]

omit [Nonempty ι] in
/-- Copying the first half onto the second half produces a matching-halves string at Hamming
distance equal to the number of disagreeing coordinates. -/
theorem exists_hammingDist_matchingHalves_eq (w : ι ⊕ ι → Bool) :
    ∃ g ∈ matchingHalves ι, hammingDist w g = #{i : ι | w (.inl i) ≠ w (.inr i)} := by
  classical
  refine ⟨Sum.elim (fun i => w (.inl i)) (fun i => w (.inl i)), fun i => rfl, ?_⟩
  rw [hammingDist]
  refine Finset.card_bij (fun p _ => Sum.elim id id p) ?_ ?_ ?_
  · rintro (i | i) hp
    · simp at hp
    · simp only [mem_filter, mem_univ, true_and, Sum.elim_inr] at hp ⊢
      exact Ne.symm hp
  · rintro (i₁ | i₁) hp₁ (i₂ | i₂) hp₂ h
    · simp at hp₁
    · simp at hp₁
    · simp at hp₂
    · exact congrArg Sum.inr h
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact ⟨.inr i, by simp [Ne.symm hi], rfl⟩

/-- **Exercise 7.2 (sharp rate `2`)** [O'Donnell, Exercise 7.2, p. 195][ODonnell2014]:
`matchingHalvesTest` is a 2-query local tester for `matchingHalves` with rejection rate `2`. -/
theorem isLocalTester_matchingHalvesTest_two :
    (matchingHalvesTest ι).IsLocalTester (matchingHalves ι) 2 where
  lam_pos := two_pos
  complete w hw := by
    rw [acceptProb_matchingHalvesTest]
    have h0 : #{i : ι | w (.inl i) ≠ w (.inr i)} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => not_not.mpr (hw i)
    simp [h0]
  sound w ε _ _ hacc := by
    rw [acceptProb_matchingHalvesTest] at hacc
    obtain ⟨g, hg, hdist⟩ := exists_hammingDist_matchingHalves_eq w
    refine ⟨g, hg, ?_⟩
    rw [hdist, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, ← div_div,
      div_right_comm]
    linarith

/-- **Exercise 7.2** [O'Donnell, Exercise 7.2, p. 195][ODonnell2014]: `matchingHalvesTest` is a
2-query local tester for `matchingHalves` with rejection rate `1`. -/
theorem isLocalTester_matchingHalvesTest :
    (matchingHalvesTest ι).IsLocalTester (matchingHalves ι) 1 :=
  isLocalTester_matchingHalvesTest_two.mono zero_lt_one one_le_two

end MatchingHalves

/-! ### Exercise 7.5: Locally testing odd Hamming weight requires `n` queries -/

section OddWeight

/-- The **odd Hamming weight property** `𝒪 = {w ∈ 𝔽₂ⁿ : Odd (weight w)}`
[O'Donnell, Exercise 7.5, p. 196][ODonnell2014]. -/
@[expose] def oddWeightStrings (ι : Type*) [Fintype ι] : Set (ι → Bool) :=
  {w | Odd (weight w)}

variable {ι R Q : Type*} [Fintype ι] [Fintype R] [Fintype Q]

/-- Every even-weight string is at Hamming distance `1` from `oddWeightStrings` (relative distance
`1 / |ι| > 0`), and no closer. -/
theorem exists_hammingDist_oddWeightStrings_eq_one [Nonempty ι] {v : ι → Bool}
    (hv : v ∉ oddWeightStrings ι) :
    (∀ w ∈ oddWeightStrings ι, 1 ≤ hammingDist v w) ∧
      ∃ w ∈ oddWeightStrings ι, hammingDist v w = 1 := by
  classical
  refine ⟨fun w hw => Nat.one_le_iff_ne_zero.mpr fun h0 => hv (hammingDist_eq_zero.mp h0 ▸ hw), ?_⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hflip : Odd (weight (Function.update v j (!v j))) := by
    cases hj : v j
    · rw [Bool.not_false, weight_update_true hj, Nat.odd_add_one]
      exact hv
    · rw [Bool.not_true]
      change ¬Odd (weight v) at hv
      rw [← weight_update_false hj, Nat.odd_add_one, not_not] at hv
      exact hv
  refine ⟨Function.update v j (!v j), hflip, ?_⟩
  rw [hammingDist]
  have hflt : (univ.filter fun i : ι => v i ≠ Function.update v j (!v j) i) = {j} := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hflt, card_singleton]

/-- **Exercise 7.5 (acceptance collapse)** [O'Donnell, Exercise 7.5, p. 196][ODonnell2014]: any
local test making strictly fewer than `|ι|` queries that accepts every odd-weight string with
probability `1` in fact accepts *every* string `v : ι → Bool` with probability `1`. -/
theorem acceptProb_eq_one_of_card_lt_oddWeightStrings (T : LocalTest ι R Q Bool)
    (hQ : Fintype.card Q < Fintype.card ι)
    (hcomp : ∀ w ∈ oddWeightStrings ι, T.acceptProb w = 1) (v : ι → Bool) :
    T.acceptProb v = 1 := by
  classical
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hQ)
  obtain ⟨i₀⟩ := hι
  have hw₀ : (fun i : ι => decide (i = i₀)) ∈ oddWeightStrings ι := by
    have h1 : weight (fun i : ι => decide (i = i₀)) = 1 := by
      rw [weight]
      have hflt : (univ.filter fun i : ι => decide (i = i₀) = true) = {i₀} := by
        ext i
        simp
      rw [hflt, card_singleton]
    change Odd (weight fun i : ι => decide (i = i₀))
    rw [h1]
    exact odd_one
  have hR : Nonempty R :=
    T.nonempty_of_acceptProb_pos (by rw [hcomp _ hw₀]; exact zero_lt_one)
  rw [LocalTest.acceptProb_eq_one_iff]
  intro r
  have hlt : #(univ.image (T.query r)) < #(univ : Finset ι) :=
    Finset.card_image_le.trans_lt (by simpa [card_univ] using hQ)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let w : ι → Bool := if Odd (weight v) then v else Function.update v j (!v j)
  have hw_odd : w ∈ oddWeightStrings ι := by
    dsimp only [w]
    split_ifs with hv
    · exact hv
    · change Odd (weight (Function.update v j (!v j)))
      cases hjv : v j
      · rw [Bool.not_false, weight_update_true hjv, Nat.odd_add_one]
        exact hv
      · rw [Bool.not_true]
        rw [← weight_update_false hjv, Nat.odd_add_one, not_not] at hv
        exact hv
  have hpass : T.Passes w r := (LocalTest.acceptProb_eq_one_iff T).mp (hcomp w hw_odd) r
  have hagree : (fun q => v (T.query r q)) = fun q => w (T.query r q) := by
    funext q
    have hne : T.query r q ≠ j := fun heq => hj (Finset.mem_image.mpr ⟨q, mem_univ q, heq⟩)
    dsimp only [w]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hne]
  rwa [LocalTest.Passes, hagree]

/-- **Exercise 7.5 (query lower bound)** [O'Donnell, Exercise 7.5, p. 196][ODonnell2014]: no local
tester for `oddWeightStrings ι` with strictly fewer than `|ι|` queries exists for any positive
rejection rate. -/
theorem not_isLocalTester_oddWeightStrings_of_card_lt (T : LocalTest ι R Q Bool)
    (hQ : Fintype.card Q < Fintype.card ι) (lam : ℝ) :
    ¬T.IsLocalTester (oddWeightStrings ι) lam := by
  intro hT
  have h1 : T.acceptProb (fun _ => false) = 1 :=
    acceptProb_eq_one_of_card_lt_oddWeightStrings T hQ hT.complete (fun _ => false)
  have hmem : Odd (weight (fun _ : ι => false)) := hT.acceptProb_eq_one_iff.mp h1
  have hw0 : weight (fun _ : ι => false) = 0 := by simp [weight]
  rw [hw0] at hmem
  exact Nat.not_odd_zero hmem

end OddWeight

/-! ### Exercise 7.6: No 2-query local tester for dictators (`n > 2`) -/

section DictatorTwoQuery

variable {ι R Q : Type*} [Fintype R] [Fintype Q]

/-- **Exercise 7.6 (majority passes every 2-query dictator test)**
[O'Donnell, Exercise 7.6, p. 196][ODonnell2014]: any local test making at most `2` queries that
accepts every dictator `longCode i` with probability `1` also accepts `strictMajorityOn S` with
probability `1` for every odd-sized subset `S : Finset ι`. -/
theorem acceptProb_strictMajorityOn_eq_one_of_card_le_two
    (T : LocalTest (ι → Bool) R Q Bool) (hQ : Fintype.card Q ≤ 2)
    (hcomp : ∀ i : ι, T.acceptProb (longCode i) = 1) {S : Finset ι} (hS : Odd #S) :
    T.acceptProb (strictMajorityOn S) = 1 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hS with ⟨k, hk⟩; omega)
  obtain ⟨i₀, _⟩ := hSne
  have hR : Nonempty R :=
    T.nonempty_of_acceptProb_pos (by rw [hcomp i₀]; exact zero_lt_one)
  have hhalf (x : ι → Bool) : #S / 2 < #(S.filter fun i => x i = strictMajorityOn S x) := by
    have hle := card_filter_eq_le_half_of_strictMajorityOn_ne S x (!strictMajorityOn S x)
      (by cases strictMajorityOn S x <;> decide)
    have hsplit := card_filter_add_card_filter_not (s := S) (fun i => x i = strictMajorityOn S x)
    have hnot : (S.filter fun i => ¬x i = strictMajorityOn S x) =
        S.filter fun i => x i = !strictMajorityOn S x :=
      filter_congr fun i _ => by cases x i <;> cases strictMajorityOn S x <;> decide
    rw [hnot] at hsplit
    rcases hS with ⟨k, hk⟩
    omega
  rw [LocalTest.acceptProb_eq_one_iff]
  intro r
  suffices ∃ i : ι, ∀ q : Q, strictMajorityOn S (T.query r q) = longCode i (T.query r q) by
    obtain ⟨i, hi⟩ := this
    have hpass : T.Passes (longCode i) r := (LocalTest.acceptProb_eq_one_iff T).mp (hcomp i) r
    rwa [LocalTest.Passes, show (fun q => strictMajorityOn S (T.query r q)) =
      fun q => longCode i (T.query r q) from funext hi]
  by_cases hQe : Nonempty Q
  · obtain ⟨q₁⟩ := hQe
    have herase : #((univ : Finset Q).erase q₁) ≤ 1 := by
      have := card_erase_add_one (mem_univ q₁)
      rw [card_univ] at this
      omega
    obtain ⟨q₂, hq₁₂⟩ : ∃ q₂ : Q, ∀ q : Q, q = q₁ ∨ q = q₂ := by
      by_cases hex : ∃ q₂ : Q, q₂ ≠ q₁
      · obtain ⟨q₂, hne⟩ := hex
        refine ⟨q₂, fun q => ?_⟩
        by_cases hq : q = q₁
        · exact Or.inl hq
        · exact Or.inr (Finset.card_le_one_iff.mp herase
            (mem_erase.mpr ⟨hq, mem_univ q⟩) (mem_erase.mpr ⟨hne, mem_univ q₂⟩))
      · push Not at hex
        exact ⟨q₁, fun q => Or.inl (hex q)⟩
    set A := S.filter fun i => T.query r q₁ i = strictMajorityOn S (T.query r q₁)
    set B := S.filter fun i => T.query r q₂ i = strictMajorityOn S (T.query r q₂)
    have hA : #S / 2 < #A := hhalf (T.query r q₁)
    have hB : #S / 2 < #B := hhalf (T.query r q₂)
    have hunion : #(A ∪ B) ≤ #S :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hinter_pos : 0 < #(A ∩ B) := by
      have hiu := card_union_add_card_inter A B
      rcases hS with ⟨k, hk⟩
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
    refine ⟨i, fun q => ?_⟩
    rcases hq₁₂ q with rfl | rfl
    · exact ((Finset.mem_filter.mp hiA).2).symm
    · exact ((Finset.mem_filter.mp hiB).2).symm
  · exact ⟨i₀, fun q => (hQe ⟨q⟩).elim⟩

/-- **Exercise 7.6 (no 2-query dictator tester)**
[O'Donnell, Exercise 7.6, p. 196][ODonnell2014]: whenever `|ι| > 2`, there is no 2-query local
tester for the property of being a dictator with any positive rejection rate. -/
theorem not_isLocalTester_dictators_of_card_le_two [Fintype ι] [DecidableEq ι]
    (T : LocalTest (ι → Bool) R Q Bool) (hι : 2 < Fintype.card ι)
    (hQ : Fintype.card Q ≤ 2) (lam : ℝ) :
    ¬T.IsLocalTester (Set.range (longCode (ι := ι))) lam := by
  intro hT
  obtain ⟨S, -, hS3⟩ := Finset.exists_subset_card_eq (show 3 ≤ #(univ : Finset ι) by
    rw [card_univ]
    omega)
  have hSodd : Odd #S := by
    rw [hS3]
    exact ⟨1, rfl⟩
  have h1 : T.acceptProb (strictMajorityOn S) = 1 :=
    acceptProb_strictMajorityOn_eq_one_of_card_le_two T hQ
      (fun i => hT.complete _ ⟨i, rfl⟩) hSodd
  obtain ⟨j, hj⟩ := hT.acceptProb_eq_one_iff.mp h1
  by_cases hjS : j ∈ S
  · have hval := congrFun hj (fun i => decide (i = j))
    have hflt : (S.filter fun i => decide (i = j) = true) = {j} := by
      ext i
      simp only [mem_filter, decide_eq_true_eq, mem_singleton]
      exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨hjS, rfl⟩⟩
    simp only [longCode_apply, decide_true, strictMajorityOn, hflt, card_singleton, hS3] at hval
    norm_num at hval
  · have hval := congrFun hj (fun i => decide (i ∈ S))
    have hflt : (S.filter fun i => decide (i ∈ S) = true) = S := by
      ext i
      simp only [mem_filter, decide_eq_true_eq, and_iff_left_iff_imp]
      exact id
    simp only [longCode_apply, decide_eq_false_iff_not.mpr hjS, strictMajorityOn, hflt, hS3] at hval
    norm_num at hval

end DictatorTwoQuery

/-! ### Exercise 7.8: 3-query AND-homomorphism test and dictator testing -/

section AndHomomorphism

variable (ι : Type*)

/-- The **3-query AND-homomorphism test** [O'Donnell, Exercise 7.8(a), p. 196][ODonnell2014]:
samples independent uniformly random `x, y : ι → Bool`, sets `z i = x i && y i`, and accepts iff
`f x && f y = f z`. -/
@[expose] def andHomTest : LocalTest (ι → Bool) ((ι → Bool) × (ι → Bool)) (Fin 3) Bool where
  query p := ![p.1, p.2, fun i => p.1 i && p.2 i]
  Accepts _ a := (a 0 && a 1) = a 2

/-- The **3-query Odd BLR test** [O'Donnell, §7.4 & Exercise 7.8(b)][ODonnell2014] packaged as a
`LocalTest`: samples independent uniformly random `x, y : ι → Bool` and `b : Bool`, and accepts iff
`f x ^^ f y ^^ f (x + y + const b) = b`. -/
@[expose] def oddBlrTest :
    LocalTest (ι → Bool) (((ι → Bool) × (ι → Bool)) × Bool) (Fin 3) Bool where
  query
    | ((x, y), b) => ![x, y, x + y + fun _ => b]
  Accepts
    | (_, b), a => (a 0 ^^ a 1 ^^ a 2) = b

/-- The **3-query Odd-BLR + AND-homomorphism dictator tester**
[O'Donnell, Exercise 7.8(b), p. 196][ODonnell2014]: uniformly mixes `oddBlrTest ι` and
`andHomTest ι`. -/
@[expose] def oddBlrPlusAndHomTest :
    LocalTest (ι → Bool)
      (Bool × ((((ι → Bool) × (ι → Bool)) × Bool) × ((ι → Bool) × (ι → Bool))))
      (Fin 3) Bool :=
  LocalTest.mix fun b =>
    if b then (oddBlrTest ι).comapRand Prod.fst
    else (andHomTest ι).comapRand Prod.snd

variable {ι} [Fintype ι] [DecidableEq ι]

/-- Acceptance probability of `oddBlrTest` equals `oddBlrAcceptance`. -/
theorem acceptProb_oddBlrTest (f : (ι → Bool) → Bool) :
    (oddBlrTest ι).acceptProb f = oddBlrAcceptance f := by
  classical
  rw [oddBlrAcceptance_def, LocalTest.acceptProb, Fintype.expect_prod_type,
    Fintype.expect_prod_type]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun b _ => ?_
  simp only [LocalTest.Passes, oddBlrTest, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Exact acceptance probability of `oddBlrPlusAndHomTest`: the average of `oddBlrAcceptance` and
`(andHomTest ι).acceptProb`. -/
theorem acceptProb_oddBlrPlusAndHomTest (f : (ι → Bool) → Bool) :
    (oddBlrPlusAndHomTest ι).acceptProb f =
      (oddBlrAcceptance f + (andHomTest ι).acceptProb f) / 2 := by
  rw [oddBlrPlusAndHomTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
    ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
    acceptProb_oddBlrTest]

/-- **Exercise 7.8(a) (exact formula)** [O'Donnell, Exercise 7.8(a), p. 196][ODonnell2014]: the
AND-homomorphism test accepts the parity function `parityOn S` with probability
`1 / 2 + (3 / 4 - 1 / 4 * (-1) ^ |S|) * 2 ^ (-|S|)`. -/
theorem acceptProb_andHomTest_parityOn (S : Finset ι) :
    (andHomTest ι).acceptProb (parityOn S) =
      1 / 2 + (3 / 4 - 1 / 4 * (-1 : ℝ) ^ #S) * (2 : ℝ)⁻¹ ^ #S := by
  classical
  have hpair (g : Bool × Bool → ℝ) :
      (𝔼 p : (ι → Bool) × (ι → Bool), ∏ i ∈ S, g (p.1 i, p.2 i)) =
        (𝔼 q : Bool × Bool, g q) ^ #S := by
    let e : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    let g' (i : ι) (q : Bool × Bool) : ℝ := if i ∈ S then g q else 1
    have h1 : ∀ p : (ι → Bool) × (ι → Bool),
        (∏ i ∈ S, g (p.1 i, p.2 i)) = ∏ i : ι, g' i (e p i) := fun p => by
      simp only [g', e, Equiv.coe_fn_mk, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    rw [Fintype.expect_equiv e (fun p => ∏ i, g' i (e p i)) (fun f => ∏ i, g' i (f i))
        (fun _ => rfl), ← Cslib.ForMathlib.Fintype.prod_expect g']
    have h2 : ∀ i : ι, (𝔼 q : Bool × Bool, g' i q) = if i ∈ S then 𝔼 q, g q else 1 := fun i => by
      dsimp only [g']
      split_ifs
      · rfl
      · exact Fintype.expect_const 1
    simp_rw [h2, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hind (u v w : Bool) :
      (if (u && v) = w then (1 : ℝ) else 0) =
        1 / 2 + 1 / 4 * (signVal w + signVal u * signVal w + signVal v * signVal w -
          signVal u * signVal v * signVal w) := by
    cases u <;> cases v <;> cases w <;> norm_num [signVal]
  have hpt (p : (ι → Bool) × (ι → Bool)) :
      (if (andHomTest ι).Passes (parityOn S) p then (1 : ℝ) else 0) =
        1 / 2 + 1 / 4 * ((∏ i ∈ S, signVal (p.1 i && p.2 i)) +
          (∏ i ∈ S, signVal (p.1 i) * signVal (p.1 i && p.2 i)) +
          (∏ i ∈ S, signVal (p.2 i) * signVal (p.1 i && p.2 i)) -
          (∏ i ∈ S, signVal (p.1 i) * signVal (p.2 i) * signVal (p.1 i && p.2 i))) := by
    simp only [LocalTest.Passes, andHomTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hind, ← chi_eq_signVal_parityOn,
      chi_eq_prod_signVal, ← Finset.prod_mul_distrib]
  rw [LocalTest.acceptProb]
  simp_rw [hpt]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_add_distrib,
    hpair (fun q => signVal (q.1 && q.2)),
    hpair (fun q => signVal q.1 * signVal (q.1 && q.2)),
    hpair (fun q => signVal q.2 * signVal (q.1 && q.2)),
    hpair (fun q => signVal q.1 * signVal q.2 * signVal (q.1 && q.2))]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, signVal]
  norm_num
  rw [neg_pow]
  ring

/-- **Exercise 7.8(a) (base cases `|S| = 0, 1`)**: the AND-homomorphism test accepts the constant
`false` parity (`S = ∅`) and every dictator (`S = {i}`) with probability `1`. -/
theorem acceptProb_andHomTest_parityOn_empty :
    (andHomTest ι).acceptProb (parityOn (∅ : Finset ι)) = 1 := by
  rw [acceptProb_andHomTest_parityOn]
  norm_num

/-- Every dictator passes the AND-homomorphism test with probability `1`. -/
theorem acceptProb_andHomTest_longCode (i : ι) :
    (andHomTest ι).acceptProb (longCode i) = 1 := by
  rw [show longCode i = parityOn ({i} : Finset ι) from (funext (parityOn_singleton i)).symm,
    acceptProb_andHomTest_parityOn]
  norm_num

/-- **Exercise 7.8(a) (upper bound)** [O'Donnell, Exercise 7.8(a), p. 196][ODonnell2014]: the
AND-homomorphism test accepts `parityOn S` with probability at most `1 / 2 + 2 ^ (-|S|)`. -/
theorem acceptProb_andHomTest_parityOn_le (S : Finset ι) :
    (andHomTest ι).acceptProb (parityOn S) ≤ 1 / 2 + (2 : ℝ)⁻¹ ^ #S := by
  rw [acceptProb_andHomTest_parityOn]
  have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ #S := by
    rcases Nat.even_or_odd #S with h | h <;> simp [h.neg_one_pow]
  have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ #S := by positivity
  nlinarith

/-- Anti-correlation of `parityOn S` against any third-query function `f₃` when `|S| ≥ 2`:
`Pr[parityOn S x ∧ parityOn S y = f₃ (x ∧ y)] ≤ 7 / 8`. Resampling two distinct coordinates of `S`
fixes `x ∧ y` on the `9 / 16` events where both coordinate-wise ANDs vanish, forcing at least
`2 / 16` disagreements regardless of `f₃`. -/
theorem expect_andHom_parityOn_le {S : Finset ι} (hS : 2 ≤ #S)
    (f₃ : (ι → Bool) → Bool) :
    (𝔼 p : (ι → Bool) × (ι → Bool),
      if (parityOn S p.1 && parityOn S p.2) = f₃ (fun i => p.1 i && p.2 i) then (1 : ℝ) else 0) ≤
      7 / 8 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  have hparity (z : ι → Bool) (u₁ u₂ : Bool) :
      parityOn S (Function.update (Function.update z a u₁) b u₂) =
        (parityOn ((S.erase a).erase b) z ^^ u₁ ^^ u₂) := by
    rw [parityOn_eq_xor_erase ha, Function.update_of_ne hab, Function.update_self,
      parityOn_eq_xor_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Function.update_self,
      parityOn_update_of_notMem (Finset.notMem_erase _ _),
      parityOn_update_of_notMem (fun h => Finset.notMem_erase a S (Finset.mem_of_mem_erase h))]
    cases parityOn ((S.erase a).erase b) z <;> cases u₁ <;> cases u₂ <;> rfl
  have hres (c : ι) (Φ : (ι → Bool) → (ι → Bool) → ℝ) :
      (𝔼 p : (ι → Bool) × (ι → Bool), Φ p.1 p.2) =
        𝔼 p : (ι → Bool) × (ι → Bool), 𝔼 u : Bool, 𝔼 v : Bool,
          Φ (Function.update p.1 c u) (Function.update p.2 c v) := by
    rw [Fintype.expect_prod_type, ← Fintype.expect_expect_update (fun x => 𝔼 y, Φ x y) c,
      Fintype.expect_prod_type]
    refine expect_congr rfl fun x _ => ?_
    calc (𝔼 u : Bool, 𝔼 y : ι → Bool, Φ (Function.update x c u) y)
        = 𝔼 u : Bool, 𝔼 y : ι → Bool, 𝔼 v : Bool,
            Φ (Function.update x c u) (Function.update y c v) :=
          expect_congr rfl fun u _ =>
            (Fintype.expect_expect_update (fun y => Φ (Function.update x c u) y) c).symm
      _ = 𝔼 y : ι → Bool, 𝔼 u : Bool, 𝔼 v : Bool,
            Φ (Function.update x c u) (Function.update y c v) :=
          Finset.expect_comm _ _ _
  have h16 (p₀ q₀ c : Bool) :
      (𝔼 u₁ : Bool, 𝔼 v₁ : Bool, 𝔼 u₂ : Bool, 𝔼 v₂ : Bool,
        if (u₁ && v₁) || (u₂ && v₂) then (1 : ℝ)
        else if ((p₀ ^^ u₁ ^^ u₂) && (q₀ ^^ v₁ ^^ v₂)) = c then (1 : ℝ) else 0) ≤ 7 / 8 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
    cases p₀ <;> cases q₀ <;> cases c <;> norm_num
  rw [hres b (fun x y =>
      if (parityOn S x && parityOn S y) = f₃ (fun i => x i && y i) then (1 : ℝ) else 0),
    hres a (fun x y => 𝔼 u₂ : Bool, 𝔼 v₂ : Bool,
      if (parityOn S (Function.update x b u₂) && parityOn S (Function.update y b v₂)) =
        f₃ (fun i => Function.update x b u₂ i && Function.update y b v₂ i) then (1 : ℝ) else 0)]
  refine Finset.expect_le univ_nonempty fun p _ => ?_
  let z₀ : ι → Bool := fun i =>
    Function.update (Function.update p.1 a false) b false i &&
      Function.update (Function.update p.2 a false) b false i
  refine (Finset.expect_le_expect fun u₁ _ => Finset.expect_le_expect fun v₁ _ =>
    Finset.expect_le_expect fun u₂ _ => Finset.expect_le_expect fun v₂ _ => ?_).trans
      (h16 (parityOn ((S.erase a).erase b) p.1) (parityOn ((S.erase a).erase b) p.2) (f₃ z₀))
  by_cases hor : ((u₁ && v₁) || (u₂ && v₂)) = true
  · rw [ite_eq_left hor]
    split_ifs <;> norm_num
  · rw [ite_eq_right hor]
    have h1 : (u₁ && v₁) = false := Bool.eq_false_iff.mpr fun h => hor (by simp [h])
    have h2 : (u₂ && v₂) = false := Bool.eq_false_iff.mpr fun h => hor (by simp [h])
    have hz : (fun i => Function.update (Function.update p.1 a u₁) b u₂ i &&
        Function.update (Function.update p.2 a v₁) b v₂ i) = z₀ := by
      ext i
      by_cases hib : i = b
      · subst hib
        simp [z₀, h2]
      · by_cases hia : i = a
        · subst hia
          simp [z₀, hib, h1]
        · simp [z₀, hib, hia]
    rw [hz, hparity p.1 u₁ u₂, hparity p.2 v₁ v₂]

/-- Two-query union bound for the AND-homomorphism test near a parity of degree at least `2`:
if `f` is within relative Hamming distance `δ` of `parityOn S` with `|S| ≥ 2`, then
`(andHomTest ι).acceptProb f ≤ 7 / 8 + 2 * δ`. -/
theorem acceptProb_andHomTest_le_add_two_mul_hammingDist (f : (ι → Bool) → Bool)
    {S : Finset ι} (hS : 2 ≤ #S) :
    (andHomTest ι).acceptProb f ≤
      7 / 8 + 2 * ((hammingDist f (parityOn S) : ℝ) / Fintype.card (ι → Bool)) := by
  classical
  have hpt (p : (ι → Bool) × (ι → Bool)) :
      (if (andHomTest ι).Passes f p then (1 : ℝ) else 0) ≤
        (if (parityOn S p.1 && parityOn S p.2) = f (fun i => p.1 i && p.2 i)
          then (1 : ℝ) else 0) +
        (if f p.1 ≠ parityOn S p.1 then (1 : ℝ) else 0) +
        (if f p.2 ≠ parityOn S p.2 then (1 : ℝ) else 0) := by
    simp only [LocalTest.Passes, andHomTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    by_cases h1 : f p.1 = parityOn S p.1 <;> by_cases h2 : f p.2 = parityOn S p.2
    · simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, le_refl]
    · simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  have hdist_exp : (𝔼 x : ι → Bool, if f x ≠ parityOn S x then (1 : ℝ) else 0) =
      (hammingDist f (parityOn S) : ℝ) / Fintype.card (ι → Bool) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    rfl
  have hmarg₁ : (𝔼 p : (ι → Bool) × (ι → Bool), if f p.1 ≠ parityOn S p.1 then (1 : ℝ) else 0) =
      (hammingDist f (parityOn S) : ℝ) / Fintype.card (ι → Bool) := by
    rw [Fintype.expect_prod_type]
    exact (expect_congr rfl fun _ _ => Finset.expect_const univ_nonempty _).trans hdist_exp
  have hmarg₂ : (𝔼 p : (ι → Bool) × (ι → Bool), if f p.2 ≠ parityOn S p.2 then (1 : ℝ) else 0) =
      (hammingDist f (parityOn S) : ℝ) / Fintype.card (ι → Bool) := by
    rw [Fintype.expect_prod_type]
    exact (Finset.expect_const univ_nonempty _).trans hdist_exp
  have hexp := Finset.expect_le_expect (s := univ) fun p _ => hpt p
  rw [← LocalTest.acceptProb, Finset.expect_add_distrib, Finset.expect_add_distrib,
    hmarg₁, hmarg₂] at hexp
  linarith [expect_andHom_parityOn_le hS f]

/-- **Exercise 7.8(b)** [O'Donnell, Exercise 7.8(b), p. 196][ODonnell2014]: uniformly mixing the
3-query Odd BLR test and the 3-query AND-homomorphism test gives a 3-query local tester for the
property of being a dictator with rejection rate `1 / 40`. -/
theorem isLocalTester_oddBlrPlusAndHomTest :
    (oddBlrPlusAndHomTest ι).IsLocalTester (Set.range (longCode (ι := ι))) (1 / 40) where
  lam_pos := by norm_num
  complete := by
    rintro _ ⟨i, rfl⟩
    rw [acceptProb_oddBlrPlusAndHomTest, acceptProb_andHomTest_longCode,
      show longCode i = parityOn ({i} : Finset ι) from (funext (parityOn_singleton i)).symm,
      ← hastadAcceptance_zero, hastadAcceptance_parityOn]
    simp only [card_singleton, ite_eq_left odd_one]
    norm_num
  sound f ε hε0 hε1 hacc := by
    classical
    rw [acceptProb_oddBlrPlusAndHomTest] at hacc
    set F : (ι → Bool) → ℝ := fun x => signVal (f x)
    set oddSets := (univ : Finset (Finset ι)).filter fun S => Odd #S
    have hand_le : (andHomTest ι).acceptProb f ≤ 1 := (andHomTest ι).acceptProb_le_one f
    by_cases hne : oddSets.Nonempty
    · obtain ⟨S, hSmem, hSmax⟩ := oddSets.exists_max_image (fourierCoeff F) hne
      have hSodd : Odd #S := (Finset.mem_filter.mp hSmem).2
      have hob : oddBlrAcceptance f ≤ 1 / 2 + 1 / 2 * max 0 (fourierCoeff F S) :=
        oddBlrAcceptance_le_of_fourierCoeff_le (le_max_left _ _) fun T hT =>
          (hSmax T (Finset.mem_filter.mpr ⟨mem_univ T, hT⟩)).trans (le_max_right _ _)
      have hpos : 0 < fourierCoeff F S := by
        by_contra hle
        push Not at hle
        rw [max_eq_left hle] at hob
        linarith
      rw [max_eq_right hpos.le] at hob
      set δ : ℝ := (hammingDist f (parityOn S) : ℝ) / Fintype.card (ι → Bool)
      have hcoeff : fourierCoeff F S = 1 - 2 * δ := by
        have hc := fourierCoeff_signVal f S
        rw [mul_div_assoc] at hc
        simpa only [δ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using hc
      rw [hcoeff] at hob
      have hδ : δ ≤ (1 / 20 : ℝ) * ε := by linarith
      rcases eq_or_ne #S 1 with h1 | hne1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨longCode i, ⟨i, rfl⟩, ?_⟩
        rw [show longCode i = parityOn ({i} : Finset ι) from (funext (parityOn_singleton i)).symm]
        exact hδ.trans (by linarith)
      · have hS2 : 2 ≤ #S := by rcases hSodd with ⟨k, hk⟩; omega
        have hand_bd : (andHomTest ι).acceptProb f ≤ 7 / 8 + 2 * δ :=
          acceptProb_andHomTest_le_add_two_mul_hammingDist f hS2
        linarith
    · have hob : oddBlrAcceptance f = 1 / 2 := by
        rw [oddBlrAcceptance_eq_sum,
          show (univ.filter fun S : Finset ι => Odd #S) = ∅ from
            Finset.not_nonempty_iff_eq_empty.mp hne,
          Finset.sum_empty]
        norm_num
      linarith

end AndHomomorphism

end Cslib.BitString
