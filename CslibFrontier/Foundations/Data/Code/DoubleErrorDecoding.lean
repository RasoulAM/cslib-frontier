/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode
import CslibFrontier.Foundations.Data.Code.BinaryAlternantCode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Decoding the double-error-correcting binary alternant code

The binary narrow-sense alternant code of designed distance five has the two checks
`s₁ = ∑ i, y i * α i` and `s₃ = ∑ i, y i * α i ^ 3`. Its decoder reads the error locations off
these two values. One error at `i` gives `s₁ = α i` and `s₃ = s₁ ^ 3`. Two errors at `i ≠ j` make
`α i` and `α j` the roots of `x ^ 2 + s₁ * x + (s₃ * s₁⁻¹ + s₁ ^ 2)`.

## Main definitions

* `Cslib.Code.powerSyndrome`: the check of a binary word at one exponent.
* `Cslib.Code.doubleErrorDecode`: the decoder. It returns an error word or signals a failure.

## Main results

* `Cslib.Code.sq_add_mul_add_eq_zero_iff_of_cubes`: the quadratic that locates two errors.
* `Cslib.Code.doubleErrorDecode_eq_some_iff`: the decoder returns `e` exactly when `e` has weight
  at most two and `y - e` is a codeword.
* `Cslib.Code.doubleErrorDecode_add`: it finds every pattern of at most two errors.
* `Cslib.Code.doubleErrorDecode_eq_none_iff`: it signals a failure exactly when every codeword
  is at distance at least three from the received word.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Section 3.8, Figure 3.1 and
  Problem 3.43][Roth2006]
-/

public section

namespace Cslib.Code

variable {E ι : Type*} [Field E] [Algebra (ZMod 2) E] [Fintype ι]

/-- The check `∑ i, y i * α i ^ k` of a binary word `y` with locators `α`. -/
@[expose] def powerSyndrome (α : ι → E) (y : ι → ZMod 2) (k : ℕ) : E :=
  ∑ i, algebraMap (ZMod 2) E (y i) * α i ^ k

/-- The binary word with ones at the locations that satisfy `p`, if there are exactly `k`. -/
@[expose] def locateErrors (p : ι → Prop) [DecidablePred p] (k : ℕ) : Option (ι → ZMod 2) :=
  if (Finset.univ.filter p).card = k then some fun i => if p i then 1 else 0 else none

/-- **Decoder for two errors** [Roth2006], Figure 3.1. The input is the received word. For
distinct nonzero locators the output is the error word, or `none` when no codeword is within
distance two. -/
@[expose] def doubleErrorDecode [DecidableEq E] (α : ι → E) (y : ι → ZMod 2) :
    Option (ι → ZMod 2) :=
  let s₁ := powerSyndrome α y 1
  let s₃ := powerSyndrome α y 3
  if s₁ = 0 ∧ s₃ = 0 then some 0
  else if s₁ ^ 3 = s₃ then locateErrors (fun i => α i = s₁) 1
  else if s₁ ≠ 0 then
    locateErrors (fun i => α i ^ 2 + s₁ * α i + (s₃ * s₁⁻¹ + s₁ ^ 2) = 0) 2
  else none

/-- **Locator quadratic for two errors** [Roth2006], equation (3.6). In characteristic two,
distinct `a` and `b` are the roots of the quadratic formed from `a + b` and `a ^ 3 + b ^ 3`. -/
theorem sq_add_mul_add_eq_zero_iff_of_cubes {K : Type*} [Field K] [CharP K 2] {a b : K}
    (hab : a ≠ b) (x : K) :
    x ^ 2 + (a + b) * x + ((a ^ 3 + b ^ 3) * (a + b)⁻¹ + (a + b) ^ 2) = 0 ↔ x = a ∨ x = b := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs : a + b ≠ 0 := fun h => hab (CharTwo.add_eq_zero.mp h)
  have e : x ^ 2 + (a + b) * x + ((a ^ 3 + b ^ 3) * (a + b)⁻¹ + (a + b) ^ 2) =
      (x - a) * (x - b) := by
    field_simp
    linear_combination ((a + b) ^ 2 * x + a ^ 3 + b ^ 3 + a * b * (a + b)) * h2
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two distinct roots of the locator quadratic have the prescribed sum and sum of cubes. -/
private theorem add_eq_and_cubes_eq {K : Type*} [Field K] [CharP K 2] {a b s t : K} (hs : s ≠ 0)
    (hab : a ≠ b) (ha : a ^ 2 + s * a + (t * s⁻¹ + s ^ 2) = 0)
    (hb : b ^ 2 + s * b + (t * s⁻¹ + s ^ 2) = 0) : a + b = s ∧ a ^ 3 + b ^ 3 = t := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsum : a + b = s := by
    have h : (a - b) * (a + b + s) = 0 := by linear_combination ha - hb
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))
  refine ⟨hsum, ?_⟩
  subst hsum
  field_simp at ha
  linear_combination ha - (a ^ 3 + 3 * a ^ 2 * b + 2 * a * b ^ 2 + t) * h2

section Syndrome

variable {α : ι → E} {y e : ι → ZMod 2}

private theorem powerSyndrome_sub (k : ℕ) :
    powerSyndrome α (y - e) k = powerSyndrome α y k - powerSyndrome α e k := by
  simp [powerSyndrome, sub_mul]

private theorem powerSyndrome_zero (k : ℕ) : powerSyndrome α 0 k = 0 := by
  simp [powerSyndrome]

private theorem powerSyndrome_indicator (p : ι → Prop) [DecidablePred p] (k : ℕ) :
    powerSyndrome α (fun i => if p i then 1 else 0) k = ∑ i with p i, α i ^ k := by
  simp [powerSyndrome, Finset.sum_filter, apply_ite (algebraMap (ZMod 2) E)]

/-- The code of designed distance five has the checks at exponents one and three. -/
private theorem mem_alternantCode_five_iff :
    y ∈ alternantCode (ZMod 2) α α 5 ↔ powerSyndrome α y 1 = 0 ∧ powerSyndrome α y 3 = 0 := by
  rw [mem_alternantCode_binary_narrow_iff]
  change (∀ j : Fin 2, _) ↔ _
  simp [Fin.forall_fin_two, powerSyndrome]

private theorem sub_mem_iff : y - e ∈ alternantCode (ZMod 2) α α 5 ↔
    powerSyndrome α e 1 = powerSyndrome α y 1 ∧ powerSyndrome α e 3 = powerSyndrome α y 3 := by
  rw [mem_alternantCode_five_iff, powerSyndrome_sub, powerSyndrome_sub, sub_eq_zero, sub_eq_zero,
    eq_comm, @eq_comm _ (powerSyndrome α y 3)]

private theorem eq_indicator [DecidableEq ι] (e : ι → ZMod 2) :
    e = fun i => if i ∈ Finset.univ.filter (e · ≠ 0) then 1 else 0 := by
  funext i
  have h : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  simpa using h (e i)

private theorem locateErrors_eq_some_iff {p : ι → Prop} [DecidablePred p] {k : ℕ} :
    locateErrors p k = some e ↔
      (Finset.univ.filter p).card = k ∧ (fun i => if p i then 1 else 0) = e := by
  simp [locateErrors]

private theorem hammingNorm_indicator (p : ι → Prop) [DecidablePred p] :
    hammingNorm (fun i => if p i then (1 : ZMod 2) else 0) = (Finset.univ.filter p).card := by
  simp [hammingNorm]

end Syndrome

variable [DecidableEq E] {α : ι → E} {y e : ι → ZMod 2}

/-- **Problem 3.43** [Roth2006]. The decoder signals a failure when the first check vanishes and
the third does not. -/
theorem doubleErrorDecode_eq_none (h₁ : powerSyndrome α y 1 = 0) (h₃ : powerSyndrome α y 3 ≠ 0) :
    doubleErrorDecode α y = none := by
  simp [doubleErrorDecode, h₁, h₃, h₃.symm]

private theorem sound (hα : Function.Injective α) (h : doubleErrorDecode α y = some e) :
    hammingNorm e ≤ 2 ∧ y - e ∈ alternantCode (ZMod 2) α α 5 := by
  classical
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [sub_mem_iff]
  simp only [doubleErrorDecode] at h
  split_ifs at h with h0 h1 hs
  · obtain rfl := Option.some.inj h
    simp [h0, powerSyndrome_zero]
  · obtain ⟨hc, rfl⟩ := locateErrors_eq_some_iff.mp h
    rw [hammingNorm_indicator, powerSyndrome_indicator, powerSyndrome_indicator, hc]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have hαi : α i = powerSyndrome α y 1 := by
      simpa using hi.ge (Finset.mem_singleton_self i)
    rw [hi, Finset.sum_singleton, Finset.sum_singleton, pow_one, hαi, h1]
    exact ⟨one_le_two, rfl, rfl⟩
  · obtain ⟨hc, rfl⟩ := locateErrors_eq_some_iff.mp h
    rw [hammingNorm_indicator, powerSyndrome_indicator, powerSyndrome_indicator, hc]
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hc
    have hi := (Finset.mem_filter.mp (hS.ge (by simp : i ∈ ({i, j} : Finset ι)))).2
    have hj := (Finset.mem_filter.mp (hS.ge (by simp : j ∈ ({i, j} : Finset ι)))).2
    rw [hS, Finset.sum_pair hij, Finset.sum_pair hij, pow_one, pow_one]
    exact ⟨le_rfl, add_eq_and_cubes_eq hs (hα.ne hij) hi hj⟩

private theorem complete (hα : Function.Injective α) (hα0 : ∀ i, e i ≠ 0 → α i ≠ 0)
    (he : hammingNorm e ≤ 2)
    (h : y - e ∈ alternantCode (ZMod 2) α α 5) : doubleErrorDecode α y = some e := by
  classical
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [sub_mem_iff] at h
  simp only [doubleErrorDecode, ← h.1, ← h.2]
  clear h
  rw [eq_indicator e]
  change (Finset.univ.filter (e · ≠ 0)).card ≤ 2 at he
  have hα0' : ∀ i ∈ Finset.univ.filter (e · ≠ 0), α i ≠ 0 := by simpa using hα0
  clear hα0
  generalize Finset.univ.filter (e · ≠ 0) = S at he hα0'
  have hsum (k : ℕ) : powerSyndrome α (fun i => if i ∈ S then 1 else 0) k = ∑ i ∈ S, α i ^ k := by
    rw [powerSyndrome_indicator, Finset.filter_univ_mem]
  simp only [hsum]
  obtain hc | hc | hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · simp [Finset.card_eq_zero.mp hc, Pi.zero_def]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    have hi : Finset.univ.filter (· = i) = {i} := by ext; simp
    simp [hα0' i (by simp), hα.eq_iff, locateErrors, hi]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    have hab := hα.ne hij
    have hs : α i + α j ≠ 0 := fun h => hab (CharTwo.add_eq_zero.mp h)
    have h3 : (α i + α j) ^ 3 ≠ α i ^ 3 + α j ^ 3 := fun h =>
      mul_ne_zero (mul_ne_zero (hα0' i (by simp)) (hα0' j (by simp))) hs <| by
        linear_combination h - (α i ^ 2 * α j + α i * α j ^ 2) * CharTwo.two_eq_zero (R := E)
    simp only [Finset.sum_pair hij, pow_one, hs, h3, false_and, ite_false, ne_eq,
      not_false_eq_true, ite_true, sq_add_mul_add_eq_zero_iff_of_cubes hab, hα.eq_iff]
    refine locateErrors_eq_some_iff.mpr ⟨?_, by simp⟩
    rw [show Finset.univ.filter (fun k => k = i ∨ k = j) = {i, j} by ext; simp, hc]

/-- **Exact specification of the decoder** [Roth2006], Figure 3.1. For distinct nonzero locators
the output is `e` exactly when `e` has weight at most two and `y - e` is a codeword. -/
theorem doubleErrorDecode_eq_some_iff (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) :
    doubleErrorDecode α y = some e ↔
      hammingNorm e ≤ 2 ∧ y - e ∈ alternantCode (ZMod 2) α α 5 :=
  ⟨sound hα, fun h => complete hα (fun i _ => hα0 i) h.1 h.2⟩

/-- The decoder finds every pattern of at most two errors [Roth2006], Section 3.8. -/
theorem doubleErrorDecode_add (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0)
    {c : ι → ZMod 2} (hc : c ∈ alternantCode (ZMod 2) α α 5) (he : hammingNorm e ≤ 2) :
    doubleErrorDecode α (c + e) = some e :=
  (doubleErrorDecode_eq_some_iff hα hα0).mpr ⟨he, by rwa [add_sub_cancel_right]⟩

/-- For distinct locators the decoder signals a failure exactly when at least three errors have
occurred, whichever codeword was sent [Roth2006], Figure 3.1, step 5. The source states that a
failure implies three errors. A zero locator is allowed, since the code ignores its symbol. -/
theorem doubleErrorDecode_eq_none_iff (hα : Function.Injective α) :
    doubleErrorDecode α y = none ↔
      ∀ c ∈ alternantCode (ZMod 2) α α 5, 3 ≤ hammingDist y c := by
  classical
  constructor
  · intro h c hc
    by_contra! hd
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub] at hd
    let e' : ι → ZMod 2 := fun i => if α i = 0 then 0 else (y - c) i
    have hs (k : ℕ) (hk : k ≠ 0) : powerSyndrome α e' k = powerSyndrome α (y - c) k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : α i = 0 <;> simp [e', hi, hk]
    have hn : hammingNorm e' ≤ hammingNorm (y - c) := by
      refine Finset.card_le_card fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e']
      split_ifs <;> simp
    have hmem : y - e' ∈ alternantCode (ZMod 2) α α 5 := by
      rw [sub_mem_iff, hs 1 one_ne_zero, hs 3 (by decide), ← sub_mem_iff, sub_sub_cancel]
      exact hc
    have := complete hα (fun i hi h0 => hi (by simp [e', h0])) (by omega) hmem
    simp [h] at this
  · intro h
    rw [Option.eq_none_iff_forall_ne_some]
    intro e he
    obtain ⟨h2, hc⟩ := sound hα he
    have := h _ hc
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub, sub_sub_cancel] at this
    omega

end Cslib.Code
