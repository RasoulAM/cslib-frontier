/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Pi

/-!
# Packing bounds for burst correction

A nonwrapping burst has support in an interval of at most the given width.
A code that corrects width-`t` bursts cannot have two codewords that differ
only within an interval of width `2t`. The Reiger bound follows by puncturing.
The packing bound counts all such errors, including the zero error.

## Main definitions

* `Cslib.Code.IsNonwrappingBurst` is the support condition for the error.
* `Cslib.Code.CorrectsNonwrappingBursts` is the corresponding guarantee for a decoder.

## Main results

* `Cslib.Code.CorrectsNonwrappingBursts.two_mul_le_sub` gives burst separation.
* `Cslib.Code.CorrectsNonwrappingBursts.reiger` gives the linear Reiger bound.
* `Cslib.Code.CorrectsNonwrappingBursts.card_le_pow_sub` gives the nonlinear Reiger bound.
* `Cslib.Code.natCard_nonwrappingBurst` counts the possible bursts.
* `Cslib.Code.CorrectsNonwrappingBursts.burst_packing` gives the linear packing bound.
* `Cslib.Code.CorrectsNonwrappingBursts.burst_packing_card` gives the nonlinear packing bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 4.12, p. 122][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

/-- An error is a nonwrapping burst of width at most `t` when each nonzero
coordinate lies in one interval `[s,s+t)`. The interval may extend beyond the
right endpoint of the word. This also includes the zero error. -/
@[expose] def IsNonwrappingBurst {n : ℕ} {A : Type*} [Zero A]
    (t : ℕ) (e : Fin n → A) : Prop :=
  ∃ s : ℕ, ∀ i : Fin n, i.val ∉ Set.Ico s (s + t) → e i = 0

/-- A decoder corrects every nonwrapping burst of width at most `t` on `C`,
including the case where the transmitted word has no errors. -/
@[expose] def CorrectsNonwrappingBursts {n : ℕ} {A : Type*} [AddZeroClass A]
    (C : Set (Fin n → A)) (t : ℕ) (D : (Fin n → A) → (Fin n → A)) : Prop :=
  ∀ c ∈ C, ∀ e, IsNonwrappingBurst t e → D (c + e) = c

section Count

variable {F : Type*} [Zero F] {n t : ℕ}

private def tailError (v : Fin t → F) (j : Fin n) : F :=
  if h : n - t ≤ j.val then v ⟨j.val - (n - t), by omega⟩ else 0

private def earlyError (i : Fin (n - t)) (a : F) (v : Fin (t - 1) → F)
    (j : Fin n) : F :=
  if j.val = i.val then a
  else if h : i.val < j.val ∧ j.val < i.val + t then
    v ⟨j.val - (i.val + 1), by omega⟩
  else 0

private theorem tailError_zero (v : Fin t → F) {j : Fin n} (h : j.val < n - t) :
    tailError v j = 0 := dite_eq_right (Nat.not_le_of_lt h)

private theorem tailError_read (ht : t ≤ n) (v : Fin t → F) (k : Fin t) :
    tailError v (⟨n - t + k.val, by omega⟩ : Fin n) = v k := by
  rw [tailError, dite_eq_left (by dsimp; omega)]
  congr 1
  apply Fin.ext
  simp

private theorem earlyError_first (i : Fin (n - t)) (a : F) (v : Fin (t - 1) → F) :
    earlyError i a v (⟨i.val, by omega⟩ : Fin n) = a := by
  simp [earlyError]

private theorem earlyError_read (i : Fin (n - t)) (a : F) (v : Fin (t - 1) → F)
    (k : Fin (t - 1)) :
    earlyError i a v (⟨i.val + 1 + k.val, by omega⟩ : Fin n) = v k := by
  rw [earlyError, ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
  congr 1
  apply Fin.ext
  simp

private theorem earlyError_zero (i : Fin (n - t)) (a : F) (v : Fin (t - 1) → F)
    {j : Fin n} (h : j.val < i.val ∨ i.val + t ≤ j.val) (ht : 0 < t) :
    earlyError i a v j = 0 := by
  rw [earlyError, ite_eq_right (by omega), dite_eq_right (by omega)]

private def encodeBurst (ht : 0 < t) :
    ((Fin t → F) ⊕ (Fin (n - t) × ({a : F // a ≠ 0} × (Fin (t - 1) → F)))) →
      {e : Fin n → F // IsNonwrappingBurst t e}
  | .inl v => ⟨tailError v, n - t, fun j hj =>
      tailError_zero v (by simp only [Set.mem_Ico, not_and] at hj; omega)⟩
  | .inr (i, a, v) => ⟨earlyError i a v, i.val, fun j hj =>
      earlyError_zero i (a : F) v (by simpa only [Set.mem_Ico, not_and_or, not_le, not_lt] using hj)
        ht⟩

private theorem encodeBurst_injective (ht : 0 < t) (htn : t ≤ n) :
    Function.Injective (encodeBurst (F := F) (n := n) ht) := by
  intro x y h
  have hval (k : Fin n) := congrFun (congrArg Subtype.val h) k
  rcases x with u | ⟨i, a, u⟩ <;> rcases y with v | ⟨j, b, v⟩
  · congr 1
    funext k
    simpa only [encodeBurst, tailError_read htn] using hval ⟨n - t + k.val, by omega⟩
  · have hz := hval ⟨j.val, by omega⟩
    change tailError u ⟨j.val, by omega⟩ = earlyError j (b : F) v ⟨j.val, by omega⟩ at hz
    rw [tailError_zero u (by exact j.isLt), earlyError_first] at hz
    exact (b.property hz.symm).elim
  · have hz := hval ⟨i.val, by omega⟩
    change earlyError i (a : F) u ⟨i.val, by omega⟩ = tailError v ⟨i.val, by omega⟩ at hz
    rw [tailError_zero v (by exact i.isLt), earlyError_first] at hz
    exact (a.property hz).elim
  · have hij : i = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz := hval ⟨i.val, by omega⟩
        simp only [encodeBurst, earlyError_first,
          earlyError_zero j (b : F) v (j := ⟨i.val, by omega⟩) (Or.inl hlt) ht] at hz
        exact a.property hz
      · have hz := hval ⟨j.val, by omega⟩
        simp only [encodeBurst, earlyError_first,
          earlyError_zero i (a : F) u (j := ⟨j.val, by omega⟩) (Or.inl hgt) ht] at hz
        exact b.property hz.symm
    subst j
    have hab : a = b := Subtype.ext (by
      simpa only [encodeBurst, earlyError_first] using hval ⟨i.val, by omega⟩)
    subst b
    congr 3
    funext k
    simpa only [encodeBurst, earlyError_read] using hval ⟨i.val + 1 + k.val, by omega⟩

private theorem encodeBurst_surjective (ht : 0 < t) (htn : t ≤ n) :
    Function.Surjective (encodeBurst (F := F) (n := n) ht) := by
  classical
  rintro ⟨e, s, he⟩
  by_cases htail : ∀ j : Fin n, j.val < n - t → e j = 0
  · let v (k : Fin t) := e ⟨n - t + k.val, by omega⟩
    refine ⟨.inl v, Subtype.ext (funext fun j => ?_)⟩
    change tailError v j = e j
    by_cases hj : j.val < n - t
    · rw [tailError_zero v hj, htail j hj]
    · let k : Fin t := ⟨j.val - (n - t), by omega⟩
      have hkj : j = ⟨n - t + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hkj]
      exact tailError_read htn v k
  · push Not at htail
    obtain ⟨j, hj, hj0⟩ := htail
    let S := univ.filter fun k : Fin n => e k ≠ 0
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj0⟩
    let i := S.min' ⟨j, hjS⟩
    have hiS : i ∈ S := min'_mem _ _
    have hii : i.val < n - t := lt_of_le_of_lt (min'_le _ _ hjS) hj
    have hi0 : e i ≠ 0 := (mem_filter.mp hiS).2
    have his : s ≤ i.val := by
      by_contra h
      exact hi0 (he i (fun h' => h h'.1))
    let v (k : Fin (t - 1)) := e ⟨i.val + 1 + k.val, by omega⟩
    refine ⟨.inr (⟨i.val, hii⟩, ⟨e i, hi0⟩, v), Subtype.ext (funext fun k => ?_)⟩
    change earlyError (⟨i.val, hii⟩ : Fin (n - t)) (e i) v k = e k
    rw [earlyError]
    split_ifs with hk hk'
    · exact congrArg e (Fin.ext hk.symm)
    · dsimp only [v]
      congr 1
      apply Fin.ext
      dsimp at hk' ⊢
      omega
    · symm
      by_contra hk0
      have hik : i ≤ k := min'_le S k (mem_filter.mpr ⟨mem_univ _, hk0⟩)
      apply hk0 (he k ?_)
      simp only [Set.mem_Ico, not_and] at ⊢
      change i.val ≤ k.val at hik
      dsimp at hk hk'
      omega

/-- The author-corrected count in Roth 4.12(3). Errors beginning in the last
`t` coordinates give the first summand, including the zero error. Every other
error has `q - 1` choices for its first nonzero symbol and `q^(t-1)` suffixes. -/
theorem natCard_nonwrappingBurst [Fintype F] (ht : 0 < t) (htn : t ≤ n) :
    Nat.card {e : Fin n → F // IsNonwrappingBurst t e} =
      Fintype.card F ^ t + (n - t) * (Fintype.card F - 1) * Fintype.card F ^ (t - 1) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (encodeBurst (F := F) (n := n) ht)
    ⟨encodeBurst_injective ht htn, encodeBurst_surjective ht htn⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique]
  rw [← mul_assoc]

end Count

namespace CorrectsNonwrappingBursts

variable {n t : ℕ} {A : Type*} [AddCommGroup A] {C : Set (Fin n → A)}
  {D : (Fin n → A) → (Fin n → A)}

/-- Agreement outside an interval of width `2t` implies equality of two words
in a code correcting every burst of width at most `t`. -/
theorem eq_of_agrees_outside (hD : CorrectsNonwrappingBursts C t D)
    {x y : Fin n → A} (hx : x ∈ C) (hy : y ∈ C) {s : ℕ}
    (hxy : ∀ i : Fin n, i.val ∉ Set.Ico s (s + 2 * t) → x i = y i) : x = y := by
  let e (i : Fin n) := if i.val < s + t then y i - x i else 0
  let f (i : Fin n) := if i.val < s + t then 0 else x i - y i
  have he : IsNonwrappingBurst t e := by
    refine ⟨s, fun i hi => ?_⟩
    dsimp only [e]
    split_ifs with hi'
    · rw [hxy i (fun h => hi ⟨h.1, hi'⟩), sub_self]
    · rfl
  have hf : IsNonwrappingBurst t f := by
    refine ⟨s + t, fun i hi => ?_⟩
    dsimp only [f]
    split_ifs with hi'
    · rfl
    · rw [hxy i ?_, sub_self]
      simp only [Set.mem_Ico, not_and] at hi ⊢
      omega
  have hobs : x + e = y + f := by
    ext i
    simp only [Pi.add_apply, e, f]
    split_ifs <;> abel
  exact (hD x hx e he).symm.trans ((congrArg D hobs).trans (hD y hy f hf))

/-- A nonzero codeword of a burst-correcting linear code has support span at
least `2t`, measured as the last position minus the first position.
This is Roth 4.12(1). -/
theorem two_mul_le_sub {F : Type*} [Field F] {C : Submodule F (Fin n → F)}
    {D : (Fin n → F) → (Fin n → F)}
    (hD : CorrectsNonwrappingBursts (C : Set (Fin n → F)) t D)
    {x : Fin n → F} (hx : x ∈ C) (h0 : x ≠ 0) {i j : Fin n}
    (hspan : ∀ k : Fin n, x k ≠ 0 → i ≤ k ∧ k ≤ j) :
    2 * t ≤ j.val - i.val := by
  by_contra! h
  apply h0 (hD.eq_of_agrees_outside hx C.zero_mem (s := i.val) (fun k hk => ?_))
  change x k = 0
  by_contra! hn
  obtain ⟨hl, hr⟩ := hspan k hn
  exact hk ⟨hl, by change k.val < i.val + 2 * t; omega⟩

private theorem two_mul_le_length (hD : CorrectsNonwrappingBursts C t D)
    (hC : C.Nontrivial) : 2 * t ≤ n := by
  obtain ⟨x, hx, y, hy, hne⟩ := hC
  by_contra! h
  exact hne (hD.eq_of_agrees_outside hx hy (s := 0)
    fun i hi => (hi ⟨Nat.zero_le _, by have := i.isLt; omega⟩).elim)

/-- The vector of symbols outside the first `2t` positions determines a codeword. -/
theorem injOn_drop (hD : CorrectsNonwrappingBursts C t D) :
    C.InjOn (fun x : Fin n → A => fun i : Fin (n - 2 * t) =>
      x ⟨2 * t + i.val, by omega⟩) := by
  intro x hx y hy hxy
  apply hD.eq_of_agrees_outside hx hy (s := 0)
  intro i hi
  have hi' : 2 * t ≤ i.val := by
    simp only [Set.mem_Ico, Nat.zero_le, zero_add, true_and, not_lt] at hi
    exact hi
  simpa only [Fin.mk.injEq, Nat.add_sub_of_le hi'] using
    congrFun hxy ⟨i.val - 2 * t, by omega⟩

/-- Nonlinear Reiger bound in cardinal form, including Roth's second-printing
remark. Removing the first `2t` coordinates leaves enough words to label the whole code. -/
theorem card_le_pow_sub [Fintype A]
    {B : Finset (Fin n → A)} (hD : CorrectsNonwrappingBursts (B : Set (Fin n → A)) t D) :
    B.card ≤ Fintype.card A ^ (n - 2 * t) := by
  have hcard := Finset.card_le_card_of_injOn _ (t := univ) (fun _ _ => mem_univ _) hD.injOn_drop
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hcard

/-- Linear Reiger bound, Roth 4.12(2) with the second-printing hypothesis
that the code has positive dimension. -/
theorem reiger {F : Type*} [Field F] {C : Submodule F (Fin n → F)}
    {D : (Fin n → F) → (Fin n → F)}
    (hD : CorrectsNonwrappingBursts (C : Set (Fin n → F)) t D)
    (hk : 0 < Module.finrank F C) : 2 * t ≤ n - Module.finrank F C := by
  have ht := hD.two_mul_le_length (Set.nontrivial_coe_sort.mp (Module.nontrivial_of_finrank_pos hk))
  let f : C →ₗ[F] (Fin (n - 2 * t) → F) :=
    (LinearMap.funLeft F F (fun i : Fin (n - 2 * t) =>
      (⟨2 * t + i.val, by omega⟩ : Fin n))).comp C.subtype
  have hf : Function.Injective f :=
    fun x y h => Subtype.ext (hD.injOn_drop x.property y.property h)
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fin_fun] at hd
  omega

/-- Error addition packs all correctable error translates disjointly in the
ambient space, even for a nonlinear code. This is the cardinal form of
Roth 4.12(3) with the author-corrected burst count. -/
theorem burst_packing_card [Fintype A]
    (hD : CorrectsNonwrappingBursts C t D) (hC : C.Nontrivial) (ht : 0 < t) :
    Nat.card C * (Fintype.card A ^ t +
      (n - t) * (Fintype.card A - 1) * Fintype.card A ^ (t - 1)) ≤ Fintype.card A ^ n := by
  let receive : C × {e : Fin n → A // IsNonwrappingBurst t e} → (Fin n → A) :=
    fun u => u.1.val + u.2.val
  have hinj : Function.Injective receive := by
    rintro ⟨⟨c, hc⟩, ⟨e, he⟩⟩ ⟨⟨d, hd⟩, ⟨f, hf⟩⟩ hagree
    have hcod : c = d := (hD c hc e he).symm.trans ((congrArg D hagree).trans (hD d hd f hf))
    subst d
    have herr : e = f := add_left_cancel hagree
    subst f
    rfl
  have hcard := Nat.card_le_card_of_injective receive hinj
  have htn : t ≤ n := by have := hD.two_mul_le_length hC; omega
  rwa [Nat.card_prod, natCard_nonwrappingBurst ht htn,
    Nat.card_eq_fintype_card (α := Fin n → A), Fintype.card_fun, Fintype.card_fin] at hcard

/-- Roth 4.12(3) for linear codes of positive dimension, using the author-corrected
count of nonwrapping bursts. -/
theorem burst_packing {F : Type*} [Field F] [Fintype F]
    {C : Submodule F (Fin n → F)} {D : (Fin n → F) → (Fin n → F)}
    (hD : CorrectsNonwrappingBursts (C : Set (Fin n → F)) t D)
    (hk : 0 < Module.finrank F C) (ht : 0 < t) :
    Fintype.card F ^ t + (n - t) * (Fintype.card F - 1) * Fintype.card F ^ (t - 1) ≤
      Fintype.card F ^ (n - Module.finrank F C) := by
  have hnontrivial := Set.nontrivial_coe_sort.mp (Module.nontrivial_of_finrank_pos hk)
  have h := hD.burst_packing_card hnontrivial ht
  have hdim : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fin_fun] using C.finrank_le
  have hcard : Nat.card C = Fintype.card F ^ Module.finrank F C := by
    let : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  have hpow : Fintype.card F ^ n =
      Fintype.card F ^ Module.finrank F C * Fintype.card F ^ (n - Module.finrank F C) := by
    rw [← pow_add, Nat.add_sub_of_le hdim]
  change Nat.card C * _ ≤ Fintype.card F ^ n at h
  rw [hcard, hpow] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos Fintype.card_pos _)

end CorrectsNonwrappingBursts

private example :
    let C := {c : Fin 3 → ZMod 2 | ∃ a : ZMod 2, c = fun _ => a}
    C.Nontrivial ∧ ∃ D, CorrectsNonwrappingBursts C 1 D := by
  refine ⟨⟨0, ⟨0, rfl⟩, 1, ⟨1, rfl⟩, ?_⟩, ?_⟩
  · exact fun h => zero_ne_one (congrFun h 0)
  let majority (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
    fun _ => if x 0 = x 1 then x 0 else x 2
  refine ⟨majority, ?_⟩
  rintro c ⟨a, rfl⟩ e ⟨s, hs⟩
  ext j
  change (if a + e 0 = a + e 1 then a + e 0 else a + e 2) = a
  have hzero (k : Fin 3) (hk : k.val ≠ s) : e k = 0 :=
    hs k (fun h => hk (Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1))
  by_cases h01 : e 0 = e 1
  · have he : e 0 = 0 := by
      by_cases hs0 : s = 0
      · exact h01.trans (hzero 1 (by simp [hs0]))
      · exact hzero 0 (Ne.symm hs0)
    rw [ite_eq_left (congrArg (a + ·) h01), he, add_zero]
  · have hs2 : s ≠ 2 := by
      intro h
      exact h01 ((hzero 0 (by simp [h])).trans (hzero 1 (by simp [h])).symm)
    rw [ite_eq_right (fun h => h01 (add_left_cancel h)), hzero 2 (Ne.symm hs2), add_zero]

private example : ¬ IsNonwrappingBurst 2 (![1, 0, 1] : Fin 3 → ℤ) := by
  rintro ⟨s, hs⟩
  have h0 : (0 : ℕ) ∈ Set.Ico s (s + 2) := by
    by_contra h
    exact (by decide : (![1, 0, 1] : Fin 3 → ℤ) 0 ≠ 0) (hs 0 h)
  have h2 : (2 : ℕ) ∈ Set.Ico s (s + 2) := by
    by_contra h
    exact (by decide : (![1, 0, 1] : Fin 3 → ℤ) 2 ≠ 0) (hs 2 h)
  simp only [Set.mem_Ico] at h0 h2
  omega

end Cslib.Code
