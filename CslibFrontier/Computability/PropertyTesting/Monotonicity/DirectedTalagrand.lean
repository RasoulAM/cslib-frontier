/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.OneSidedSensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Khot–Minzer–Safra directed Talagrand inequality

This module proves the **directed Talagrand isoperimetric inequality** on the discrete Boolean
hypercube `ι → Bool` for every finite decidable coordinate type `ι`, directly in terms of
`Cslib.BitString.relDistMonotone`, `Cslib.BitString.violatedEdges`, and
`Cslib.BitString.sortAlong` from `CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic`:

  `relDistMonotone f ≤ 320 𝔼_x √(#{i | x ∈ violatedEdges f i})`

(equivalently `(1 / 320) ε(f) ≤ 𝔼_x √(sens⁻_f(x))`, where `x ∈ violatedEdges f i` means
`x i = false ∧ f x = true ∧ f (update x i true) = false`)
[KhotMinzerSafra2018, PallavoorRaskhodnikovaWaingarten2022].

## Proof overview

1. **Hamming contractivity of `sortAlong`** (`BitString.hammingDist_sortAlong_le`): sorting along
   any coordinate `i` never increases the Hamming distance between two Boolean functions. Iterating
   `sortAlong` along a list `L` of coordinates (`sortList L`) preserves monotonicity in already
   sorted directions, is idempotent, and contracts Hamming distance.
2. **In-place coordinate splitting (`splitPair` / `splitList`)**: lifting `f : (ι → Bool) → Bool`
   to `G : (ι ⊕ ι → Bool) → Bool` by splitting each coordinate `i ∈ L` into a monotone coordinate
   `Sum.inl i` and an antitone coordinate `Sum.inr i` satisfies
   `G (Sum.elim x y) = sortList (L.filter (fun k => bne (x k) (y k))) f x` while never increasing
   expected square-root negative sensitivity `𝔼_z √(#{q | z ∈ violatedEdges G q})`.
3. **Antipodal switch disagreement bound**: combining `splitList` with the one-sided undirected
   Talagrand inequality (`expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided`, in
   `OneSidedSensitivity.lean`) bounds the expected relative Hamming distance between
   `sortList (L|_s) f` and `sortList (L|_{!s}) f` (over uniform `s : ι → Bool`) by
   `32 𝔼_x √(#{i | x ∈ violatedEdges f i})`.
4. **Strong dimension induction on average random-order switch distance**: averaging
   `hammingDist f (sortList π f) / 2 ^ n` over all `π : Equiv.Perm (Fin n)` yields an upper bound
   on `relDistMonotone f` that obeys a subcube-restriction recursion with contraction factor
   `1 / √2`, closing at `320 𝔼_x √(#{i | x ∈ violatedEdges f i})` for all `n` (with base case
   `n ≤ 4` from GGLRS directed Poincaré) and transporting to arbitrary `[Fintype ι] [DecidableEq ι]`
   via `Fintype.equivFin ι`.
5. **Bipartite distance characterization**: using the Harris–Kleitman correlation inequality
   (`IsUpperSet.card_inter_le_finset`), for any `f : (ι₁ ⊕ ι₂ → Bool) → Bool` monotone in `ι₁` and
   antitone in `ι₂`, `relDistMonotone f` equals the expected distance to the nearer constant on the
   `ι₂`-fibers (`BitString.relDistMonotone_bipartite_eq`).

## Main results

* `Cslib.BitString.relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges`: the
  Khot–Minzer–Safra directed Talagrand inequality.
* `Cslib.BitString.relDistMonotone_bipartite_eq`: exact distance to monotonicity for bipartite
  monotone–antimonotone functions.

## References

* [S. Khot, D. Minzer, and M. Safra, *On Monotonicity Testing and Boolean Isoperimetric-Type
  Theorems*, SIAM J. Comput. 47(6), 2238–2276, 2018][KhotMinzerSafra2018]
* [R. K. S. Pallavoor, S. Raskhodnikova, and E. Waingarten, *Approximating the Distance to
  Monotonicity of Boolean Functions*][PallavoorRaskhodnikovaWaingarten2022]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

/-! ### Iterated sorting -/

section SortList

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem card_violatedEdges_sortList_le (L : List ι) (j : ι) (h : (ι → Bool) → Bool) :
    #(violatedEdges (sortList L h) j) ≤ #(violatedEdges h j) := by
  induction L generalizing h with
  | nil => simp
  | cons i L ih =>
    rw [sortList_cons]
    exact (ih (sortAlong i h)).trans (card_violatedEdges_sortAlong_le h i j)

private theorem violatedEdges_sortList_eq_empty_of_mem {L : List ι} {j : ι} (hj : j ∈ L)
    (h : (ι → Bool) → Bool) : violatedEdges (sortList L h) j = ∅ := by
  induction L generalizing h with
  | nil => cases hj
  | cons i L ih =>
    rw [sortList_cons]
    rcases List.mem_cons.mp hj with rfl | hjL
    · have hle := card_violatedEdges_sortList_le L j (sortAlong j h)
      rw [violatedEdges_sortAlong_self, card_empty, Nat.le_zero, card_eq_zero] at hle
      exact hle
    · exact ih hjL (sortAlong i h)

private theorem hammingDist_sortList_le (L : List ι) (g₁ g₂ : (ι → Bool) → Bool) :
    hammingDist (sortList L g₁) (sortList L g₂) ≤ hammingDist g₁ g₂ := by
  induction L generalizing g₁ g₂ with
  | nil => simp
  | cons i L ih =>
    rw [sortList_cons, sortList_cons]
    exact (ih _ _).trans (hammingDist_sortAlong_le i g₁ g₂)

private theorem sortAlong_eq_self_of_violatedEdges_empty {i : ι} {g : (ι → Bool) → Bool}
    (h : violatedEdges g i = ∅) : sortAlong i g = g := by
  have hd : hammingDist g (sortAlong i g) = 0 := by
    rw [hammingDist_sortAlong, h, card_empty, mul_zero]
  exact (hammingDist_eq_zero.mp hd).symm

omit [Fintype ι] in
private theorem sortList_idem [Finite ι] (L : List ι) (h : (ι → Bool) → Bool) :
    sortList L (sortList L h) = sortList L h := by
  have := Fintype.ofFinite ι
  suffices ∀ M : List ι, (∀ i ∈ M, violatedEdges (sortList L h) i = ∅) →
      sortList M (sortList L h) = sortList L h from
    this L fun _ hi => violatedEdges_sortList_eq_empty_of_mem hi h
  intro M
  induction M with
  | nil => intro _; exact sortList_nil _
  | cons i M ih =>
    intro hM
    rw [sortList_cons, sortAlong_eq_self_of_violatedEdges_empty (hM i List.mem_cons_self)]
    exact ih fun j hj => hM j (List.mem_cons_of_mem i hj)

end SortList

/-! ### In-place coordinate splitting and antipodal switch disagreement -/

section SplitOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative sensitivity of `f` at `x`: the number of violated upward edges leaving `x`. -/
private abbrev negSensCoords (f : (ι → Bool) → Bool) (x : ι → Bool) : Finset ι :=
  univ.filter fun i => x ∈ violatedEdges f i

private theorem mem_negSensCoords {f : (ι → Bool) → Bool} {x : ι → Bool} {i : ι} :
    i ∈ negSensCoords f x ↔ x i = false ∧ f x = true ∧ f (update x i true) = false := by
  simp only [negSensCoords, mem_filter, mem_univ, true_and, mem_violatedEdges]

private theorem negSensCoords_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : (κ → Bool) → Bool) (x : ι → Bool) :
    #(negSensCoords (fun y => f fun j => y (e.symm j)) x) =
      #(negSensCoords f fun j => x (e.symm j)) := by
  have hmap : (negSensCoords (fun y => f fun j => y (e.symm j)) x).map e.toEmbedding =
      negSensCoords f fun j => x (e.symm j) := by
    ext k
    simp only [mem_map, Equiv.toEmbedding_apply, mem_negSensCoords]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨hxi, hfx, hfl⟩, rfl⟩
      have hupd : (fun j => update x i true (e.symm j)) =
          update (fun j => x (e.symm j)) (e i) true := by
        ext j
        by_cases hje : j = e i
        · subst hje; simp
        · have hne : e.symm j ≠ i := fun h => hje (e.symm_apply_eq.mp h)
          simp [hje, hne]
      rw [hupd] at hfl
      exact ⟨by simpa using hxi, hfx, hfl⟩
    · rintro ⟨hxk, hfx, hfl⟩
      refine ⟨e.symm k, ⟨hxk, hfx, ?_⟩, e.apply_symm_apply k⟩
      have hupd : (fun j => update x (e.symm k) true (e.symm j)) =
          update (fun j => x (e.symm j)) k true := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : e.symm j ≠ e.symm k := e.symm.injective.ne hjk
          simp [hjk, hne]
      rwa [hupd]
  rw [← hmap, card_map]

private def splitFiberPt (i : ι) (z : ι ⊕ ι → Bool) (a b : Bool) : ι ⊕ ι → Bool :=
  update (update z (Sum.inr i) b) (Sum.inl i) a

private def splitPair (i : ι) (H : (ι ⊕ ι → Bool) → Bool) (z : ι ⊕ ι → Bool) : Bool :=
  let h₀ := H (splitFiberPt i z false false)
  let h₁ := H (splitFiberPt i z true false)
  match z (Sum.inl i), z (Sum.inr i) with
  | false, false => h₀
  | true, true => h₁
  | false, true => h₀ && h₁
  | true, false => h₀ || h₁

omit [Fintype ι] in
private theorem splitFiberPt_splitFiberPt (i : ι) (z : ι ⊕ ι → Bool) (a b c d : Bool) :
    splitFiberPt i (splitFiberPt i z a b) c d = splitFiberPt i z c d := by
  ext q
  rcases q with k | k <;> by_cases hk : k = i
  · subst hk; simp [splitFiberPt]
  · simp [splitFiberPt, hk]
  · subst hk; simp [splitFiberPt]
  · simp [splitFiberPt, hk]

omit [Fintype ι] in
private theorem splitFiberPt_update_other (i : ι) {q : ι ⊕ ι} (hq1 : q ≠ Sum.inl i)
    (hq2 : q ≠ Sum.inr i) (z : ι ⊕ ι → Bool) (v a b : Bool) :
    splitFiberPt i (update z q v) a b = update (splitFiberPt i z a b) q v := by
  dsimp [splitFiberPt]
  rw [update_comm hq2, update_comm hq1]

private theorem sqrt_union_add_sqrt_inter_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    √(#(A ∪ B) : ℝ) + √(#(A ∩ B) : ℝ) ≤ √(#A : ℝ) + √(#B : ℝ) := by
  let u : ℝ := (#(A ∪ B) : ℝ)
  let v : ℝ := (#(A ∩ B) : ℝ)
  let a : ℝ := (#A : ℝ)
  let b : ℝ := (#B : ℝ)
  have hsum : u + v = a + b := by dsimp [u, v, a, b]; exact_mod_cast card_union_add_card_inter A B
  have hva : v ≤ a := by dsimp [v, a]; exact_mod_cast card_le_card inter_subset_left
  have hvb : v ≤ b := by dsimp [v, b]; exact_mod_cast card_le_card inter_subset_right
  have hprod : u * v ≤ a * b := by
    have hdiff : a * b - u * v = (a - v) * (b - v) := by
      have hu_eq : u = a + b - v := by linarith
      rw [hu_eq]
      ring
    nlinarith
  have hsqrt_prod : √u * √v ≤ √a * √b := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hprod
  have hsq : (√u + √v) ^ 2 ≤ (√a + √b) ^ 2 := by
    calc (√u + √v) ^ 2 = u + v + 2 * (√u * √v) := by
          rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
      _ ≤ a + b + 2 * (√a * √b) := by linarith
      _ = (√a + √b) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

omit [Fintype ι] in
private theorem splitPair_eval_fiber (i : ι) (H : (ι ⊕ ι → Bool) → Bool) (z : ι ⊕ ι → Bool)
    (a b : Bool) :
    splitPair i H (splitFiberPt i z a b) =
      match a, b with
      | false, false => H (splitFiberPt i z false false)
      | true, true => H (splitFiberPt i z true false)
      | false, true => H (splitFiberPt i z false false) && H (splitFiberPt i z true false)
      | true, false => H (splitFiberPt i z false false) || H (splitFiberPt i z true false) := by
  dsimp [splitPair]
  rw [splitFiberPt_splitFiberPt, splitFiberPt_splitFiberPt]
  have h1 : splitFiberPt i z a b (Sum.inl i) = a := by simp [splitFiberPt]
  have h2 : splitFiberPt i z a b (Sum.inr i) = b := by simp [splitFiberPt, Sum.inr_ne_inl]
  rw [h1, h2]

omit [Fintype ι] in
private theorem splitPair_eval_update_other (i : ι) (H : (ι ⊕ ι → Bool) → Bool)
    (z : ι ⊕ ι → Bool) {q : ι ⊕ ι} (hq1 : q ≠ Sum.inl i) (hq2 : q ≠ Sum.inr i) (a b : Bool) :
    splitPair i H (update (splitFiberPt i z a b) q true) =
      match a, b with
      | false, false => H (update (splitFiberPt i z false false) q true)
      | true, true => H (update (splitFiberPt i z true false) q true)
      | false, true =>
          H (update (splitFiberPt i z false false) q true) &&
            H (update (splitFiberPt i z true false) q true)
      | true, false =>
          H (update (splitFiberPt i z false false) q true) ||
            H (update (splitFiberPt i z true false) q true) := by
  rw [← splitFiberPt_update_other i hq1 hq2, splitPair_eval_fiber,
    splitFiberPt_update_other i hq1 hq2, splitFiberPt_update_other i hq1 hq2]

private theorem inl_notMem_negSensCoords_splitPair (i : ι) (H : (ι ⊕ ι → Bool) → Bool)
    (z : ι ⊕ ι → Bool) (a b : Bool) :
    Sum.inl i ∉ negSensCoords (splitPair i H) (splitFiberPt i z a b) := by
  rw [mem_negSensCoords]
  cases a
  · have hzinl : splitFiberPt i z false b (Sum.inl i) = false := by simp [splitFiberPt]
    have hupd : update (splitFiberPt i z false b) (Sum.inl i) true = splitFiberPt i z true b := by
      simp [splitFiberPt]
    rw [hzinl, hupd, splitPair_eval_fiber, splitPair_eval_fiber]
    cases b <;> cases H (splitFiberPt i z false false) <;> cases H (splitFiberPt i z true false) <;>
      decide
  · simp [splitFiberPt]

private theorem inr_mem_negSensCoords_splitPair_iff (i : ι) (H : (ι ⊕ ι → Bool) → Bool)
    (z : ι ⊕ ι → Bool) (a b : Bool) :
    Sum.inr i ∈ negSensCoords (splitPair i H) (splitFiberPt i z a b) ↔
      b = false ∧ H (splitFiberPt i z false false) = true ∧
        H (splitFiberPt i z true false) = false := by
  rw [mem_negSensCoords]
  cases b
  · have hupd : update (splitFiberPt i z a false) (Sum.inr i) true = splitFiberPt i z a true := by
      ext r
      by_cases hr : r = Sum.inr i
      · subst hr; simp [splitFiberPt, Sum.inr_ne_inl]
      · by_cases hr1 : r = Sum.inl i
        · subst hr1; simp [splitFiberPt, hr]
        · simp [splitFiberPt, hr, hr1]
    have hzinr : splitFiberPt i z a false (Sum.inr i) = false := by
      simp [splitFiberPt, Sum.inr_ne_inl]
    rw [hzinr, hupd, splitPair_eval_fiber, splitPair_eval_fiber]
    cases a <;> cases H (splitFiberPt i z false false) <;> cases H (splitFiberPt i z true false) <;>
      decide
  · have hzinr : splitFiberPt i z a true (Sum.inr i) = true := by
      simp [splitFiberPt, Sum.inr_ne_inl]
    simp [hzinr]

/-- Negative sensitivity coordinates of `H` at `splitFiberPt i z a false` outside
`{inl i, inr i}`. -/
private def fiberOtherNegSens (i : ι) (H : (ι ⊕ ι → Bool) → Bool) (z : ι ⊕ ι → Bool)
    (a : Bool) : Finset (ι ⊕ ι) :=
  univ.filter fun q =>
    q ≠ Sum.inl i ∧ q ≠ Sum.inr i ∧ z q = false ∧
      H (splitFiberPt i z a false) = true ∧
      H (update (splitFiberPt i z a false) q true) = false

/-- Fiberwise negative sensitivity of `H` when `H` does not depend on `Sum.inr i`. -/
private theorem negSensCoords_H_fiber (i : ι) {H : (ι ⊕ ι → Bool) → Bool}
    (hindep : ∀ (z : ι ⊕ ι → Bool) (b : Bool), H (update z (Sum.inr i) b) = H z)
    (z : ι ⊕ ι → Bool) (b : Bool) :
    #(negSensCoords H (splitFiberPt i z true b)) = #(fiberOtherNegSens i H z true) ∧
      #(negSensCoords H (splitFiberPt i z false b)) =
        #(fiberOtherNegSens i H z false) +
          if H (splitFiberPt i z false false) = true ∧
            H (splitFiberPt i z true false) = false then 1 else 0 := by
  have hval (a c : Bool) : H (splitFiberPt i z a c) = H (splitFiberPt i z a false) := by
    dsimp [splitFiberPt]
    rw [update_comm Sum.inr_ne_inl, hindep, update_comm Sum.inr_ne_inl, hindep]
  have hupd_other {q : ι ⊕ ι} (hq1 : q ≠ Sum.inl i) (hq2 : q ≠ Sum.inr i) (a c : Bool) :
      H (update (splitFiberPt i z a c) q true) = H (update (splitFiberPt i z a false) q true) := by
    rw [← splitFiberPt_update_other i hq1 hq2, ← splitFiberPt_update_other i hq1 hq2]
    dsimp [splitFiberPt]
    rw [update_comm Sum.inr_ne_inl, hindep, update_comm Sum.inr_ne_inl, hindep]
  constructor
  · congr 1
    ext q
    rw [mem_negSensCoords]
    simp only [fiberOtherNegSens, mem_filter, mem_univ, true_and]
    by_cases hq1 : q = Sum.inl i
    · subst hq1; simp [splitFiberPt]
    · by_cases hq2 : q = Sum.inr i
      · subst hq2; simp [hindep]
      · have hzq : splitFiberPt i z true b q = z q := by simp [splitFiberPt, hq1, hq2]
        rw [hzq, hval true b, hupd_other hq1 hq2 true b]
        tauto
  · have hset : negSensCoords H (splitFiberPt i z false b) =
        if H (splitFiberPt i z false false) = true ∧ H (splitFiberPt i z true false) = false
        then insert (Sum.inl i) (fiberOtherNegSens i H z false)
        else fiberOtherNegSens i H z false := by
      ext q
      rw [mem_negSensCoords]
      by_cases hq1 : q = Sum.inl i
      · subst hq1
        have hupd : update (splitFiberPt i z false b) (Sum.inl i) true =
            splitFiberPt i z true b := by simp [splitFiberPt]
        have hnA : Sum.inl i ∉ fiberOtherNegSens i H z false := by simp [fiberOtherNegSens]
        rw [show splitFiberPt i z false b (Sum.inl i) = false by simp [splitFiberPt],
          hupd, hval false b, hval true b]
        split_ifs with hc <;> simp [hc, hnA]
      · by_cases hq2 : q = Sum.inr i
        · subst hq2
          have hnA : Sum.inr i ∉ fiberOtherNegSens i H z false := by simp [fiberOtherNegSens]
          rw [hindep]
          split_ifs <;> simp [hq1, hnA]
        · have hzq : splitFiberPt i z false b q = z q := by simp [splitFiberPt, hq1, hq2]
          rw [hzq, hval false b, hupd_other hq1 hq2 false b]
          split_ifs with hc <;> simp [mem_insert, fiberOtherNegSens, hq1, hq2]
    rw [hset]
    split_ifs with hc
    · rw [card_insert_of_notMem (by simp [fiberOtherNegSens]), add_comm]
    · simp

/-- Fiberwise four-point inequality: `splitPair i H` never increases the fiber sum of
`√(#(negSensCoords ·))`. -/
private theorem splitPair_fiber_sum_le (i : ι) {H : (ι ⊕ ι → Bool) → Bool}
    (hindep : ∀ (z : ι ⊕ ι → Bool) (b : Bool), H (update z (Sum.inr i) b) = H z)
    (z : ι ⊕ ι → Bool) :
    √(#(negSensCoords (splitPair i H) (splitFiberPt i z false false)) : ℝ) +
      √(#(negSensCoords (splitPair i H) (splitFiberPt i z true false)) : ℝ) +
      (√(#(negSensCoords (splitPair i H) (splitFiberPt i z false true)) : ℝ) +
        √(#(negSensCoords (splitPair i H) (splitFiberPt i z true true)) : ℝ)) ≤
    √(#(negSensCoords H (splitFiberPt i z false false)) : ℝ) +
      √(#(negSensCoords H (splitFiberPt i z true false)) : ℝ) +
      (√(#(negSensCoords H (splitFiberPt i z false true)) : ℝ) +
        √(#(negSensCoords H (splitFiberPt i z true true)) : ℝ)) := by
  let A : Finset (ι ⊕ ι) := fiberOtherNegSens i H z false
  let B : Finset (ι ⊕ ι) := fiberOtherNegSens i H z true
  have hHf := negSensCoords_H_fiber i hindep z false
  have hHt := negSensCoords_H_fiber i hindep z true
  rw [hHf.1, hHf.2, hHt.1, hHt.2]
  have hzero_of (a b : Bool) (hfl : splitPair i H (splitFiberPt i z a b) = false) :
      #(negSensCoords (splitPair i H) (splitFiberPt i z a b)) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro q hq
    rw [mem_negSensCoords, hfl] at hq
    exact Bool.false_ne_true hq.2.1
  have hcard_le (a b : Bool) (T : Finset (ι ⊕ ι))
      (hnr : Sum.inr i ∉ negSensCoords (splitPair i H) (splitFiberPt i z a b))
      (hsub : ∀ q, q ≠ Sum.inl i → q ≠ Sum.inr i → z q = false →
        splitPair i H (update (splitFiberPt i z a b) q true) = false → q ∈ T) :
      #(negSensCoords (splitPair i H) (splitFiberPt i z a b)) ≤ #T := by
    refine card_le_card fun q hq => ?_
    have hq1 : q ≠ Sum.inl i := fun h => inl_notMem_negSensCoords_splitPair i H z a b (h ▸ hq)
    have hq2 : q ≠ Sum.inr i := fun h => hnr (h ▸ hq)
    rw [mem_negSensCoords] at hq
    exact hsub q hq1 hq2 (by simpa [splitFiberPt, hq1, hq2] using hq.1) hq.2.2
  cases hh₀ : H (splitFiberPt i z false false) <;> cases hh₁ : H (splitFiberPt i z true false)
  · have hzero (a b : Bool) :=
      hzero_of a b (by rw [splitPair_eval_fiber]; cases a <;> cases b <;> simp [hh₀, hh₁])
    simp only [hzero, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, Nat.cast_zero,
      Real.sqrt_zero]
    linarith [Real.sqrt_nonneg (#A : ℝ), Real.sqrt_nonneg (#B : ℝ)]
  · have hzero_f (b : Bool) :=
      hzero_of false b (by rw [splitPair_eval_fiber]; cases b <;> simp [hh₀])
    have hle_t (b : Bool) : #(negSensCoords (splitPair i H) (splitFiberPt i z true b)) ≤ #B :=
      hcard_le true b B (by rw [inr_mem_negSensCoords_splitPair_iff]; simp [hh₀])
        fun q hq1 hq2 hzq hfl => by
          rw [splitPair_eval_update_other i H z hq1 hq2 true b] at hfl
          refine mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, hh₁, ?_⟩
          cases b
          · exact (Bool.or_eq_false_iff.mp hfl).2
          · exact hfl
    simp only [hzero_f, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, Nat.cast_zero,
      Real.sqrt_zero]
    linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_t false)),
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_t true)), Real.sqrt_nonneg (#A : ℝ)]
  · have hzero_t (a : Bool) :=
      hzero_of a true (by rw [splitPair_eval_fiber]; cases a <;> simp [hh₁])
    have hle_f (a : Bool) :
        #(negSensCoords (splitPair i H) (splitFiberPt i z a false)) ≤ #A + 1 := by
      refine (card_le_card (t := insert (Sum.inr i) A) fun q hq => ?_).trans (card_insert_le _ _)
      have hq1 : q ≠ Sum.inl i := fun h =>
        inl_notMem_negSensCoords_splitPair i H z a false (h ▸ hq)
      by_cases hq2 : q = Sum.inr i
      · exact mem_insert.mpr (Or.inl hq2)
      · rw [mem_negSensCoords] at hq
        have hfl := hq.2.2
        rw [splitPair_eval_update_other i H z hq1 hq2 a false] at hfl
        refine mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_univ q, hq1, hq2, by simpa [splitFiberPt, hq1, hq2] using hq.1, hh₀, ?_⟩))
        cases a
        · exact hfl
        · exact (Bool.or_eq_false_iff.mp hfl).1
    simp only [hzero_t, true_and, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero]
    linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_f false)),
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_f true)), Real.sqrt_nonneg (#B : ℝ)]
  · have hnr (a b : Bool) : Sum.inr i ∉ negSensCoords (splitPair i H) (splitFiberPt i z a b) := by
      rw [inr_mem_negSensCoords_splitPair_iff]; simp [hh₁]
    have h_diag (a : Bool) (ha : H (splitFiberPt i z a false) = true) :
        #(negSensCoords (splitPair i H) (splitFiberPt i z a a)) ≤
          #(fiberOtherNegSens i H z a) :=
      hcard_le a a _ (hnr a a) fun q hq1 hq2 hzq hfl => by
        rw [splitPair_eval_update_other i H z hq1 hq2 a a] at hfl
        have hfl' : H (update (splitFiberPt i z a false) q true) = false := by
          cases a <;> simpa using hfl
        exact mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, ha, hfl'⟩
    have h_ff := h_diag false hh₀
    have h_tt := h_diag true hh₁
    have h_ft : #(negSensCoords (splitPair i H) (splitFiberPt i z false true)) ≤ #(A ∪ B) :=
      hcard_le false true (A ∪ B) (hnr false true) fun q hq1 hq2 hzq hfl => by
        rw [splitPair_eval_update_other i H z hq1 hq2 false true, Bool.and_eq_false_iff] at hfl
        rcases hfl with h0' | h1'
        · exact mem_union_left B (mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, hh₀, h0'⟩)
        · exact mem_union_right A (mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, hh₁, h1'⟩)
    have h_tf : #(negSensCoords (splitPair i H) (splitFiberPt i z true false)) ≤ #(A ∩ B) :=
      hcard_le true false (A ∩ B) (hnr true false) fun q hq1 hq2 hzq hfl => by
        rw [splitPair_eval_update_other i H z hq1 hq2 true false, Bool.or_eq_false_iff] at hfl
        exact mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, hh₀, hfl.1⟩,
           mem_filter.mpr ⟨mem_univ q, hq1, hq2, hzq, hh₁, hfl.2⟩⟩
    simp only [Bool.true_eq_false, and_false, ↓reduceIte, add_zero]
    linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr h_ff), Real.sqrt_le_sqrt (Nat.cast_le.mpr h_tt),
      Real.sqrt_le_sqrt (Nat.cast_le.mpr h_ft), Real.sqrt_le_sqrt (Nat.cast_le.mpr h_tf),
      sqrt_union_add_sqrt_inter_le A B]

private theorem expect_sqrt_negSens_splitPair_le (i : ι) {H : (ι ⊕ ι → Bool) → Bool}
    (hindep : ∀ (z : ι ⊕ ι → Bool) (b : Bool), H (update z (Sum.inr i) b) = H z) :
    (𝔼 z, √(#(negSensCoords (splitPair i H) z) : ℝ)) ≤ 𝔼 z, √(#(negSensCoords H z) : ℝ) := by
  have hsum (G : (ι ⊕ ι → Bool) → Bool) :
      4 * ∑ z : ι ⊕ ι → Bool, √(#(negSensCoords G z) : ℝ) =
        ∑ z : ι ⊕ ι → Bool,
          (√(#(negSensCoords G (splitFiberPt i z false false)) : ℝ) +
            √(#(negSensCoords G (splitFiberPt i z true false)) : ℝ) +
            (√(#(negSensCoords G (splitFiberPt i z false true)) : ℝ) +
              √(#(negSensCoords G (splitFiberPt i z true true)) : ℝ))) := by
    have h1 := sum_update_false_add_update_true (Sum.inl i)
      (fun z => √(#(negSensCoords G z) : ℝ))
    have h2 := sum_update_false_add_update_true (Sum.inr i)
      (fun z => √(#(negSensCoords G (update z (Sum.inl i) false)) : ℝ) +
        √(#(negSensCoords G (update z (Sum.inl i) true)) : ℝ))
    have hpt (z : ι ⊕ ι → Bool) (a b : Bool) :
        update (update z (Sum.inr i) b) (Sum.inl i) a = splitFiberPt i z a b := rfl
    simp_rw [hpt] at h2
    linarith
  have hle : ∑ z : ι ⊕ ι → Bool, √(#(negSensCoords (splitPair i H) z) : ℝ) ≤
      ∑ z : ι ⊕ ι → Bool, √(#(negSensCoords H z) : ℝ) := by
    have h4 : 4 * ∑ z : ι ⊕ ι → Bool, √(#(negSensCoords (splitPair i H) z) : ℝ) ≤
        4 * ∑ z : ι ⊕ ι → Bool, √(#(negSensCoords H z) : ℝ) := by
      rw [hsum, hsum]
      exact sum_le_sum fun z _ => splitPair_fiber_sum_le i hindep z
    linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Iterated in-place coordinate splitting along a list `L`. -/
private def splitList (L : List ι) (f : (ι → Bool) → Bool) : (ι ⊕ ι → Bool) → Bool :=
  L.foldl (fun H i => splitPair i H) (fun z => f fun k => z (Sum.inl k))

omit [Fintype ι] in
private theorem splitList_indep {L : List ι} (f : (ι → Bool) → Bool) {k : ι} (hk : k ∉ L)
    (z : ι ⊕ ι → Bool) (b : Bool) :
    splitList L f (update z (Sum.inr k) b) = splitList L f z := by
  induction L using List.reverseRecOn generalizing z with
  | nil => rfl
  | append_singleton L i ih =>
    have hki : k ≠ i := fun heq => hk (by simp [heq])
    have hkL : k ∉ L := fun hm => hk (List.mem_append_left [i] hm)
    have hstep : splitList (L ++ [i]) f = splitPair i (splitList L f) := by simp [splitList]
    rw [hstep]
    dsimp [splitPair]
    rw [splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hki),
      splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hki),
      ih hkL, ih hkL]
    have h1 : update z (Sum.inr k) b (Sum.inl i) = z (Sum.inl i) := by simp
    have h2 : update z (Sum.inr k) b (Sum.inr i) = z (Sum.inr i) := by simp [hki.symm]
    rw [h1, h2]

omit [Fintype ι] in
private theorem splitList_mono_anti {L : List ι} (hnd : L.Nodup) (f : (ι → Bool) → Bool)
    {j : ι} (hj : j ∈ L) (z : ι ⊕ ι → Bool) :
    splitList L f (update z (Sum.inl j) false) ≤ splitList L f (update z (Sum.inl j) true) ∧
      splitList L f (update z (Sum.inr j) true) ≤ splitList L f (update z (Sum.inr j) false) := by
  induction L using List.reverseRecOn generalizing z with
  | nil => cases hj
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hi_not : i ∉ L := fun hm => hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    have hstep : splitList (L ++ [i]) f = splitPair i (splitList L f) := by simp [splitList]
    rw [hstep]
    rcases List.mem_append.mp hj with hjL | hji
    · have hji_ne : j ≠ i := fun heq => hi_not (heq ▸ hjL)
      have hand {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : (a₁ && b₁) ≤ (a₂ && b₂) := by
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
      have hor {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : (a₁ || b₁) ≤ (a₂ || b₂) := by
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
      constructor
      · dsimp [splitPair]
        simp only [splitFiberPt_update_other i (Sum.inl_injective.ne hji_ne) Sum.inl_ne_inr,
          update_of_ne (Sum.inl_injective.ne hji_ne.symm), update_of_ne Sum.inr_ne_inl]
        have h0 := (ih hnd.1 hjL (splitFiberPt i z false false)).1
        have h1 := (ih hnd.1 hjL (splitFiberPt i z true false)).1
        cases z (Sum.inl i) <;> cases z (Sum.inr i)
        · exact h0
        · exact hand h0 h1
        · exact hor h0 h1
        · exact h1
      · dsimp [splitPair]
        simp only [splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hji_ne),
          update_of_ne Sum.inl_ne_inr, update_of_ne (Sum.inr_injective.ne hji_ne.symm)]
        have h0 := (ih hnd.1 hjL (splitFiberPt i z false false)).2
        have h1 := (ih hnd.1 hjL (splitFiberPt i z true false)).2
        cases z (Sum.inl i) <;> cases z (Sum.inr i)
        · exact h0
        · exact hand h0 h1
        · exact hor h0 h1
        · exact h1
    · rw [List.mem_singleton] at hji
      subst hji
      have hu_l (a c : Bool) :
          splitFiberPt j (update z (Sum.inl j) a) c false = splitFiberPt j z c false := by
        simp [splitFiberPt, update_comm Sum.inr_ne_inl]
      have hu_r (b c : Bool) :
          splitFiberPt j (update z (Sum.inr j) b) c false = splitFiberPt j z c false := by
        simp [splitFiberPt]
      constructor
      · dsimp [splitPair]
        simp only [hu_l, update_self, update_of_ne Sum.inr_ne_inl]
        cases z (Sum.inr j) <;> cases splitList L f (splitFiberPt j z false false) <;>
          cases splitList L f (splitFiberPt j z true false) <;> decide
      · dsimp [splitPair]
        simp only [hu_r, update_self, update_of_ne Sum.inl_ne_inr]
        cases z (Sum.inl j) <;> cases splitList L f (splitFiberPt j z false false) <;>
          cases splitList L f (splitFiberPt j z true false) <;> decide

omit [Fintype ι] in
private theorem splitList_eval {L : List ι} (hnd : L.Nodup) (f : (ι → Bool) → Bool)
    (x y : ι → Bool) :
    splitList L f (Sum.elim x y) = sortList (L.filter fun k => bne (x k) (y k)) f x := by
  induction L using List.reverseRecOn generalizing x y with
  | nil => simp [splitList]
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hi_not : i ∉ L := fun hm => hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    have hstep : splitList (L ++ [i]) f = splitPair i (splitList L f) := by simp [splitList]
    rw [hstep]
    have hfib (a : Bool) :
        splitFiberPt i (Sum.elim x y) a false = Sum.elim (update x i a) (update y i false) := by
      ext q
      rcases q with r | r <;> by_cases hr : r = i <;>
        simp only [splitFiberPt, update_apply, Sum.elim_inl, Sum.elim_inr,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, hr, ↓reduceIte]
    have hflt (a : Bool) :
        L.filter (fun k => bne (update x i a k) (update y i false k)) =
          L.filter fun k => bne (x k) (y k) :=
      List.filter_congr fun k hk => by
        have hki : k ≠ i := fun heq => hi_not (heq ▸ hk)
        simp [hki]
    dsimp [splitPair]
    rw [hfib false, hfib true, ih hnd.1, ih hnd.1, hflt false, hflt true, List.filter_append,
      List.filter_singleton]
    cases hxi : x i <;> cases hyi : y i
    · have hux : update x i false = x := by rw [← hxi, update_eq_self]
      simp [hux]
    · simp [sortList_append, sortList_cons, sortList_nil, sortAlong_apply, hxi]
    · simp [sortList_append, sortList_cons, sortList_nil, sortAlong_apply, hxi]
    · have hux : update x i true = x := by rw [← hxi, update_eq_self]
      simp [hux]

private theorem expect_sqrt_negSens_splitList_le {L : List ι} (hnd : L.Nodup)
    (f : (ι → Bool) → Bool) :
    (𝔼 z : ι ⊕ ι → Bool, √(#(negSensCoords (splitList L f) z) : ℝ)) ≤
      𝔼 x, √(#(negSensCoords f x) : ℝ) := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [Fintype.expect_sumElim]
    refine expect_le_expect fun x _ => ?_
    have hpt (y : ι → Bool) : #(negSensCoords (splitList [] f) (Sum.elim x y)) =
        #(negSensCoords f x) := by
      have hmap : (negSensCoords f x).map ⟨Sum.inl, Sum.inl_injective⟩ =
          negSensCoords (splitList [] f) (Sum.elim x y) := by
        ext q
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_negSensCoords]
        rcases q with k | k
        · simp only [Sum.inl.injEq, exists_eq_right, Sum.elim_inl, splitList, List.foldl_nil]
          have hupd : (fun j => update (Sum.elim x y) (Sum.inl k) true (Sum.inl j)) =
              update x k true := by
            ext j
            by_cases hj : j = k
            · subst hj; simp
            · simp [hj, Sum.inl_injective.ne hj]
          rw [hupd]
        · simp only [reduceCtorEq, and_false, exists_false, false_iff, splitList, List.foldl_nil]
          have hfx : (fun j => Sum.elim x y (Sum.inl j)) = x := funext fun _ => rfl
          have hupd : (fun j => update (Sum.elim x y) (Sum.inr k) true (Sum.inl j)) = x := by
            ext j
            rw [update_of_ne Sum.inl_ne_inr, Sum.elim_inl]
          rw [hfx, hupd]
          cases f x <;> simp
      rw [← hmap, card_map]
    simp_rw [hpt, Fintype.expect_const]
    exact le_rfl
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hi_not : i ∉ L := fun hm => hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    have hstep : splitList (L ++ [i]) f = splitPair i (splitList L f) := by simp [splitList]
    rw [hstep]
    exact (expect_sqrt_negSens_splitPair_le i (splitList_indep f hi_not)).trans (ih hnd.1)

private theorem relDist_antipodal_le_variance (g : (ι → Bool) → Bool) :
    (𝔼 y, if g y ≠ g (fun i => !y i) then (1 : ℝ) else 0) ≤
      𝔼 y, (signVal (g y) - 𝔼 z, signVal (g z)) ^ 2 := by
  have hle (b : Bool) : (𝔼 y, if g y ≠ g (fun i => !y i) then (1 : ℝ) else 0) ≤
      2 * ((hammingDist g (fun _ => b) : ℝ) / 2 ^ Fintype.card ι) := by
    have h1 : (𝔼 y, if g y ≠ g (fun i => !y i) then (1 : ℝ) else 0) ≤
        𝔼 y, ((if g y ≠ b then (1 : ℝ) else 0) +
          (if g (fun i => !y i) ≠ b then (1 : ℝ) else 0)) :=
      expect_le_expect fun y _ => by cases g y <;> cases g (fun i => !y i) <;> cases b <;> norm_num
    refine h1.trans_eq ?_
    rw [expect_add_distrib, Fintype.expect_comp_not (fun y => if g y ≠ b then (1 : ℝ) else 0),
      hammingDist_div_two_pow_eq_expect]
    ring
  exact (le_min (hle false) (hle true)).trans
    ((mul_min_of_nonneg _ _ zero_le_two).symm.trans_le
      (two_mul_min_le_expect_sub_expect_sq_signVal g))

private theorem negSensCoords_splitList_eq_oneSided {L : List ι} (hnd : L.Nodup)
    (hmem : ∀ i : ι, i ∈ L) (f : (ι → Bool) → Bool) (x y : ι → Bool) :
    #(negSensCoords (splitList L f) (Sum.elim x y)) =
      #{i : ι | splitList L f (Sum.elim x y) = true ∧
        splitList L f (Sum.elim x (update y i (!y i))) = false} := by
  let G : (ι ⊕ ι → Bool) → Bool := splitList L f
  have hmap : ({i : ι | G (Sum.elim x y) = true ∧
        G (Sum.elim x (update y i (!y i))) = false} : Finset ι).map ⟨Sum.inr, Sum.inr_injective⟩ =
      negSensCoords G (Sum.elim x y) := by
    ext q
    rw [mem_negSensCoords]
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and]
    rcases q with i | i
    · simp only [reduceCtorEq, and_false, exists_false, false_iff]
      rintro ⟨hxi, hGt, hGf⟩
      have h1 : update (Sum.elim x y) (Sum.inl i) false = Sum.elim x y :=
        update_eq_self_iff.mpr hxi.symm
      have hle := (splitList_mono_anti hnd f (hmem i) (Sum.elim x y)).1
      dsimp only [G] at hGt hGf
      rw [h1, hGt, hGf] at hle
      exact (by decide : ¬ (true ≤ false)) hle
    · simp only [Sum.inr.injEq, exists_eq_right, Sum.elim_inr]
      have hupd (b : Bool) :
          update (Sum.elim x y) (Sum.inr i) b = Sum.elim x (update y i b) := by
        ext r
        rcases r with k | k
        · simp
        · by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Sum.inr_injective.ne hk]
      refine ⟨fun ⟨hGt, hGf⟩ => ?_, fun ⟨hyi, hGt, hGf⟩ => ⟨hGt, ?_⟩⟩
      · have hyi : y i = false := by
          by_contra hyf
          have hyt : y i = true := Bool.eq_true_of_ne_false hyf
          have h1 : update (Sum.elim x y) (Sum.inr i) true = Sum.elim x y :=
            update_eq_self_iff.mpr hyt.symm
          have h2 : update (Sum.elim x y) (Sum.inr i) false = Sum.elim x (update y i (!y i)) := by
            rw [hupd, hyt, Bool.not_true]
          have hle := (splitList_mono_anti hnd f (hmem i) (Sum.elim x y)).2
          dsimp only [G] at hGt hGf
          rw [h1, h2, hGt, hGf] at hle
          exact (by decide : ¬ (true ≤ false)) hle
        refine ⟨hyi, hGt, ?_⟩
        rw [hupd]
        rwa [hyi, Bool.not_false] at hGf
      · rw [← hupd]
        rwa [hyi, Bool.not_false]
  rw [← hmap, card_map]

/-- Khot–Minzer–Safra antipodal switch-list disagreement bound. -/
private theorem expect_relDist_sortList_antipodal_le {L : List ι} (hnd : L.Nodup)
    (hmem : ∀ i : ι, i ∈ L) (f : (ι → Bool) → Bool) :
    (𝔼 s : ι → Bool,
      (hammingDist (sortList (L.filter fun i => s i) f)
        (sortList (L.filter fun i => !s i) f) : ℝ) / 2 ^ Fintype.card ι) ≤
      32 * 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
  let G : (ι ⊕ ι → Bool) → Bool := splitList L f
  have hlhs :
      (𝔼 s : ι → Bool,
        (hammingDist (sortList (L.filter fun i => s i) f)
          (sortList (L.filter fun i => !s i) f) : ℝ) / 2 ^ Fintype.card ι) =
      𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
        if G (Sum.elim x y) ≠ G (Sum.elim x (fun i => !y i)) then (1 : ℝ) else 0 := by
    simp_rw [hammingDist_div_two_pow_eq_expect]
    rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    let eqv : (ι → Bool) ≃ (ι → Bool) :=
      ⟨fun y i => bne (x i) (y i), fun s i => bne (x i) (s i),
        fun y => funext fun i => by dsimp; cases x i <;> cases y i <;> rfl,
        fun s => funext fun i => by dsimp; cases x i <;> cases s i <;> rfl⟩
    rw [← Fintype.expect_equiv eqv _ _ fun _ => rfl]
    refine expect_congr rfl fun y _ => ?_
    have he1 : sortList (L.filter fun i => eqv y i) f x = G (Sum.elim x y) :=
      (splitList_eval hnd f x y).symm
    have he2 : sortList (L.filter fun i => !eqv y i) f x = G (Sum.elim x fun i => !y i) := by
      have hfn : (fun i => !eqv y i) = fun i => bne (x i) (!y i) :=
        funext fun i => by dsimp [eqv]; cases x i <;> cases y i <;> rfl
      rw [hfn]
      exact (splitList_eval hnd f x fun i => !y i).symm
    rw [he1, he2]
  rw [hlhs]
  calc (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
        if G (Sum.elim x y) ≠ G (Sum.elim x fun i => !y i) then (1 : ℝ) else 0)
      ≤ 𝔼 x : ι → Bool,
          𝔼 y : ι → Bool, (signVal (G (Sum.elim x y)) - 𝔼 z, signVal (G (Sum.elim x z))) ^ 2 :=
        expect_le_expect fun x _ => relDist_antipodal_le_variance fun y => G (Sum.elim x y)
    _ ≤ 𝔼 x : ι → Bool, 32 * 𝔼 y : ι → Bool,
          √(#{i : ι | G (Sum.elim x y) = true ∧
            G (Sum.elim x (update y i (!y i))) = false} : ℝ) :=
        expect_le_expect fun x _ =>
          expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided
            fun y => G (Sum.elim x y)
    _ = 32 * 𝔼 z : ι ⊕ ι → Bool, √(#(negSensCoords G z) : ℝ) := by
        rw [← mul_expect, Fintype.expect_sumElim]
        congr 1
        exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
          rw [negSensCoords_splitList_eq_oneSided hnd hmem f x y]
    _ ≤ 32 * 𝔼 x, √(#(negSensCoords f x) : ℝ) :=
        mul_le_mul_of_nonneg_left (expect_sqrt_negSens_splitList_le hnd f) (by norm_num)

end SplitOperator

/-! ### Average random-order switch distance and strong dimension induction -/

section StrongInduction

private noncomputable def avgSwitchDist {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (∑ π : Equiv.Perm (Fin n),
    (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n) /
    (Nat.factorial n : ℝ)

private theorem avgSwitchDist_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ avgSwitchDist f :=
  div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)

private theorem card_perm_fin (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

private theorem relDistMonotone_le_avgSwitchDist {n : ℕ} (f : (Fin n → Bool) → Bool) :
    relDistMonotone f ≤ avgSwitchDist f := by
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hterm (π : Equiv.Perm (Fin n)) :
      relDistMonotone f ≤
        (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n := by
    have hmono : Monotone (sortList ((List.finRange n).map π) f) :=
      monotone_iff_forall_violatedEdges_eq_empty.mpr fun i =>
        violatedEdges_sortList_eq_empty_of_mem
          (List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, π.apply_symm_apply i⟩) f
    simpa only [Fintype.card_fin] using le_relDistMonotone_iff.mp le_rfl _ hmono
  rw [avgSwitchDist, le_div_iff₀ hfac]
  calc relDistMonotone f * (Nat.factorial n : ℝ)
      = ∑ _ : Equiv.Perm (Fin n), relDistMonotone f := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin, mul_comm]
    _ ≤ ∑ π : Equiv.Perm (Fin n),
          (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n :=
        sum_le_sum fun π _ => hterm π

private theorem hammingDist_sortList_le_sum_violated {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (f : (Fin n → Bool) → Bool) :
    hammingDist f (sortList L f) ≤ 2 * ∑ i ∈ L.toFinset, #(violatedEdges f i) := by
  induction L using List.reverseRecOn with
  | nil => simp [sortList_nil]
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hi_not : i ∉ L.toFinset := by
      rw [List.mem_toFinset]
      exact fun hm => hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    have hset : (L ++ [i]).toFinset = insert i L.toFinset := by ext x; simp
    rw [sortList_append, sortList_cons, sortList_nil, hset, sum_insert hi_not, mul_add]
    calc hammingDist f (sortAlong i (sortList L f))
        ≤ hammingDist f (sortList L f) + hammingDist (sortList L f) (sortAlong i (sortList L f)) :=
          hammingDist_triangle _ _ _
      _ = hammingDist f (sortList L f) + 2 * #(violatedEdges (sortList L f) i) := by
          rw [hammingDist_sortAlong]
      _ ≤ 2 * ∑ j ∈ L.toFinset, #(violatedEdges f j) + 2 * #(violatedEdges f i) :=
          Nat.add_le_add (ih hnd.1) (Nat.mul_le_mul_left 2 (card_violatedEdges_sortList_le L i f))
      _ = 2 * #(violatedEdges f i) + 2 * ∑ j ∈ L.toFinset, #(violatedEdges f j) := add_comm _ _

private theorem avgSwitchDist_le_of_le_four {n : ℕ} (hn : n ≤ 4) (f : (Fin n → Bool) → Bool) :
    avgSwitchDist f ≤ 320 * 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let T : ℝ := 𝔼 x, √(#(negSensCoords f x) : ℝ)
  have hT_nn : 0 ≤ T := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  have htot : (2 * ∑ i : Fin n, (#(violatedEdges f i) : ℝ)) / 2 ^ n ≤ 4 * T := by
    have hsum_eq : (∑ i : Fin n, (#(violatedEdges f i) : ℝ)) / 2 ^ n =
        𝔼 x, (#(negSensCoords f x) : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      have h1 : ∀ i : Fin n, (#(violatedEdges f i) : ℝ) =
          ∑ x : Fin n → Bool, if x ∈ violatedEdges f i then (1 : ℝ) else 0 := fun i => by
        rw [sum_boole, filter_mem_eq_inter, univ_inter]
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [sum_boole]
    have hpt (x : Fin n → Bool) : (#(negSensCoords f x) : ℝ) ≤ 2 * √(#(negSensCoords f x) : ℝ) := by
      have hle4 : (#(negSensCoords f x) : ℝ) ≤ 4 := by
        have h1 : #(negSensCoords f x) ≤ n := by
          simpa only [Fintype.card_fin] using (negSensCoords f x).card_le_univ
        exact_mod_cast h1.trans hn
      have hsq : √(#(negSensCoords f x) : ℝ) ≤ 2 :=
        (Real.sqrt_le_sqrt hle4).trans_eq
          (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
      calc (#(negSensCoords f x) : ℝ) =
            √(#(negSensCoords f x) : ℝ) * √(#(negSensCoords f x) : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ 2 * √(#(negSensCoords f x) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    calc (2 * ∑ i : Fin n, (#(violatedEdges f i) : ℝ)) / 2 ^ n
        = 2 * ((∑ i : Fin n, (#(violatedEdges f i) : ℝ)) / 2 ^ n) := by ring
      _ = 2 * 𝔼 x, (#(negSensCoords f x) : ℝ) := by rw [hsum_eq]
      _ ≤ 2 * 𝔼 x, 2 * √(#(negSensCoords f x) : ℝ) :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => hpt x) zero_le_two
      _ = 4 * T := by rw [← mul_expect]; ring
  have hterm (π : Equiv.Perm (Fin n)) :
      (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n ≤ 320 * T := by
    have h1 : (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) ≤
        2 * ∑ i ∈ ((List.finRange n).map π).toFinset, (#(violatedEdges f i) : ℝ) := by
      exact_mod_cast
        hammingDist_sortList_le_sum_violated ((List.nodup_finRange n).map π.injective) f
    have h2 : ∑ i ∈ ((List.finRange n).map π).toFinset, (#(violatedEdges f i) : ℝ) ≤
        ∑ i : Fin n, (#(violatedEdges f i) : ℝ) :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have h3 : (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n ≤
        (2 * ∑ i : Fin n, (#(violatedEdges f i) : ℝ)) / 2 ^ n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [avgSwitchDist, div_le_iff₀ hfac]
  calc ∑ π : Equiv.Perm (Fin n),
        (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n
      ≤ ∑ _ : Equiv.Perm (Fin n), 320 * T := sum_le_sum fun π _ => hterm π
    _ = 320 * T * (Nat.factorial n : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin, mul_comm]

private noncomputable def permOfFullList {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (hmem : ∀ r : Fin m, r ∈ L) : Equiv.Perm (Fin m) :=
  let hperm : L.Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
      fun r => ⟨fun _ => List.mem_finRange r, fun _ => hmem r⟩
  let hlen : L.length = m := hperm.length_eq.trans List.length_finRange
  have hinj : Injective (fun r : Fin m => L[r.val]'(by omega)) := fun r₁ r₂ heq =>
    Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd)
      (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩) heq))
  Equiv.ofBijective (fun r : Fin m => L[r.val]'(by omega)) (Finite.injective_iff_bijective.mp hinj)

private theorem map_permOfFullList {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (hmem : ∀ r : Fin m, r ∈ L) :
    (List.finRange m).map (permOfFullList L hnd hmem) = L := by
  have hperm : L.Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
      fun r => ⟨fun _ => List.mem_finRange r, fun _ => hmem r⟩
  have hlen : L.length = m := hperm.length_eq.trans List.length_finRange
  exact List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [permOfFullList]

private def subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (w : ↥J → Bool) (u : ↥(Jᶜ) → Bool) : ι → Bool :=
  fun i => if hi : i ∈ J then w ⟨i, hi⟩ else u ⟨i, mem_compl.mpr hi⟩

private def subcubeCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    (↥(Jᶜ) ⊕ ↥J) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if hi : i ∈ J then Sum.inr ⟨i, hi⟩ else Sum.inl ⟨i, mem_compl.mpr hi⟩
  left_inv q := by
    rcases q with ⟨j, hj⟩ | ⟨i, hi⟩
    · simp [mem_compl.mp hj]
    · simp [hi]
  right_inv i := by
    by_cases hi : i ∈ J <;> simp [hi]

private theorem expect_subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (F : (ι → Bool) → ℝ) :
    𝔼 x, F x = 𝔼 u : ↥(Jᶜ) → Bool, 𝔼 w : ↥J → Bool, F (subcubeMerge J w u) := by
  rw [← Fintype.expect_comp_arrowCongr (subcubeCoordEquiv J) F, Fintype.expect_sumElim]
  refine expect_congr rfl fun u _ => expect_congr rfl fun w _ => congrArg F ?_
  ext i
  by_cases hi : i ∈ J <;> simp [subcubeCoordEquiv, subcubeMerge, hi]

private theorem subcubeMerge_update_left {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (j : ↥J) (w : ↥J → Bool) (u : ↥(Jᶜ) → Bool) (b : Bool) :
    subcubeMerge J (update w j b) u = update (subcubeMerge J w u) j.val b := by
  ext i
  by_cases hi : i ∈ J
  · by_cases hij : i = j.val
    · subst hij
      have hsub : (⟨j.val, hi⟩ : ↥J) = j := Subtype.ext rfl
      simp [subcubeMerge, hi, hsub]
    · have hsub : (⟨i, hi⟩ : ↥J) ≠ j := fun h => hij (congrArg Subtype.val h)
      simp [subcubeMerge, hi, hij, hsub]
  · have hij : i ≠ j.val := fun h => hi (h ▸ j.property)
    simp [subcubeMerge, hi, hij]

private theorem sortAlong_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (u : ↥(Jᶜ) → Bool) (r : Fin k) (g : (Fin n → Bool) → Bool) (z : Fin k → Bool) :
    sortAlong (eJ r).val g (subcubeMerge J (fun j => z (eJ.symm j)) u) =
      sortAlong r (fun z' => g (subcubeMerge J (fun j => z' (eJ.symm j)) u)) z := by
  have hupd (b : Bool) :
      update (subcubeMerge J (fun j => z (eJ.symm j)) u) (eJ r).val b =
        subcubeMerge J (fun j => update z r b (eJ.symm j)) u := by
    ext i
    by_cases hi : i ∈ J
    · by_cases hir : i = (eJ r).val
      · subst hir
        have hsub : (⟨(eJ r).val, hi⟩ : ↥J) = eJ r := Subtype.ext rfl
        simp [subcubeMerge, hi, hsub]
      · have hsub : eJ.symm ⟨i, hi⟩ ≠ r := fun h =>
          hir (by simpa using congrArg Subtype.val (eJ.symm_apply_eq.mp h))
        simp [subcubeMerge, hi, hir, hsub]
    · have hir : i ≠ (eJ r).val := fun h => hi (h ▸ (eJ r).property)
      simp [subcubeMerge, hi, hir]
  have hzr : subcubeMerge J (fun j => z (eJ.symm j)) u (eJ r).val = z r := by
    have hi : (eJ r).val ∈ J := (eJ r).property
    have hsub : (⟨(eJ r).val, hi⟩ : ↥J) = eJ r := Subtype.ext rfl
    simp [subcubeMerge, hi, hsub]
  simp only [sortAlong_apply, hzr, hupd false, hupd true]

private theorem sortList_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (u : ↥(Jᶜ) → Bool) (M : List (Fin k)) (f : (Fin n → Bool) → Bool) (z : Fin k → Bool) :
    sortList (M.map fun r => (eJ r).val) f (subcubeMerge J (fun j => z (eJ.symm j)) u) =
      sortList M (fun z' => f (subcubeMerge J (fun j => z' (eJ.symm j)) u)) z := by
  induction M generalizing f with
  | nil => simp
  | cons r M ih =>
    have hfn : (fun z' => sortAlong (eJ r).val f (subcubeMerge J (fun j => z' (eJ.symm j)) u)) =
        sortAlong r (fun z' => f (subcubeMerge J (fun j => z' (eJ.symm j)) u)) :=
      funext (sortAlong_subcubeMerge J eJ u r f)
    rw [List.map_cons, sortList_cons, sortList_cons, ih (sortAlong (eJ r).val f), hfn]

private theorem relDist_sortList_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (M : List (Fin k)) (f : (Fin n → Bool) → Bool) :
    (hammingDist f (sortList (M.map fun r => (eJ r).val) f) : ℝ) / 2 ^ n =
      𝔼 u : ↥(Jᶜ) → Bool,
        (hammingDist (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))
          (sortList M (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))) : ℝ) / 2 ^ k := by
  have h1 : (hammingDist f (sortList (M.map fun r => (eJ r).val) f) : ℝ) / 2 ^ n =
      𝔼 x, if f x ≠ sortList (M.map fun r => (eJ r).val) f x then (1 : ℝ) else 0 := by
    simpa only [Fintype.card_fin] using
      hammingDist_div_two_pow_eq_expect f (sortList (M.map fun r => (eJ r).val) f)
  rw [h1, expect_subcubeMerge J]
  refine expect_congr rfl fun u _ => ?_
  rw [← Fintype.expect_comp_arrowCongr eJ]
  have h2 : (hammingDist (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))
        (sortList M (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))) : ℝ) / 2 ^ k =
      𝔼 z : Fin k → Bool,
        if f (subcubeMerge J (fun j => z (eJ.symm j)) u) ≠
          sortList M (fun z' => f (subcubeMerge J (fun j => z' (eJ.symm j)) u)) z
        then (1 : ℝ) else 0 := by
    simpa only [Fintype.card_fin] using
      hammingDist_div_two_pow_eq_expect (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))
        (sortList M (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u)))
  rw [h2]
  exact expect_congr rfl fun z _ => by rw [sortList_subcubeMerge]

private theorem negSensCoords_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (u : ↥(Jᶜ) → Bool) (f : (Fin n → Bool) → Bool) (z : Fin k → Bool) :
    #(negSensCoords (fun z' => f (subcubeMerge J (fun j => z' (eJ.symm j)) u)) z) =
      #(negSensCoords f (subcubeMerge J (fun j => z (eJ.symm j)) u) ∩ J) := by
  rw [negSensCoords_comp_arrowCongr eJ (fun w => f (subcubeMerge J w u)) z]
  have hmap : (negSensCoords (fun w => f (subcubeMerge J w u)) (fun j => z (eJ.symm j))).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      negSensCoords f (subcubeMerge J (fun j => z (eJ.symm j)) u) ∩ J := by
    ext i
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_inter, mem_negSensCoords]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      rw [subcubeMerge_update_left] at hj
      have hjv : subcubeMerge J (fun m => z (eJ.symm m)) u j.val = z (eJ.symm j) := by
        simp [subcubeMerge, j.property]
      rw [hjv]
      exact ⟨hj, j.property⟩
    · rintro ⟨⟨hi0, hft, hff⟩, hiJ⟩
      refine ⟨⟨i, hiJ⟩, ?_, rfl⟩
      rw [subcubeMerge_update_left]
      have hjv : z (eJ.symm ⟨i, hiJ⟩) = subcubeMerge J (fun m => z (eJ.symm m)) u i := by
        simp [subcubeMerge, hiJ]
      exact ⟨hjv.trans hi0, hft, hff⟩
  rw [← hmap, card_map]

private def liftSubPerm {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun i := if hi : i ∈ J then (eJ (τ (eJ.symm ⟨i, hi⟩))).val else i
  invFun i := if hi : i ∈ J then (eJ (τ.symm (eJ.symm ⟨i, hi⟩))).val else i
  left_inv i := by
    by_cases hi : i ∈ J
    · have hi' : (eJ (τ (eJ.symm ⟨i, hi⟩))).val ∈ J := (eJ _).property
      simp [hi, hi']
    · simp [hi]
  right_inv i := by
    by_cases hi : i ∈ J
    · have hi' : (eJ (τ.symm (eJ.symm ⟨i, hi⟩))).val ∈ J := (eJ _).property
      simp [hi, hi']
    · simp [hi]

/-- Uniformly sampling a permutation of `Fin n` and restricting to `J` induces the uniform
distribution on permutations of `Fin |J|`. -/
private theorem sum_perm_pull_eq {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (F : List (Fin k) → ℝ) :
    (∑ π : Equiv.Perm (Fin n),
      F (((List.finRange n).map π).filterMap
        fun i => if hi : i ∈ J then some (eJ.symm ⟨i, hi⟩) else none)) / (Nat.factorial n : ℝ) =
      (∑ τ : Equiv.Perm (Fin k), F ((List.finRange k).map τ)) / (Nat.factorial k : ℝ) := by
  let pull : Equiv.Perm (Fin n) → List (Fin k) := fun π =>
    ((List.finRange n).map π).filterMap
      fun i => if hi : i ∈ J then some (eJ.symm ⟨i, hi⟩) else none
  have hnd (π : Equiv.Perm (Fin n)) : (pull π).Nodup := by
    dsimp [pull]
    refine ((List.nodup_finRange n).map π.injective).filterMap fun i₁ i₂ b h1 h2 => ?_
    rw [Option.mem_def] at h1 h2
    split_ifs at h1 with hi1
    split_ifs at h2 with hi2
    exact congrArg Subtype.val (eJ.symm.injective (Option.some.inj (h1.trans h2.symm)))
  have hmem (π : Equiv.Perm (Fin n)) (r : Fin k) : r ∈ pull π := by
    dsimp [pull]
    rw [List.mem_filterMap]
    exact ⟨(eJ r).val, List.mem_map.mpr ⟨π.symm (eJ r).val, List.mem_finRange _,
      π.apply_symm_apply _⟩, by simp [(eJ r).property]⟩
  have hlift (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)) :
      pull (π.trans (liftSubPerm J eJ τ)) = (pull π).map τ := by
    dsimp [pull]
    rw [← List.map_map]
    induction List.map (⇑π) (List.finRange n) with
    | nil => rfl
    | cons i tl ih =>
      by_cases hi : i ∈ J
      · have hli : liftSubPerm J eJ τ i ∈ J := by
          simp [liftSubPerm, hi, (eJ _).property]
        have hval : (⟨liftSubPerm J eJ τ i, hli⟩ : ↥J) = eJ (τ (eJ.symm ⟨i, hi⟩)) :=
          Subtype.ext (by simp [liftSubPerm, hi])
        simp [hi, hli, hval, ih]
      · have hli : liftSubPerm J eJ τ i ∉ J := by
          simp [liftSubPerm, hi]
        simp [hi, hli, ih]
  let γ : Equiv.Perm (Fin n) → Equiv.Perm (Fin k) := fun π =>
    permOfFullList (pull π) (hnd π) (hmem π)
  have hinv (τ : Equiv.Perm (Fin k)) :
      (∑ π : Equiv.Perm (Fin n), F (pull π)) = ∑ π : Equiv.Perm (Fin n), F ((pull π).map τ) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (liftSubPerm J eJ τ)) fun π => F (pull π)]
    exact sum_congr rfl fun π _ => congrArg F (hlift π τ)
  have hfac_n : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_k : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsum : (Nat.factorial k : ℝ) * ∑ π : Equiv.Perm (Fin n), F (pull π) =
      (Nat.factorial n : ℝ) * ∑ τ : Equiv.Perm (Fin k), F ((List.finRange k).map τ) := by
    calc (Nat.factorial k : ℝ) * ∑ π : Equiv.Perm (Fin n), F (pull π)
        = ∑ τ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin n), F (pull π) := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin]
      _ = ∑ τ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin n), F ((pull π).map τ) :=
          sum_congr rfl fun τ _ => hinv τ
      _ = ∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin k), F ((pull π).map τ) := sum_comm
      _ = ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin k), F ((List.finRange k).map σ) := by
          refine sum_congr rfl fun π _ => ?_
          rw [← Equiv.sum_comp (Equiv.mulRight (γ π)) fun σ => F ((List.finRange k).map σ)]
          refine sum_congr rfl fun τ _ => ?_
          rw [← map_permOfFullList (pull π) (hnd π) (hmem π), List.map_map]
          rfl
      _ = (Nat.factorial n : ℝ) * ∑ σ : Equiv.Perm (Fin k), F ((List.finRange k).map σ) := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin]
  rw [div_eq_div_iff hfac_n.ne' hfac_k.ne']
  linarith

private theorem avgSwitchDist_filter_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (s : Fin n → Bool) :
    let J : Finset (Fin n) := univ.filter fun i => s i = true
    (∑ π : Equiv.Perm (Fin n),
      (hammingDist f (sortList (((List.finRange n).map π).filter fun i => s i) f) : ℝ) / 2 ^ n) /
      (Nat.factorial n : ℝ) =
      𝔼 u : ↥(Jᶜ) → Bool,
        avgSwitchDist (fun z : Fin (Fintype.card ↥J) → Bool =>
          f (subcubeMerge J (fun j => z ((Fintype.equivFin ↥J) j)) u)) := by
  intro J
  let k : ℕ := Fintype.card ↥J
  let eJ : Fin k ≃ ↥J := (Fintype.equivFin ↥J).symm
  have hpull_map (π : Equiv.Perm (Fin n)) :
      (((List.finRange n).map π).filterMap
        fun i => if hi : i ∈ J then some (eJ.symm ⟨i, hi⟩) else none).map (fun r => (eJ r).val) =
      ((List.finRange n).map π).filter fun i => s i := by
    induction ((List.finRange n).map π) with
    | nil => rfl
    | cons i tl ih =>
      by_cases hi : i ∈ J
      · have hsi : s i = true := (mem_filter.mp hi).2
        simp [hi, hsi, ih]
      · have hsi : s i = false := Bool.eq_false_iff.mpr fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
        simp [hi, hsi, ih]
  simp_rw [← hpull_map, relDist_sortList_subcubeMerge J eJ]
  rw [← expect_sum_comm, div_eq_inv_mul, mul_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [← div_eq_inv_mul]
  simpa only [avgSwitchDist, eJ, Equiv.symm_symm] using
    sum_perm_pull_eq J eJ fun M =>
      (hammingDist (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))
        (sortList M (fun z => f (subcubeMerge J (fun j => z (eJ.symm j)) u))) : ℝ) / 2 ^ k

private theorem avgSwitchDist_concat_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (𝔼 s : Fin n → Bool,
      (∑ π : Equiv.Perm (Fin n),
        (hammingDist f (sortList
          ((((List.finRange n).map π).filter fun i => !s i) ++
           (((List.finRange n).map π).filter fun i => s i)) f) : ℝ) / 2 ^ n) /
        (Nat.factorial n : ℝ)) = avgSwitchDist f := by
  simp_rw [div_eq_inv_mul (∑ π : Equiv.Perm (Fin n), _)]
  rw [← mul_expect, expect_sum_comm]
  have hreidx (π : Equiv.Perm (Fin n)) :
      (𝔼 s : Fin n → Bool,
        (hammingDist f (sortList
          ((((List.finRange n).map π).filter fun i => !s i) ++
           (((List.finRange n).map π).filter fun i => s i)) f) : ℝ) / 2 ^ n) =
      𝔼 m : Fin n → Bool,
        (hammingDist f (sortList
          ((((List.finRange n).filter fun r => !m r) ++
            ((List.finRange n).filter fun r => m r)).map π) f) : ℝ) / 2 ^ n := by
    rw [← Fintype.expect_comp_arrowCongr π]
    refine expect_congr rfl fun m _ => ?_
    have hf1 : ((List.finRange n).map π).filter (fun i => !m (π.symm i)) =
        ((List.finRange n).filter fun r => !m r).map π := by
      rw [List.filter_map]
      exact congrArg (List.map π) (List.filter_congr fun r _ => by simp)
    have hf2 : ((List.finRange n).map π).filter (fun i => m (π.symm i)) =
        ((List.finRange n).filter fun r => m r).map π := by
      rw [List.filter_map]
      exact congrArg (List.map π) (List.filter_congr fun r _ => by simp)
    rw [hf1, hf2, List.map_append]
  simp_rw [hreidx]
  rw [← expect_sum_comm, mul_expect]
  have hconst (m : Fin n → Bool) :
      (Nat.factorial n : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          (hammingDist f (sortList
            ((((List.finRange n).filter fun r => !m r) ++
              ((List.finRange n).filter fun r => m r)).map π) f) : ℝ) / 2 ^ n =
        avgSwitchDist f := by
    let Lm : List (Fin n) :=
      ((List.finRange n).filter fun r => !m r) ++ ((List.finRange n).filter fun r => m r)
    have hnd : Lm.Nodup := List.Nodup.append ((List.nodup_finRange n).filter _)
      ((List.nodup_finRange n).filter _) fun r hr1 hr2 => by
        rw [List.mem_filter] at hr1 hr2
        cases m r <;> simp_all
    have hmem (r : Fin n) : r ∈ Lm := by
      rw [List.mem_append, List.mem_filter, List.mem_filter]
      cases hm : m r
      · exact Or.inl ⟨List.mem_finRange r, by simp⟩
      · exact Or.inr ⟨List.mem_finRange r, rfl⟩
    let σm : Equiv.Perm (Fin n) := permOfFullList Lm hnd hmem
    have hLm : Lm = (List.finRange n).map σm := (map_permOfFullList Lm hnd hmem).symm
    change (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
      (hammingDist f (sortList (Lm.map π) f) : ℝ) / 2 ^ n = avgSwitchDist f
    simp_rw [hLm, List.map_map]
    let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      ⟨fun π => σm.trans π, fun π => σm.symm.trans π,
        fun π => by ext r; simp, fun π => by ext r; simp⟩
    have hsum : (∑ π : Equiv.Perm (Fin n),
        (hammingDist f (sortList ((List.finRange n).map (π ∘ σm)) f) : ℝ) / 2 ^ n) =
        ∑ π : Equiv.Perm (Fin n),
          (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n :=
      eqv.sum_comp fun π => (hammingDist f (sortList ((List.finRange n).map π) f) : ℝ) / 2 ^ n
    rw [hsum, avgSwitchDist, div_eq_inv_mul]
  simp_rw [hconst, Fintype.expect_const]

private theorem avgSwitchDist_triangle_step {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSwitchDist f ≤
      (𝔼 s : Fin n → Bool,
        𝔼 u : ↥((univ.filter fun i : Fin n => s i = true)ᶜ) → Bool,
          avgSwitchDist
            (fun z : Fin (Fintype.card ↥(univ.filter fun i : Fin n => s i = true)) → Bool =>
              f (subcubeMerge (univ.filter fun i : Fin n => s i = true)
                (fun j => z ((Fintype.equivFin _) j)) u))) +
      32 * 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have htri (L : List (Fin n)) (s : Fin n → Bool) :
      hammingDist f (sortList (L.filter (fun i => !s i) ++ L.filter fun i => s i) f) ≤
        hammingDist f (sortList (L.filter fun i => s i) f) +
          hammingDist (sortList (L.filter fun i => s i) f)
            (sortList (L.filter fun i => !s i) f) := by
    set L₁ := L.filter fun i => s i
    set L₂ := L.filter fun i => !s i
    have hcontr : hammingDist (sortList L₁ f) (sortList L₁ (sortList L₂ f)) ≤
        hammingDist (sortList L₁ f) (sortList L₂ f) := by
      simpa only [sortList_idem L₁ f] using
        hammingDist_sortList_le L₁ (sortList L₁ f) (sortList L₂ f)
    rw [sortList_append]
    exact (hammingDist_triangle f (sortList L₁ f) (sortList L₁ (sortList L₂ f))).trans
      (Nat.add_le_add_left hcontr _)
  have hanti :
      (𝔼 s : Fin n → Bool,
        (∑ π : Equiv.Perm (Fin n),
          (hammingDist (sortList (((List.finRange n).map π).filter fun i => s i) f)
            (sortList (((List.finRange n).map π).filter fun i => !s i) f) : ℝ) / 2 ^ n) /
          (Nat.factorial n : ℝ)) ≤ 32 * 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
    simp_rw [div_eq_inv_mul (∑ π : Equiv.Perm (Fin n), _)]
    rw [← mul_expect, expect_sum_comm, inv_mul_le_iff₀ hfac]
    calc ∑ π : Equiv.Perm (Fin n),
          𝔼 s : Fin n → Bool,
            (hammingDist (sortList (((List.finRange n).map π).filter fun i => s i) f)
              (sortList (((List.finRange n).map π).filter fun i => !s i) f) : ℝ) / 2 ^ n
        ≤ ∑ _ : Equiv.Perm (Fin n), 32 * 𝔼 x, √(#(negSensCoords f x) : ℝ) :=
          sum_le_sum fun π _ => by
            simpa only [Fintype.card_fin] using
              expect_relDist_sortList_antipodal_le ((List.nodup_finRange n).map π.injective)
                (fun i => List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, π.apply_symm_apply i⟩) f
      _ = (Nat.factorial n : ℝ) * (32 * 𝔼 x, √(#(negSensCoords f x) : ℝ)) := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin]
  rw [← avgSwitchDist_concat_eq f]
  calc (𝔼 s : Fin n → Bool,
        (∑ π : Equiv.Perm (Fin n),
          (hammingDist f (sortList
            ((((List.finRange n).map π).filter fun i => !s i) ++
             (((List.finRange n).map π).filter fun i => s i)) f) : ℝ) / 2 ^ n) /
          (Nat.factorial n : ℝ))
      ≤ 𝔼 s : Fin n → Bool,
          ((∑ π : Equiv.Perm (Fin n),
            (hammingDist f (sortList (((List.finRange n).map π).filter fun i => s i) f) : ℝ) /
              2 ^ n) / (Nat.factorial n : ℝ) +
          (∑ π : Equiv.Perm (Fin n),
            (hammingDist (sortList (((List.finRange n).map π).filter fun i => s i) f)
              (sortList (((List.finRange n).map π).filter fun i => !s i) f) : ℝ) /
              2 ^ n) / (Nat.factorial n : ℝ)) := by
        refine expect_le_expect fun s _ => ?_
        rw [← add_div, ← sum_add_distrib]
        refine div_le_div_of_nonneg_right (sum_le_sum fun π _ => ?_) hfac.le
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast htri ((List.finRange n).map π) s
    _ ≤ _ := by
        rw [expect_add_distrib]
        simp_rw [avgSwitchDist_filter_eq f]
        exact add_le_add le_rfl hanti

private theorem avgSwitchDist_le_320_mul :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      avgSwitchDist f ≤ 320 * 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f
    by_cases hn4 : n ≤ 4
    · exact avgSwitchDist_le_of_le_four hn4 f
    · have hn5 : 5 ≤ n := by omega
      set T : ℝ := 𝔼 x, √(#(negSensCoords f x) : ℝ)
      have hT_nn : 0 ≤ T := expect_nonneg fun _ _ => Real.sqrt_nonneg _
      let φ : (Fin n → Bool) → ℝ := fun s =>
        𝔼 u : ↥((univ.filter fun i : Fin n => s i = true)ᶜ) → Bool,
          avgSwitchDist
            (fun z : Fin (Fintype.card ↥(univ.filter fun i : Fin n => s i = true)) → Bool =>
              f (subcubeMerge (univ.filter fun i : Fin n => s i = true)
                (fun j => z ((Fintype.equivFin _) j)) u))
      have htri : avgSwitchDist f ≤ (𝔼 s, φ s) + 32 * T := avgSwitchDist_triangle_step f
      rcases le_or_gt ((1 / 10 : ℝ) * avgSwitchDist f) (32 * T) with hcase1 | hcase2
      · linarith
      · let sTop : Fin n → Bool := fun _ => true
        have hφ_top : φ sTop = avgSwitchDist f := by
          dsimp [φ]
          rw [← avgSwitchDist_filter_eq f sTop]
          have hflt (π : Equiv.Perm (Fin n)) :
              ((List.finRange n).map π).filter (fun i => sTop i) = (List.finRange n).map π :=
            List.filter_eq_self.mpr fun _ _ => rfl
          simp_rw [hflt]
          rfl
        have hsplit : (𝔼 s, φ s) =
            (∑ s ∈ univ.erase sTop, φ s) / (2 : ℝ) ^ n + avgSwitchDist f / (2 : ℝ) ^ n := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat, ← add_sum_erase univ φ (mem_univ sTop), hφ_top,
            add_div, add_comm]
        have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 32 := by
          have hpow : (32 : ℝ) ≤ (2 : ℝ) ^ n := by
            calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
              _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn5
          simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpow
        have hrest_ge :
            (4 / 5 : ℝ) * avgSwitchDist f ≤ (∑ s ∈ univ.erase sTop, φ s) / (2 : ℝ) ^ n := by
          have htop_le : avgSwitchDist f / (2 : ℝ) ^ n ≤ (1 / 32 : ℝ) * avgSwitchDist f := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right hinv_le (avgSwitchDist_nonneg f)
          linarith
        have hφ_ih (s : Fin n → Bool) (hs : s ∈ univ.erase sTop) :
            φ s ≤ 320 * 𝔼 x : Fin n → Bool,
              √(#(negSensCoords f x ∩ univ.filter fun i => s i = true) : ℝ) := by
          set J : Finset (Fin n) := univ.filter fun i => s i = true
          have hcard_lt : Fintype.card ↥J < n := by
            rw [Fintype.card_coe]
            have hle : #J ≤ n := by simpa only [Fintype.card_fin] using J.card_le_univ
            refine lt_of_le_of_ne hle fun heq => (mem_erase.mp hs).1 ?_
            have huniv : J = univ := eq_univ_of_card J (by simpa [Fintype.card_fin] using heq)
            ext i
            have hm : i ∈ J := huniv ▸ mem_univ i
            exact (mem_filter.mp hm).2
          dsimp [φ]
          refine (expect_le_expect fun u _ => ih (Fintype.card ↥J) hcard_lt _).trans_eq ?_
          rw [← mul_expect, expect_subcubeMerge J]
          congr 1
          refine expect_congr rfl fun u _ => ?_
          rw [← Fintype.expect_comp_arrowCongr (Fintype.equivFin ↥J).symm]
          refine expect_congr rfl fun z _ => ?_
          have hns := negSensCoords_subcubeMerge J (Fintype.equivFin ↥J).symm u f z
          simpa only [Equiv.symm_symm] using congrArg (fun m : ℕ => √(m : ℝ)) hns
        have hrest_le : (∑ s ∈ univ.erase sTop, φ s) / (2 : ℝ) ^ n ≤ 320 * (1 / √2) * T := by
          have h1 : (∑ s ∈ univ.erase sTop, φ s) / (2 : ℝ) ^ n ≤
              𝔼 s : Fin n → Bool, 320 * 𝔼 x : Fin n → Bool,
                √(#(negSensCoords f x ∩ univ.filter fun i => s i = true) : ℝ) := by
            rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            refine div_le_div_of_nonneg_right ((sum_le_sum hφ_ih).trans ?_) (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (erase_subset sTop univ) fun _ _ _ =>
              mul_nonneg (by norm_num) (expect_nonneg fun _ _ => Real.sqrt_nonneg _)
          refine h1.trans ?_
          rw [← mul_expect, expect_comm, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (expect_le_expect fun x _ => ?_).trans_eq (by rw [← mul_expect])
          have h := bernoulliAverage_sqrt_card_filter_le (p := (1 / 2 : ℝ))
            (by norm_num) (by norm_num) (negSensCoords f x)
          rw [bernoulliAverage_one_half, Real.sqrt_div one_pos.le, Real.sqrt_one] at h
          refine le_trans (le_of_eq ?_) h
          refine expect_congr rfl fun s _ => congrArg (fun m : ℕ => √(m : ℝ)) (congrArg card ?_)
          ext i
          simp [and_comm]
        have h54 : (5 / 4 : ℝ) * (1 / √2) ≤ 1 := by
          have hsq : ((5 / 4 : ℝ) * (1 / √2)) ^ 2 ≤ 1 ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two]
            norm_num
          exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg zero_le_one))
        have hfinal : avgSwitchDist f ≤ ((5 / 4 : ℝ) * (1 / √2)) * (320 * T) := by linarith
        exact hfinal.trans (mul_le_of_le_one_left (by positivity) h54)

private theorem relDistMonotone_comp_arrowCongr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (f : (κ → Bool) → Bool) :
    relDistMonotone (fun y : ι → Bool => f fun j => y (e.symm j)) = relDistMonotone f := by
  let E : (ι → Bool) ≃ (κ → Bool) := e.arrowCongr (Equiv.refl Bool)
  have hmono_iff (g : (κ → Bool) → Bool) :
      Monotone (fun y : ι → Bool => g (E y)) ↔ Monotone g := by
    refine ⟨fun h a b hab => ?_, fun h a b hab => h fun j => hab (e.symm j)⟩
    have := h (a := E.symm a) (b := E.symm b) (fun i => hab (e i))
    simpa only [Equiv.apply_symm_apply] using this
  have hhd (g : (κ → Bool) → Bool) :
      hammingDist (fun y => f (E y)) (fun y => g (E y)) = hammingDist f g := by
    simp only [hammingDist]
    exact Finset.card_equiv E (by intro x; simp)
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotone f
    have hle := (le_relDistMonotone_iff (f := fun y => f (E y))).mp le_rfl
      (fun y => g (E y)) ((hmono_iff g).mpr hg)
    rw [relDistMonotone_eq f]
    rwa [hhd, hfg, Fintype.card_congr e] at hle
  · obtain ⟨g', hg', hfg'⟩ :=
      exists_monotone_hammingDist_eq_distMonotone (fun y : ι → Bool => f (E y))
    let g : (κ → Bool) → Bool := fun z => g' (E.symm z)
    have hge : (fun y => g (E y)) = g' := funext fun y => by simp [g]
    have hg : Monotone g := (hmono_iff g).mp (hge.symm ▸ hg')
    have hle := (le_relDistMonotone_iff (f := f)).mp le_rfl g hg
    rw [relDistMonotone_eq (fun y => f fun j => y (e.symm j))]
    rwa [← hhd g, hge, hfg', ← Fintype.card_congr e] at hle

/-- **The Khot–Minzer–Safra directed Talagrand inequality** [KhotMinzerSafra2018,
PallavoorRaskhodnikovaWaingarten2022]: for every finite decidable coordinate type `ι` and every
Boolean function `f : (ι → Bool) → Bool`,
`relDistMonotone f ≤ 320 𝔼_x √(#{i | x ∈ violatedEdges f i})`. -/
theorem relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    relDistMonotone f ≤ 320 * 𝔼 x, √(#{i : ι | x ∈ violatedEdges f i} : ℝ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : (Fin (Fintype.card ι) → Bool) → Bool := fun y => f fun j => y (e.symm j)
  have hfin : relDistMonotone f' ≤ 320 * 𝔼 y, √(#(negSensCoords f' y) : ℝ) :=
    (relDistMonotone_le_avgSwitchDist f').trans (avgSwitchDist_le_320_mul (Fintype.card ι) f')
  have hexp : (𝔼 y, √(#(negSensCoords f' y) : ℝ)) = 𝔼 x, √(#(negSensCoords f x) : ℝ) := by
    simp_rw [f', negSensCoords_comp_arrowCongr e f]
    exact Fintype.expect_comp_arrowCongr e fun x => √(#(negSensCoords f x) : ℝ)
  rwa [relDistMonotone_comp_arrowCongr e f, hexp] at hfin

end StrongInduction

/-! ### Bipartite monotone–antimonotone distance characterization -/

section BipartiteDistance

private def boolSuppOrderIso (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃o Finset ι where
  toFun x := univ.filter fun i => x i = true
  invFun A i := decide (i ∈ A)
  left_inv x := funext fun i => by cases hx : x i <;> simp [hx]
  right_inv A := by ext i; simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, subset_iff, mem_filter, mem_univ, true_and,
      Pi.le_def, Bool.le_iff_imp]

private theorem min_le_relDist_of_antitone_of_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → Bool} (hf : Antitone f) (hg : Monotone g) :
    min ((hammingDist f (fun _ => false) : ℝ) / 2 ^ Fintype.card ι)
        ((hammingDist f (fun _ => true) : ℝ) / 2 ^ Fintype.card ι) ≤
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by
  let e : (ι → Bool) ≃o Finset ι := boolSuppOrderIso ι
  let 𝒜 : Finset (Finset ι) := univ.filter fun A => g (e.symm A) = true
  let ℬ : Finset (Finset ι) := univ.filter fun A => f (e.symm A) = true
  have h𝒜 : IsUpperSet (𝒜 : Set (Finset ι)) := fun A B hAB hA => by
    simp only [𝒜, mem_coe, mem_filter, mem_univ, true_and] at hA ⊢
    exact Bool.eq_true_of_true_le (hA ▸ hg (e.symm.monotone hAB))
  have hℬ : IsLowerSet (ℬ : Set (Finset ι)) := fun A B hBA hA => by
    simp only [ℬ, mem_coe, mem_filter, mem_univ, true_and] at hA ⊢
    exact Bool.eq_true_of_true_le (hA ▸ hf (e.symm.monotone hBA))
  have hhk : (2 : ℝ) ^ Fintype.card ι * (#(𝒜 ∩ ℬ) : ℝ) ≤ (#𝒜 : ℝ) * (#ℬ : ℝ) := by
    exact_mod_cast h𝒜.card_inter_le_finset hℬ
  have hcard_eq (h₁ h₂ : (ι → Bool) → Bool) :
      hammingDist h₁ h₂ = #(univ.filter fun A : Finset ι => h₁ (e.symm A) ≠ h₂ (e.symm A)) := by
    rw [hammingDist]
    exact card_bij (fun x _ => e x) (fun x hx => by simpa using hx)
      (fun _ _ _ _ h => e.injective h)
      (fun A hA => ⟨e.symm A, by simpa using hA, e.apply_symm_apply A⟩)
  have hbf : hammingDist f (fun _ => false) = #ℬ := by
    rw [hcard_eq]; exact congrArg card (filter_congr fun A _ => by cases f (e.symm A) <;> simp)
  have hbt : (hammingDist f (fun _ => true) : ℝ) = (2 : ℝ) ^ Fintype.card ι - (#ℬ : ℝ) := by
    have hsum : hammingDist f (fun _ => false) + hammingDist f (fun _ => true) =
        2 ^ Fintype.card ι := by
      have h := hammingDist_false_div_add_hammingDist_true_div f
      have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
      exact_mod_cast (by field_simp at h; linarith :
        (hammingDist f (fun _ => false) : ℝ) + hammingDist f (fun _ => true) =
          (2 : ℝ) ^ Fintype.card ι)
    have hcast : (#ℬ : ℝ) + (hammingDist f (fun _ => true) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
      exact_mod_cast hbf ▸ hsum
    linarith
  have hfg_nat : hammingDist f g + 2 * #(𝒜 ∩ ℬ) = #𝒜 + #ℬ := by
    have hfilt : (univ.filter fun A : Finset ι => f (e.symm A) ≠ g (e.symm A)) =
        (𝒜 \ ℬ) ∪ (ℬ \ 𝒜) := by
      ext A
      simp only [𝒜, ℬ, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
      cases f (e.symm A) <;> cases g (e.symm A) <;> simp
    rw [hcard_eq, hfilt]
    finset_card
  have hfg : (hammingDist f g : ℝ) = (#𝒜 : ℝ) + (#ℬ : ℝ) - 2 * (#(𝒜 ∩ ℬ) : ℝ) := by
    have : (hammingDist f g : ℝ) + 2 * (#(𝒜 ∩ ℬ) : ℝ) = (#𝒜 : ℝ) + (#ℬ : ℝ) := by
      exact_mod_cast hfg_nat
    linarith
  have h𝒜_le : (#𝒜 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by
    have : #𝒜 ≤ 2 ^ Fintype.card ι := by simpa [Fintype.card_finset] using 𝒜.card_le_univ
    exact_mod_cast this
  rw [hbf, hbt, hfg, min_div_div_right (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [hhk, min_le_left (#ℬ : ℝ) ((2 : ℝ) ^ Fintype.card ι - #ℬ),
    min_le_right (#ℬ : ℝ) ((2 : ℝ) ^ Fintype.card ι - #ℬ)]

/-- **Bipartite monotone–antimonotone distance to monotonicity** [KhotMinzerSafra2018]: if
`f : (ι₁ ⊕ ι₂ → Bool) → Bool` is monotone in `ι₁` for every fixed `y` and antitone in `ι₂` for
every fixed `x`, then `relDistMonotone f` equals the expectation over `x` of the relative Hamming
distance from `y ↦ f (Sum.elim x y)` to the nearer constant. -/
theorem relDistMonotone_bipartite_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {f : (ι₁ ⊕ ι₂ → Bool) → Bool}
    (hmono : ∀ y : ι₂ → Bool, Monotone fun x : ι₁ → Bool => f (Sum.elim x y))
    (hanti : ∀ x : ι₁ → Bool, Antitone fun y : ι₂ → Bool => f (Sum.elim x y)) :
    relDistMonotone f =
      𝔼 x : ι₁ → Bool,
        min ((hammingDist (fun y => f (Sum.elim x y)) (fun _ => false) : ℝ) / 2 ^ Fintype.card ι₂)
          ((hammingDist (fun y => f (Sum.elim x y)) (fun _ => true) : ℝ) /
            2 ^ Fintype.card ι₂) := by
  let p : (ι₁ → Bool) → ℝ := fun x =>
    (hammingDist (fun y => f (Sum.elim x y)) (fun _ => false) : ℝ) / 2 ^ Fintype.card ι₂
  have hp_eq (x : ι₁ → Bool) : p x = 𝔼 y, if f (Sum.elim x y) = true then (1 : ℝ) else 0 := by
    dsimp only [p]
    rw [hammingDist_div_two_pow_eq_expect]
    exact expect_congr rfl fun y _ => by cases f (Sum.elim x y) <;> simp
  have hp_mono : Monotone p := fun x₁ x₂ hx => by
    rw [hp_eq, hp_eq]
    refine expect_le_expect fun y _ => ?_
    have hle := hmono y hx
    cases h1 : f (Sum.elim x₁ y) <;> cases h2 : f (Sum.elim x₂ y)
    · simp
    · simp
    · dsimp only at hle
      rw [h1, h2] at hle
      exact Bool.noConfusion (Bool.le_iff_imp.mp hle rfl)
    · simp
  refine le_antisymm ?_ ?_
  · let gStar : (ι₁ ⊕ ι₂ → Bool) → Bool := fun z => decide (1 / 2 ≤ p fun i => z (Sum.inl i))
    have hgStar : Monotone gStar := fun z₁ z₂ hz => by
      have hp12 : p (fun i => z₁ (Sum.inl i)) ≤ p (fun i => z₂ (Sum.inl i)) :=
        hp_mono fun i => hz (Sum.inl i)
      dsimp only [gStar]
      by_cases h1 : 1 / 2 ≤ p fun i => z₁ (Sum.inl i)
      · rw [decide_eq_true h1, decide_eq_true (h1.trans hp12)]
      · rw [decide_eq_false h1]; exact Bool.false_le _
    refine (le_relDistMonotone_iff.mp le_rfl gStar hgStar).trans_eq ?_
    rw [hammingDist_div_two_pow_eq_expect, Fintype.expect_sumElim]
    refine expect_congr rfl fun x _ => ?_
    have hsum := hammingDist_false_div_add_hammingDist_true_div fun y => f (Sum.elim x y)
    have h1mp : (hammingDist (fun y => f (Sum.elim x y)) (fun _ => true) : ℝ) /
        2 ^ Fintype.card ι₂ = 1 - p x := by dsimp [p]; linarith
    by_cases hx : 1 / 2 ≤ p x
    · have hg (y : ι₂ → Bool) : gStar (Sum.elim x y) = true := decide_eq_true hx
      simp_rw [hg]
      rw [← hammingDist_div_two_pow_eq_expect (fun y => f (Sum.elim x y)) (fun _ => true), h1mp,
        min_eq_right (by linarith : 1 - p x ≤ p x)]
    · have hg (y : ι₂ → Bool) : gStar (Sum.elim x y) = false := decide_eq_false hx
      simp_rw [hg]
      rw [← hammingDist_div_two_pow_eq_expect (fun y => f (Sum.elim x y)) (fun _ => false), h1mp,
        min_eq_left (by linarith : p x ≤ 1 - p x)]
  · refine le_relDistMonotone_iff.mpr fun g hg => ?_
    rw [hammingDist_div_two_pow_eq_expect, Fintype.expect_sumElim]
    refine expect_le_expect fun x _ => ?_
    rw [← hammingDist_div_two_pow_eq_expect]
    exact min_le_relDist_of_antitone_of_monotone (hanti x) fun y₁ y₂ hy =>
      hg (Sum.forall.mpr ⟨fun _ => le_rfl, fun j => hy j⟩)

end BipartiteDistance

/-- Concrete evaluated non-triviality check for
`relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges` on 1-bit antitone
negation: `relDistMonotone f = 1 / 2`, `𝔼[√(sens⁻_f)] = 1 / 2`, and
`0 < 1 / 2 ≤ 320 * (1 / 2)`. -/
private example :
    let f : (Fin 1 → Bool) → Bool := fun x => !x 0
    relDistMonotone f = 1 / 2 ∧
      (𝔼 x, √(#{i : Fin 1 | x ∈ violatedEdges f i} : ℝ)) = 1 / 2 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 320 * (1 / 2) := by
  intro f
  have hdist : relDistMonotone f = 1 / 2 := by
    refine le_antisymm ?_ (le_relDistMonotone_iff.mpr fun g hg => ?_)
    · have hle := (le_relDistMonotone_iff (f := f)).mp le_rfl (fun _ => false) (fun _ _ _ => le_rfl)
      have hhd : hammingDist f (fun _ => false) = 1 := by decide
      rw [hhd] at hle
      simpa using hle
    · have hhd : 1 ≤ hammingDist f g := by
        have hle := hg (a := fun _ => false) (b := fun _ => true) (fun _ => Bool.false_le _)
        by_contra hlt
        have heq : f = g := hammingDist_eq_zero.mp (by omega)
        have h1 : true ≤ false := by simpa [← heq, f] using hle
        exact Bool.noConfusion (Bool.le_iff_imp.mp h1 rfl)
      have hcast : (1 : ℝ) ≤ (hammingDist f g : ℝ) := by exact_mod_cast hhd
      have h2 : (2 ^ Fintype.card (Fin 1) : ℝ) = 2 := by norm_num
      rw [h2]
      linarith
  have hsens : (𝔼 x, √(#{i : Fin 1 | x ∈ violatedEdges f i} : ℝ)) = 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
    have hpt (x : Fin 1 → Bool) :
        √(#{i : Fin 1 | x ∈ violatedEdges f i} : ℝ) = if x 0 = false then 1 else 0 := by
      cases h0 : x 0
      · have hall : ∀ i : Fin 1, x ∈ violatedEdges f i := fun i => by
          rw [Fin.eq_zero i]
          simp [f, violatedEdges, h0]
        simp [hall]
      · have hnone : ∀ i : Fin 1, x ∉ violatedEdges f i := fun i => by
          rw [Fin.eq_zero i]
          simp [f, violatedEdges, h0]
        simp [hnone]
    simp_rw [hpt]
    have hcnt : #{x : Fin 1 → Bool | x 0 = false} = 1 := by decide
    rw [hcard, sum_boole, hcnt]
    norm_num
  have hbound := relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges f
  rw [hdist, hsens] at hbound
  exact ⟨hdist, hsens, by norm_num, hbound⟩

/-- Concrete evaluation of `relDistMonotone_bipartite_eq` on `Fin 1 ⊕ Fin 1`:
`w (Sum.inl 0) && !w (Sum.inr 0)` has `relDistMonotone = 1 / 4`. -/
private example :
    relDistMonotone (fun w : Fin 1 ⊕ Fin 1 → Bool => w (Sum.inl 0) && !w (Sum.inr 0)) = 1 / 4 := by
  rw [relDistMonotone_bipartite_eq
    (f := fun w : Fin 1 ⊕ Fin 1 → Bool => w (Sum.inl 0) && !w (Sum.inr 0))
    (fun y x₁ x₂ hx => by
      have h0 : x₁ 0 ≤ x₂ 0 := hx 0
      cases h1 : x₁ 0 <;> cases h2 : x₂ 0 <;> cases y 0 <;> simp_all [Bool.le_iff_imp])
    (fun x y₁ y₂ hy => by
      have h0 : y₁ 0 ≤ y₂ 0 := hy 0
      cases x 0 <;> cases h1 : y₁ 0 <;> cases h2 : y₂ 0 <;> simp_all [Bool.le_iff_imp])]
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
  have h2 : (2 ^ Fintype.card (Fin 1) : ℝ) = 2 := by norm_num
  rw [hcard, h2]
  have hpt (x : Fin 1 → Bool) :
      min ((hammingDist (fun y : Fin 1 → Bool => x 0 && !y 0) (fun _ => false) : ℝ) / 2)
          ((hammingDist (fun y : Fin 1 → Bool => x 0 && !y 0) (fun _ => true) : ℝ) / 2) =
        if x 0 = true then 1 / 2 else 0 := by
    cases h0 : x 0
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hf : hammingDist (fun _ : Fin 1 → Bool => false) (fun _ => false) = 0 := by decide
      have ht : hammingDist (fun _ : Fin 1 → Bool => false) (fun _ => true) = 2 := by decide
      rw [hf, ht]
      norm_num
    · simp only [Bool.true_and]
      have hf : hammingDist (fun y : Fin 1 → Bool => !y 0) (fun _ => false) = 1 := by decide
      have ht : hammingDist (fun y : Fin 1 → Bool => !y 0) (fun _ => true) = 1 := by decide
      rw [hf, ht]
      norm_num
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [hpt]
  have hcnt : #{x : Fin 1 → Bool | x 0 = true} = 1 := by decide
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hcnt]
  norm_num

end Cslib.BitString
