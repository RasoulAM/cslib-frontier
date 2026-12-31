/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Coordinate operations on low-degree functions

Work directly in the monomial span, including over rings of characteristic two.

## Main definitions

* `Cslib.BitString.coordDiff` subtracts the zero section from the one section without
  dividing by two.

## Main results

* `Cslib.BitString.subst_mem_lowDegree` allows constants and identified coordinates.
* `Cslib.BitString.exists_finset_dependsOn_lowDegree` supplies common finite coordinates.
* `Cslib.BitString.mem_lowDegree_of_dependsOn` bounds the degree by the number of coordinates
  a function depends on.
* `Cslib.BitString.coordDiff_mem_lowDegree` drops the degree by one.
* `Cslib.BitString.length_le_of_unique_support` bounds the dimension of a face on which
  the function is nonzero at exactly one input.
-/

public section

namespace Cslib.BitString

open Function Finset

variable {ι R : Type*} [CommRing R] {d : ℕ} {f : (ι → Bool) → R}

/-- Replacing inputs by constants or input bits preserves a degree bound. -/
theorem subst_mem_lowDegree {κ : Type*} (h : f ∈ lowDegree R ι d) (T : (κ → Bool) → ι → Bool)
    (ht : ∀ i, (∃ c, ∀ x, T x i = c) ∨ (∃ j, ∀ x, T x i = x j)) :
    (fun x => f (T x)) ∈ lowDegree R κ d := by
  refine comp_mem_lowDegree (φ := T) ?_ h
  intro i
  rcases ht i with ⟨c, hc⟩ | ⟨j, hj⟩
  · simp only [hc]
    exact const_mem_lowDegree _ _
  · simp only [hj]
    exact bitVal_mem_lowDegree j

/-- Multiplication by a positive or negative literal consumes one degree. -/
theorem literal_mul_mem_lowDegree (h : f ∈ lowDegree R ι d) (i : ι) (b : Bool) :
    (fun x => if x i = b then f x else 0) ∈ lowDegree R ι (d + 1) := by
  let l := fun x : ι → Bool => if x i = b then (1 : R) else 0
  have hl : l ∈ lowDegree R ι 1 := by
    cases b with
    | true => exact bitVal_mem_lowDegree i
    | false =>
      have e : l = 1 - fun x : ι → Bool => bitVal R (x i) := by
        funext x
        cases hx : x i <;> simp [l, hx]
      rw [e]
      exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
  have e : (fun x => if x i = b then f x else 0) = f * l := by
    funext x
    simp [l, mul_ite]
  rw [e]
  exact mul_mem_lowDegree h hl

private theorem finiteSupport {g : (ι → Bool) → R} (hg : g ∈ lowDegree R ι d) :
    ∃ s : Finset ι, DependsOn g s := by
  classical
  rw [lowDegree] at hg
  induction hg using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨s, _, rfl⟩ := hh
    refine ⟨s, ?_⟩
    intro x y h
    exact prod_congr rfl fun i hi => congrArg (bitVal R) (h i hi)
  | zero => exact ⟨∅, fun _ _ _ => rfl⟩
  | add h k _ _ ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ik
    refine ⟨s ∪ t, ?_⟩
    intro x y hxy
    exact congrArg₂ (· + ·) (hs fun i hi => hxy i (mem_union_left _ hi))
      (ht fun i hi => hxy i (mem_union_right _ hi))
  | smul a h _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun _ _ hxy => congrArg (a • ·) (hs hxy)⟩

/-- A finite family of low-degree polynomials uses only finitely many coordinates,
even if the index type of the coordinates is infinite. The common set can be
required to contain any prescribed finite set `t`. -/
theorem exists_finset_dependsOn_lowDegree {I : Type*} {A : Finset I}
    {P : I → (ι → Bool) → R} {k : I → ℕ} (h : ∀ i ∈ A, P i ∈ lowDegree R ι (k i))
    (t : Finset ι) : ∃ s : Finset ι, t ⊆ s ∧ ∀ i ∈ A, DependsOn (P i) s := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨t, Subset.rfl, by simp⟩
  | @insert i A _ ih =>
    obtain ⟨s, hs, ds⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨u, du⟩ := finiteSupport (h i (mem_insert_self _ _))
    refine ⟨s ∪ u, hs.trans subset_union_left, ?_⟩
    intro j hj x y hxy
    rcases mem_insert.mp hj with rfl | hA
    · exact du fun i hi => hxy i (mem_union_right _ hi)
    · exact ds j hA fun i hi => hxy i (mem_union_left _ hi)

/-- A function that depends only on the coordinates in `S` has degree at most `#S`. -/
theorem mem_lowDegree_of_dependsOn {S : Finset ι} (hdep : DependsOn f (S : Set ι))
    (hS : #S ≤ d) : f ∈ lowDegree R ι d := by
  classical
  let g (z : S → Bool) := f fun i => if h : i ∈ S then z ⟨i, h⟩ else false
  have h : (fun x => g fun i : S => x i) = f :=
    funext fun x => hdep fun i hi => by simp [Finset.mem_coe.mp hi]
  rw [← h]
  exact lowDegree_mono (by simpa using hS)
    (comp_mem_lowDegree (φ := fun (x : ι → Bool) (i : S) => x i)
      (fun i => bitVal_mem_lowDegree i.val) (mem_lowDegree_self g))

variable [DecidableEq ι]

/-- Fixing a bit gives a function on the same cube, independent of that bit. -/
theorem update_mem_lowDegree (h : f ∈ lowDegree R ι d) (i : ι) (b : Bool) :
    (fun x => f (update x i b)) ∈ lowDegree R ι d := by
  apply subst_mem_lowDegree h (fun x => update x i b)
  intro j
  by_cases hj : j = i
  · exact .inl ⟨b, fun x => by simp [hj]⟩
  · exact .inr ⟨j, fun x => by simp [hj]⟩

/-- The unnormalised difference between the two sections at coordinate `i`. -/
@[expose] def coordDiff {A : Type*} [Sub A] (i : ι) (g : (ι → Bool) → A) (x : ι → Bool) : A :=
  g (update x i true) - g (update x i false)

/-- A bit is pivotal at an input exactly when its unnormalised difference is nonzero.
This holds even when the coefficient ring has characteristic two. -/
theorem coordDiff_bitVal_ne_zero_iff [Nontrivial R] {i : ι} {g : (ι → Bool) → Bool}
    {x : ι → Bool} :
    coordDiff i (bitVal R ∘ g) x ≠ 0 ↔ g (update x i true) ≠ g (update x i false) := by
  cases ht : g (update x i true) <;> cases hf : g (update x i false) <;>
    simp [coordDiff, ht, hf]

/-- A vanishing coordinate difference gives invariance under setting that bit. -/
theorem update_eq_of_coordDiff_eq_zero {i : ι} (h : coordDiff i f = 0) (x : ι → Bool)
    (b : Bool) : f (update x i b) = f x := by
  have e : f (update x i true) = f (update x i false) := sub_eq_zero.mp (congrFun h x)
  calc
    _ = f (update x i (x i)) := by cases b <;> cases x i <;> simp [e]
    _ = _ := by rw [update_eq_self]

/-- Updating a coordinate outside `S` does not change `monomial R S`. -/
theorem monomial_update_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x : ι → Bool) (b : Bool) : monomial R S (update x i b) = monomial R S x := by
  unfold monomial
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

/-- A coordinate difference vanishes at degree zero and otherwise reduces the degree
bound by one. No inverse of two is needed. -/
theorem coordDiff_mem_lowDegree (h : f ∈ lowDegree R ι d) (i : ι) :
    (d = 0 → ∀ x, coordDiff i f x = 0) ∧ coordDiff i f ∈ lowDegree R ι (d - 1) := by
  rw [lowDegree] at h
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    change #S ≤ d at hS
    by_cases hi : i ∈ S
    · have e : coordDiff i (monomial R S) = monomial R (S.erase i) := by
        funext x
        have aux (b : Bool) : monomial R S (update x i b) =
            bitVal R b * monomial R (S.erase i) x := by
          rw [← monomial_update_of_notMem (notMem_erase i S) x b]
          unfold monomial
          rw [← mul_prod_erase S _ hi, update_self]
        simp [coordDiff, aux]
      rw [e]
      have pos := card_pos.mpr ⟨i, hi⟩
      exact ⟨fun hd => by omega, monomial_mem_lowDegree (by
        rw [card_erase_of_mem hi]
        omega)⟩
    · have e : coordDiff i (monomial R S) = 0 := by
        funext x
        simp [coordDiff, monomial_update_of_notMem hi]
      rw [e]
      exact ⟨fun _ _ => rfl, Submodule.zero_mem _⟩
  | zero =>
    have e : coordDiff i (0 : (ι → Bool) → R) = 0 := by
      funext x
      simp [coordDiff]
    rw [e]
    exact ⟨fun _ _ => rfl, Submodule.zero_mem _⟩
  | add g k _ _ hg hk =>
    have e : coordDiff i (g + k) = coordDiff i g + coordDiff i k :=
      funext fun _ => add_sub_add_comm _ _ _ _
    rw [e]
    exact ⟨fun hd x => by simp [hg.1 hd x, hk.1 hd x], Submodule.add_mem _ hg.2 hk.2⟩
  | smul a g _ hg =>
    have e : coordDiff i (a • g) = a • coordDiff i g :=
      funext fun _ => (smul_sub a _ _).symm
    rw [e]
    exact ⟨fun hd x => by simp [hg.1 hd x], Submodule.smul_mem _ a hg.2⟩

omit [DecidableEq ι] in
/-- If the support on the face with coordinates `s` contains just `x`, the degree
is at least the dimension of the face. All inputs outside `s` are fixed to false. -/
theorem length_le_of_unique_support {s : List ι} (hs : s.Nodup)
    (h : f ∈ lowDegree R ι d) {x : ι → Bool} (hx : (∀ i, x i = true → i ∈ s) ∧ f x ≠ 0)
    (he : ∀ y, ((∀ i, y i = true → i ∈ s) ∧ f y ≠ 0) → y = x) : s.length ≤ d := by
  classical
  induction s generalizing f d x with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    let z := update x i false
    have hz : ∀ j, z j = true → j ∈ s := by
      intro j hj
      by_cases e : j = i
      · simp [z, e] at hj
      · exact (List.mem_cons.mp (hx.1 j (by simpa [z, e] using hj))).resolve_left e
    have hu (w : ι → Bool) (hw : ∀ j, w j = true → j ∈ s) (b : Bool) (j : ι)
        (hj : update w i b j = true) : j ∈ i :: s := by
      by_cases e : j = i
      · simp [e]
      · exact List.mem_cons.mpr (.inr (hw j (by simpa [e] using hj)))
    have hoff (b : Bool) (hne : b ≠ x i) : f (update z i b) = 0 := by
      by_contra hn
      exact hne (by simpa using congrFun (he _ ⟨hu z hz b, hn⟩) i)
    have hn : coordDiff i f z ≠ 0 := by
      unfold coordDiff
      have hz' : f (update z i (x i)) ≠ 0 := by simpa [z] using hx.2
      cases e : x i with
      | true =>
        rw [hoff false (by simp [e]), sub_zero, ← e]
        exact hz'
      | false =>
        rw [hoff true (by simp [e]), zero_sub, neg_ne_zero, ← e]
        exact hz'
    have uniq (y : ι → Bool)
        (hy : (∀ j, y j = true → j ∈ s) ∧ coordDiff i f y ≠ 0) : y = z := by
      obtain ⟨b, hb⟩ : ∃ b, f (update y i b) ≠ 0 := by
        by_contra! he'
        exact hy.2 (by simp [coordDiff, he'])
      have hev := he _ ⟨hu y hy.1 b, hb⟩
      funext j
      by_cases hj : j = i
      · subst j
        have hyi : y i = false := Bool.eq_false_iff.mpr fun h => hi (hy.1 i h)
        simp [z, hyi]
      · simpa [z, hj] using congrFun hev j
    obtain ⟨hd, hc⟩ := coordDiff_mem_lowDegree h i
    have hrest := ih hs hc (x := z) ⟨hz, hn⟩ uniq
    have hpos : d ≠ 0 := fun h0 => hn (hd h0 z)
    rw [List.length_cons]
    omega

end Cslib.BitString
