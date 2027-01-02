/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Sharp rank bounds for Boolean AND gates

Consider a linear map from Boolean truth tables to matrices over the two-element field.
Suppose affine tables give zero matrices. At each AND gate, require the product matrix
to contribute at most one image dimension beyond the sum of the two parent images.
Then its rank on any table is bounded by the ceiling of the base-two logarithm of the
algebraic degree. A single map at each arity attains the bound on all tables, including
constants and affine tables, for which the bound is zero.

The proof examines products of two elements of the kernel. If their images share a line,
quotienting by that line costs at most one rank and doubles the degree on which the map
vanishes. Otherwise these products vanish on a common hyperplane. That property persists
under multiplication by coordinates, so every matrix has rank at most one in this case.

## Main definitions

* `Cslib.Circuits.Boolean.RankTest.IsAdmissible` records the affine and AND conditions.
* `Cslib.Circuits.Boolean.RankTest.degreeMap` uses one row per power-of-two threshold.

## Main results

* `Cslib.Circuits.Boolean.RankTest.IsAdmissible.finrank_le` bounds the rank on each table.
* `Cslib.Circuits.Boolean.RankTest.degreeMap_isAdmissible` verifies the two conditions.
* `Cslib.Circuits.Boolean.RankTest.finrank_degreeMap` proves simultaneous attainment.

## References

This is an independent formulation. The algebraic degree and its product bound are
`boolAlgDeg` and `boolAlgDeg_mul_le` in `Cslib.BooleanAnalysis.DicksonBent`.
-/

namespace Cslib.Circuits.Boolean.RankTest

open Module Cslib.BooleanAnalysis.DicksonBent

/-- A linear test of Boolean truth tables with a budget of one new image dimension per AND.
The operators have arbitrary domain `V` and finite-dimensional codomain `U`. -/
public structure IsAdmissible {n : ℕ} {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    (M : ((Fin n → ZMod 2) → ZMod 2) →ₗ[ZMod 2] V →ₗ[ZMod 2] U) : Prop where
  /-- Affine functions have zero image. -/
  affine : ∀ f, boolAlgDeg f ≤ 1 → M f = 0
  /-- Quotient the product image by all directions already available from either input. -/
  andGate : ∀ f g,
    finrank (ZMod 2) (((M f).range ⊔ (M g).range).mkQ.comp (M (f * g))).range ≤ 1

/-! ### The column form of the AND condition -/

private abbrev K := ZMod 2

section Columns

variable {R U V : Type*} [CommRing R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private abbrev Pencil (R U V : Type*) [CommRing R] [Algebra K R]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] :=
  R →ₗ[K] V →ₗ[K] U

private def Old (M : Pencil R U V) (f g : R) (z : U) :=
  ∃ v w : V, z = M f v + M g w

/-- In the quotient by the sum of parent images, two nonzero
output columns must be equal. The third disjunct checks their sum. -/
private def Gate (M : Pencil R U V) :=
  ∀ f g : R, ∀ v w : V, Old M f g (M (f * g) v) ∨ Old M f g (M (f * g) w) ∨
    Old M f g (M (f * g) (v + w))

private def Pure (c : V →ₗ[K] K) (A : V →ₗ[K] U) :=
  ∀ v, c v = 0 → A v = 0

private theorem twice (x : U) : x + x = 0 := by
  have h : (1 : K) + 1 = 0 := by decide
  calc
    _ = ((1 : K) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h, zero_smul]

private theorem add_eq_zero_iff_eq {x y : U} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (twice y).symm)
  rintro rfl
  exact twice _

private theorem Pure.values {c : V →ₗ[K] K} {A : V →ₗ[K] U} (p : Pure c A)
    {r : V} (one : c r = 1) (v : V) : A v = 0 ∨ A v = A r := by
  rcases ZMod.eq_zero_or_one (c v) with h | h
  · exact Or.inl (p _ h)
  have := p (v + r) (by rw [map_add, h, one, twice])
  rw [map_add, add_eq_zero_iff_eq] at this
  exact Or.inr this

private theorem Gate.zero {M : Pencil R U V} (gate : Gate M) {f g : R}
    (hf : M f = 0) (hg : M g = 0) (v w : V) :
    M (f * g) v = 0 ∨ M (f * g) w = 0 ∨ M (f * g) v = M (f * g) w := by
  simpa only [Old, hf, hg, LinearMap.zero_apply, zero_add, exists_const, map_add,
    add_eq_zero_iff_eq] using gate f g v w

/-- If the kernel acts nontrivially in two independent directions at g,
there are four different shifts. -/
private def Wide (M : Pencil R U V) (r : V) (g : R) :=
  ∃ k l : R, M k = 0 ∧ M l = 0 ∧ M (g * k) r ≠ 0 ∧ M (g * l) r ≠ 0 ∧
    M (g * k) r ≠ M (g * l) r

private theorem Wide.escape {M : Pencil R U V} {r : V} {g : R} (w : Wide M r g)
    (t x y z : U) : ∃ k : R, M k = 0 ∧ t + M (g * k) r ≠ x ∧
      t + M (g * k) r ≠ y ∧ t + M (g * k) r ≠ z := by
  classical
  obtain ⟨k, l, hk, hl, h₁, h₂, ne⟩ := w
  by_contra! h
  let a := M (g * k) r
  let b := M (g * l) r
  have az : a ≠ 0 := h₁
  have bz : b ≠ 0 := h₂
  have ab : a ≠ b := ne
  have nz : a + b ≠ 0 := mt add_eq_zero_iff_eq.mp ab
  let S : Finset U := {x, y, z}
  have mem (i : R) (hi : M i = 0) : t + M (g * i) r ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun hx => or_iff_not_imp_left.mpr (h i hi hx)
  have t₀ : t ∈ S := by simpa using mem 0 (map_zero _)
  have t₁ : t + a ∈ S := mem k hk
  have t₂ : t + b ∈ S := mem l hl
  have t₃ : t + (a + b) ∈ S := by
    simpa only [mul_add, map_add, LinearMap.add_apply] using mem (k + l) (by simp [hk, hl])
  have sub : ({t, t + a, t + b, t + (a + b)} : Finset U) ⊆ S := by
    simp [Finset.insert_subset_iff, t₀, t₁, t₂, t₃]
  have large : ({t, t + a, t + b, t + (a + b)} : Finset U).card = 4 := by
    have a' : a ≠ a + b := fun e => bz (add_left_cancel (e.symm.trans (add_zero a).symm))
    have b' : b ≠ a + b := fun e => az (add_right_cancel (e.symm.trans (zero_add b).symm))
    simp [Finset.card_insert_of_notMem, ab, a', b', az, bz, nz]
  have small : S.card ≤ 3 := by
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  have := (Finset.card_le_card sub).trans small
  omega

end Columns

section Projection

variable {R U V : Type*} [CommRing R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {U' : Type*} [AddCommGroup U'] [Module K U']

private theorem Gate.project {M : Pencil R U V} (g : Gate M) (q : U →ₗ[K] U') :
    Gate (M.compr₂ q) := by
  intro f h v w
  have lift (z : V) (hz : Old M f h (M (f * h) z)) :
      Old (M.compr₂ q) f h (M.compr₂ q (f * h) z) := by
    obtain ⟨a, b, e⟩ := hz
    exact ⟨a, b, show q (M (f * h) z) = _ from (congrArg q e).trans (map_add ..)⟩
  exact (g f h v w).imp (lift v) (Or.imp (lift w) (lift (v + w)))

private noncomputable def cost (A : V →ₗ[K] U) := finrank K (LinearMap.range A)

private theorem finrank_le_one {A : V →ₗ[K] U} {a : U} (h : ∀ v, A v = 0 ∨ A v = a) :
    cost A ≤ 1 := by
  have sub : LinearMap.range A ≤ Submodule.span K {a} := by
    rintro _ ⟨v, rfl⟩
    rcases h v with h | h
    · rw [h]; exact Submodule.zero_mem _
    rw [h]; exact Submodule.subset_span (Set.mem_singleton_self _)
  apply (Submodule.finrank_mono sub).trans
  simpa using finrank_span_le_card (R := K) ({a} : Set U)

private theorem finrank_le_quotient_add_one [FiniteDimensional K U] (A : V →ₗ[K] U) (a : U) :
    cost A ≤ cost ((Submodule.span K {a}).mkQ.comp A) + 1 := by
  let L := Submodule.span K {a}
  let q := L.mkQ
  let S := LinearMap.range A
  let p := q.comp S.subtype
  have ran : LinearMap.range p ≤ LinearMap.range (q.comp A) := by
    rintro _ ⟨⟨_, v, rfl⟩, rfl⟩
    exact ⟨v, rfl⟩
  have incl : Submodule.map S.subtype (LinearMap.ker p) ≤ L := by
    rintro _ ⟨x, h, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero L).mp (show p x = 0 from h)
  have ker : finrank K (LinearMap.ker p) ≤ 1 := by
    rw [← Submodule.finrank_map_subtype_eq S]
    apply (Submodule.finrank_mono incl).trans
    simpa [L] using finrank_span_le_card (R := K) ({a} : Set U)
  change finrank K S ≤ _
  rw [← p.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono ran) ker

private theorem finrank_zero (U V : Type*) [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] : cost (0 : V →ₗ[K] U) = 0 := by
  rw [cost, LinearMap.range_zero]; simp

end Projection

section Quotient

variable {R U V : Type*} [CommRing R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Rank of a product after removing all directions already supplied by
its two parents. This charges no additional cost for a shared parent. -/
private noncomputable def increment (M : Pencil R U V) (f g : R) :=
  cost (((M f).range ⊔ (M g).range).mkQ.comp (M (f * g)))

private theorem finrank_le_one_iff [FiniteDimensional K U] (A : V →ₗ[K] U) :
    cost A ≤ 1 ↔ ∀ v w, A v = 0 ∨ A w = 0 ∨ A (v + w) = 0 := by
  constructor
  · intro h v w
    by_cases hz : A v = 0
    · exact Or.inl hz
    have sub := (Submodule.span_singleton_le_iff_mem (A v) A.range).mpr ⟨v, rfl⟩
    have e := Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton hz]; exact h)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show A w ∈ Submodule.span K {A v} by
      rw [e]; exact ⟨w, rfl⟩)
    rcases ZMod.eq_zero_or_one a with t | t
    · rw [t, zero_smul] at ha; exact Or.inr (Or.inl ha.symm)
    rw [t, one_smul] at ha
    exact Or.inr (Or.inr (by rw [map_add, add_eq_zero_iff_eq, ha]))
  intro h
  by_cases he : ∃ v, A v ≠ 0
  · obtain ⟨v, hv⟩ := he
    apply finrank_le_one (a := A v)
    intro w
    rcases (h v w).resolve_left hv with hw | hw
    · exact Or.inl hw
    rw [map_add, add_eq_zero_iff_eq] at hw
    exact Or.inr hw.symm
  push Not at he
  exact finrank_le_one (a := 0) (fun v => Or.inl (he v))

private theorem old_iff {M : Pencil R U V} {f g : R} {z : U} :
    Old M f g z ↔ ((M f).range ⊔ (M g).range).mkQ z = 0 := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_sup]
  constructor
  · rintro ⟨v, w, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  rintro ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨v, w, rfl⟩

/-- The column test is equivalent to the numerical rank condition. -/
private theorem gate_iff_finrank_le_one [FiniteDimensional K U] (M : Pencil R U V) :
    Gate M ↔ ∀ f g, increment M f g ≤ 1 := by
  simp only [Gate, increment, finrank_le_one_iff, old_iff, LinearMap.comp_apply]

end Quotient

/-! ### Symmetric bilinear families of maps of rank at most one -/

section CommonFactor

variable {W U V : Type*}
  [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

private def Dep (p q : U) := p = 0 ∨ q = 0 ∨ p = q

private def Cross (p q e f : U) :=
  (e = 0 ∧ f = 0) ∨ (e = q ∧ f = 0) ∨ (e = 0 ∧ f = p)

omit [Module K U] in
private lemma cross {p q e f : U} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (d : Dep e f) (a : Dep (e + p) f) (b : Dep e (f + q)) :
    Cross p q e f := by
  by_cases he : e = 0
  · subst e
    rw [zero_add] at a
    rcases a with h | h | h
    · contradiction
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
  by_cases hf : f = 0
  · subst f
    rw [zero_add] at b
    exact Or.inr (Or.inl ⟨(b.resolve_left he).resolve_left hq, rfl⟩)
  have hef := (d.resolve_left he).resolve_left hf
  subst f
  have h₁ : e + p = 0 := by
    rcases a with h | h | h
    · exact h
    · contradiction
    · exact (hp (add_left_cancel (h.trans (add_zero e).symm))).elim
  have h₂ : e + q = 0 := by
    rcases b with h | h | h
    · contradiction
    · exact h
    · exact (hq (add_left_cancel (h.symm.trans (add_zero e).symm))).elim
  exact (hne (add_left_cancel (h₁.trans h₂.symm))).elim

private lemma opposite {p q e f i j : U} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (e₁ : Cross p q e f) (e₂ : Cross p q i j)
    (h : Dep ((p + e) + (i + 0)) ((0 + f) + (j + q))) :
    (e = q ∧ f = 0 ∧ i = 0 ∧ j = p) ∨ (e = 0 ∧ f = p ∧ i = q ∧ j = 0) := by
  have hn : p + q ≠ 0 := fun h => hne (add_right_cancel (h.trans (twice q).symm))
  have cancel (a b : U) : a + (a + b) = b := by rw [← add_assoc, twice, zero_add]
  rcases e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Dep, add_assoc, twice, hp, hq, hne, hn, cancel] at h ⊢

omit [Module K U] in
private lemma incompatible {p q e f i j k l : U} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (opp : (e = q ∧ f = 0 ∧ i = 0 ∧ j = p) ∨ (e = 0 ∧ f = p ∧ i = q ∧ j = 0))
    (g : Cross p q k l) (d₁ : Dep (k + e) (l + f)) (d₂ : Dep (k + i) (l + j)) :
    k = 0 ∧ l = 0 := by
  rcases g with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  all_goals
    rcases opp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [Dep, hp, hq, Ne.symm hne] at d₁ d₂

variable (beta : W →ₗ[K] W →ₗ[K] V →ₗ[K] U)
  (symm : ∀ x y, beta x y = beta y x)
  (one : ∀ x y v w, beta x y v = 0 ∨ beta x y w = 0 ∨ beta x y v = beta x y w)

include one symm in
private lemma separated (a b c d : W) (v w : V)
    (hp : beta a b v ≠ 0) (hq : beta c d w ≠ 0)
    (hne : beta a b v ≠ beta c d w)
    (ha : beta a b w = 0) (hc : beta c d v = 0) : False := by
  let p := beta a b v
  let q := beta c d w
  have sides (x y z t : W) (h₁ : beta x y = beta a b) (h₂ : beta z t = beta c d) :
      Cross p q (beta x z v) (beta x z w) := by
    apply cross hp hq hne (one x z v w)
    · have h : Dep (beta x (z + y) v) (beta x (z + y) w) := one _ _ _ _
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, ha, add_zero] at h
      exact h
    · have h : Dep (beta z (x + t) v) (beta z (x + t) w) := one _ _ _ _
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h₂, hc, add_zero, symm z x] at h
      exact h
  have e := sides a b d c rfl (symm d c)
  have f := sides b a c d (symm b a) rfl
  have g := sides a b c d rfl rfl
  have h := sides b a d c (symm b a) (symm d c)
  have mix (x y z t : W) :
      Dep ((beta x y v + beta x t v) + (beta y z v + beta z t v))
          ((beta x y w + beta x t w) + (beta y z w + beta z t w)) := by
    have H : Dep (beta (x + z) (y + t) v) (beta (x + z) (y + t) w) := one _ _ _ _
    rw [map_add beta, LinearMap.add_apply] at H
    simp only [map_add, LinearMap.add_apply] at H
    rw [symm y z]
    exact H
  have m := mix a b c d
  rw [hc, ha] at m
  have opp := opposite hp hq hne e f m
  have kg := incompatible hp hq hne opp g
  have km : beta a c v = 0 ∧ beta a c w = 0 := by
    apply kg
    · simpa only [map_add, LinearMap.add_apply, Dep] using one a (c + d) v w
    · simpa only [map_add, LinearMap.add_apply, Dep] using one (a + b) c v w
  have n := mix a b d c
  rw [symm d c, hc, ha] at n
  rcases opposite hp hq hne g h n with H | H
  · exact hq (H.1.symm.trans km.1)
  · obtain ⟨_, he, _, _⟩ := H
    exact hp (he.symm.trans km.2)

include one symm in
private lemma transfer (a b c d : W) (v w : V)
    (hp : beta a b v ≠ 0) (hq : beta c d w ≠ 0)
    (hne : beta a b v ≠ beta c d w)
    (hc : beta c d v = 0) : False := by
  by_cases h : beta a b w = 0
  · exact separated beta symm one a b c d v w hp hq hne h hc
  have h₁ : beta a b (v + w) = 0 := by
    have e := ((one a b v w).resolve_left hp).resolve_left h
    rw [map_add, e, twice]
  have h₂ : beta c d (v + w) = beta c d w := by rw [map_add, hc, zero_add]
  exact separated beta symm one a b c d v (v + w) hp
    (by rwa [h₂]) (by rwa [h₂]) h₁ hc

private lemma indicator (A : V →ₗ[K] U)
    (h : ∀ v w, A v = 0 ∨ A w = 0 ∨ A v = A w) :
    ∃ c : V →ₗ[K] K, ∀ v, c v = 0 → A v = 0 := by
  classical
  let c : V →ₗ[K] K :=
    { toFun := fun v => if A v = 0 then 0 else 1
      map_add' := by
        intro v w
        rw [map_add]
        by_cases hv : A v = 0
        · simp [hv]
        by_cases hw : A w = 0
        · simp [hw]
        have e := ((h v w).resolve_left hv).resolve_left hw
        simp [e, hw, twice]
      map_smul' := by
        intro r v
        rcases ZMod.eq_zero_or_one r with rfl | rfl <;> simp }
  refine ⟨c, ?_⟩
  intro v hv
  by_contra hn
  change (if A v = 0 then (0 : K) else 1) = 0 at hv
  simp [hn] at hv

/-- A symmetric bilinear family of maps of rank at most one either shares an
output line or vanishes on a common hyperplane. -/
private theorem common (beta : W →ₗ[ZMod 2] W →ₗ[ZMod 2] V →ₗ[ZMod 2] U)
    (symm : ∀ x y, beta x y = beta y x)
    (one : ∀ x y v w, beta x y v = 0 ∨ beta x y w = 0 ∨ beta x y v = beta x y w) :
    (∃ a : U, ∀ x y v, beta x y v = 0 ∨ beta x y v = a) ∨
    ∃ c : V →ₗ[ZMod 2] ZMod 2, ∀ x y v, c v = 0 → beta x y v = 0 := by
  by_cases h : ∃ a : U, ∀ x y v, beta x y v = 0 ∨ beta x y v = a
  · exact Or.inl h
  have get (p : U) : ∃ x y v, beta x y v ≠ 0 ∧ beta x y v ≠ p := by
    by_contra hn
    apply h
    refine ⟨p, ?_⟩
    intro x y v
    by_cases h₁ : beta x y v = 0
    · exact Or.inl h₁
    exact Or.inr (Classical.byContradiction fun h₂ => hn ⟨x, y, v, h₁, h₂⟩)
  obtain ⟨a, b, w, hp, _⟩ := get 0
  obtain ⟨c, d, u, hq, hne⟩ := get (beta a b w)
  obtain ⟨l, hl⟩ := indicator (beta a b) (one a b)
  refine Or.inr ⟨l, ?_⟩
  intro x y v hv
  have ha := hl v hv
  have hc : beta c d v = 0 := by
    by_contra hn
    have e := ((one c d v u).resolve_left hn).resolve_left hq
    exact transfer beta symm one c d a b v w hn hp (by rwa [e]) ha
  by_contra hn
  by_cases he : beta x y v = beta a b w
  · exact transfer beta symm one x y c d v u hn hq (by rw [he]; exact Ne.symm hne) hc
  exact transfer beta symm one x y a b v w hn hp he ha

end CommonFactor

/-! ### Multiplication by kernel elements -/

section Stability

variable {R U V : Type*} [CommRing R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {M : Pencil R U V} {c : V →ₗ[K] K} {r : V}

/-- When g has two independent directions, multiplying by g preserves
the same source functional. Varying `k` changes the second parent by
`k + g * k` and leaves its product by `g` unchanged. -/
private theorem Wide.pure (idem : ∀ x : R, x * x = x) (gate : Gate M) (one : c r = 1)
    (base : ∀ x y, M x = 0 → M y = 0 → Pure c (M (x * y)))
    {g f : R} (hg : M g = 0) (wide : Wide M r g) (p : Pure c (M f)) :
    Pure c (M (g * f)) := by
  intro v zero
  let z := M (g * f) v
  by_contra h
  obtain ⟨l, hl, l₁, l₂, _⟩ := wide.escape (M (g * f) r) 0 z z
  let b := M (g * f) r + M (g * l) r
  obtain ⟨k, hk, k₁, k₂, k₃⟩ := wide.escape (M f r) z b (z + b)
  let t := M f r + M (g * k) r
  let F := f + l + (k + g * k)
  have pf : Pure c (M F) := by
    intro w cw
    simp only [F, map_add, LinearMap.add_apply, hk, hl, LinearMap.zero_apply,
      p w cw, base g k hg hk w cw, zero_add]
  have tf : M F r = t := by simp [F, t, hk, hl]
  have old (u : U) (hu : Old M g F u) : u = 0 ∨ u = t := by
    obtain ⟨a, w, eq⟩ := hu
    rw [eq, hg, LinearMap.zero_apply, zero_add, ← tf]
    exact pf.values one w
  have eq : g * F = g * f + g * l := by
    rw [show F = f + l + (k + g * k) from rfl, mul_add, mul_add, mul_add, ← mul_assoc g g, idem,
      twice, add_zero]
  have zv : M (g * F) v = z := by
    rw [eq, map_add, LinearMap.add_apply, base g l hg hl v zero, add_zero]
  have br : M (g * F) r = b := by rw [eq, map_add, LinearMap.add_apply]
  have step := gate g F v r
  rw [map_add (M (g * F)), zv, br] at step
  rcases step with a | a | a
  · exact k₁ ((old _ a).resolve_left h).symm
  · exact k₂ ((old _ a).resolve_left l₁).symm
  · have nz : z + b ≠ 0 := mt add_eq_zero_iff_eq.mp (Ne.symm l₂)
    exact k₃ ((old _ a).resolve_left nz).symm

/-- If two kernel products give different nonzero images then every
kernel element is either wide or a sum of two wide elements. -/
private theorem exists_wide (idem : ∀ x : R, x * x = x)
    (many : ∀ a : U, ∃ x y : R, M x = 0 ∧ M y = 0 ∧
      M (x * y) r ≠ 0 ∧ M (x * y) r ≠ a)
    {g : R} (hg : M g = 0) :
    Wide M r g ∨ ∃ x, M x = 0 ∧ Wide M r x ∧ Wide M r (x + g) := by
  by_cases wg : Wide M r g
  · exact Or.inl wg
  have make {h : R} (hh : M h = 0) (notwide : ¬Wide M r h)
      {k : R} (hk : M k = 0) (hk' : M (h * k) r ≠ 0) :
      ∃ x, M x = 0 ∧ Wide M r x ∧ Wide M r (x + h) := by
    let w := M (h * k) r
    have line (b : R) (hb : M b = 0) : M (h * b) r = 0 ∨ M (h * b) r = w := by
      by_cases zero : M (h * b) r = 0
      · exact Or.inl zero
      exact Or.inr (Classical.byContradiction fun ne => notwide ⟨b, k, hb, hk, zero, hk', ne⟩)
    obtain ⟨a, b, ha, hb, nz, ne⟩ := many w
    have escape : ∃ x, M x = 0 ∧ M (h * x) r ≠ 0 ∧ M (x * b) r ≠ 0 ∧ M (x * b) r ≠ w := by
      by_cases act : M (h * a) r = 0
      · by_cases kn : M (k * b) r = 0 ∨ M (k * b) r = w
        · refine ⟨a + k, by simp [ha, hk], by simp [mul_add, act, hk'], ?_⟩
          rw [add_mul, map_add, LinearMap.add_apply]
          rcases kn with e | e
          · rw [e, add_zero]; exact ⟨nz, ne⟩
          rw [e]
          exact ⟨mt add_eq_zero_iff_eq.mp ne,
            fun e => nz (add_right_cancel (e.trans (zero_add w).symm))⟩
        exact ⟨k, hk, hk', (not_or.mp kn).1, (not_or.mp kn).2⟩
      exact ⟨a, ha, act, nz, ne⟩
    obtain ⟨x, hx, act, outside, diff⟩ := escape
    have wx : M (x * h) r = w := by rw [mul_comm]; exact (line x hx).resolve_left act
    have wh : M ((x + h) * h) r = w := by
      rw [add_mul, map_add, LinearMap.add_apply, wx, show h * h = h from idem h, hh,
        LinearMap.zero_apply, add_zero]
    refine ⟨x, hx, ⟨b, h, hb, hh, outside, by rw [wx]; exact hk', by rw [wx]; exact diff⟩,
      b, h, hb, hh, ?_, by rw [wh]; exact hk', ?_⟩
    · rw [add_mul, map_add, LinearMap.add_apply]
      rcases line b hb with e | e
      · rwa [e, add_zero]
      rw [e]; exact mt add_eq_zero_iff_eq.mp diff
    rw [wh, add_mul, map_add, LinearMap.add_apply]
    rcases line b hb with e | e
    · rwa [e, add_zero]
    rw [e]
    exact fun eq => outside (add_right_cancel (eq.trans (zero_add w).symm))
  right
  by_cases h : ∃ k, M k = 0 ∧ M (g * k) r ≠ 0
  · obtain ⟨k, hk, act⟩ := h
    exact make hg wg hk act
  obtain ⟨x, y, hx, hy, nz, _⟩ := many 0
  have exists_wide : ∃ a, M a = 0 ∧ Wide M r a := by
    by_cases yes : Wide M r x
    · exact ⟨x, hx, yes⟩
    obtain ⟨a, ha, good, _⟩ := make hx yes hy nz
    exact ⟨a, ha, good⟩
  obtain ⟨a, ha, wa⟩ := exists_wide
  refine ⟨a, ha, wa, ?_⟩
  have eq (i : R) (hi : M i = 0) : M ((a + g) * i) r = M (a * i) r := by
    have e : M (g * i) r = 0 := Classical.byContradiction fun z => h ⟨i, hi, z⟩
    rw [add_mul, map_add, LinearMap.add_apply, e, add_zero]
  obtain ⟨i, j, hi, hj, p, q, s⟩ := wa
  exact ⟨i, j, hi, hj, by rwa [eq i hi], by rwa [eq j hj], by rwa [eq i hi, eq j hj]⟩

end Stability

section Dichotomy

variable {R U V : Type*} [CommRing R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private def PairLine (M : Pencil R U V) :=
  ∃ a : U, ∀ x y : R, M x = 0 → M y = 0 → ∀ v, M (x * y) v = 0 ∨ M (x * y) v = a

private def Stable (M : Pencil R U V) :=
  ∃ c : V →ₗ[K] K, ∃ r : V, c r = 1 ∧
    ∀ g f : R, M g = 0 → Pure c (M f) → Pure c (M (g * f))

private theorem dichotomy (idem : ∀ x : R, x * x = x) {M : Pencil R U V} (gate : Gate M) :
    PairLine M ∨ Stable M := by
  let W := LinearMap.ker M
  let B : W →ₗ[K] W →ₗ[K] V →ₗ[K] U :=
    ((LinearMap.mul K R).compl₁₂ W.subtype W.subtype).compr₂ M
  have sym (x y : W) : B x y = B y x := by
    change M (x.val * y.val) = M (y.val * x.val)
    rw [mul_comm]
  have choice := common B sym
    (fun x y => gate.zero (f := x.val) (g := y.val) x.property y.property)
  rcases choice with ⟨a, h⟩ | ⟨c, h⟩
  · exact Or.inl ⟨a, fun x y hx hy => h ⟨x, hx⟩ ⟨y, hy⟩⟩
  by_cases line : PairLine M
  · exact Or.inl line
  have base (x y : R) (hx : M x = 0) (hy : M y = 0) : Pure c (M (x * y)) :=
    h ⟨x, hx⟩ ⟨y, hy⟩
  unfold PairLine at line
  have missing (a : U) : ∃ x y, M x = 0 ∧ M y = 0 ∧ ∃ v, M (x * y) v ≠ 0 ∧ M (x * y) v ≠ a := by
    by_contra! bad
    exact line ⟨a, fun x y hx hy v => or_iff_not_imp_left.mpr (bad x y hx hy v)⟩
  obtain ⟨x, y, hx, hy, r, nz, _⟩ := missing 0
  have one : c r = 1 := (ZMod.eq_zero_or_one _).resolve_left (fun hr => nz (base x y hx hy r hr))
  have many (a : U) : ∃ x y, M x = 0 ∧ M y = 0 ∧ M (x * y) r ≠ 0 ∧ M (x * y) r ≠ a := by
    obtain ⟨j, k, hj, hk, v, nz, ne⟩ := missing a
    have eq := ((base j k hj hk).values one v).resolve_left nz
    exact ⟨j, k, hj, hk, eq ▸ nz, eq ▸ ne⟩
  right
  refine ⟨c, r, one, ?_⟩
  intro g f hg hf
  rcases exists_wide idem many hg with good | ⟨a, ha, wa, wag⟩
  · exact Wide.pure idem gate one base hg good hf
  have ag := Wide.pure idem gate one base (show M (a + g) = 0 by simp [ha, hg]) wag hf
  have af := Wide.pure idem gate one base ha wa hf
  intro v zero
  have q := ag v zero
  rwa [add_mul, map_add, LinearMap.add_apply, af v zero, zero_add] at q

end Dichotomy

/-! ### Doubling the degree threshold -/

section Degree

variable {n : ℕ} {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private abbrev Tables (n : ℕ) := (Fin n → K) → K

private def Kills (M : Pencil (Tables n) U V) (d : ℕ) :=
  ∀ f : Tables n, boolAlgDeg f ≤ d → M f = 0

private def mon (s : Finset (Fin n)) : Tables n := fun x => ∏ i ∈ s, x i

private theorem anf (f : Tables n) : f = ∑ s : Finset (Fin n), boolAnfCoeff f s • mon s := by
  funext x
  rw [Finset.sum_apply]
  exact anf_expansion f x

private theorem Stable.small {M : Pencil (Tables n) U V} (stab : Stable M)
    (aff : Kills M 1) (f : Tables n) : cost (M f) ≤ 1 := by
  obtain ⟨c, r, one, closed⟩ := stab
  have mono (s : Finset (Fin n)) : Pure c (M (mon s)) := by
    induction s using Finset.induction_on with
    | empty =>
      intro v _
      rw [aff (mon ∅) ((boolAlgDeg_monomial ∅).le.trans (by simp))]
      rfl
    | @insert i s hi ih =>
      have e : mon (insert i s) = (fun x : Fin n → K => x i) * mon s := by
        funext x; simp [mon, Finset.prod_insert hi]
      rw [e]
      exact closed _ _ (aff _ (boolAlgDeg_coord_le_one i)) ih
  have p : Pure c (M f) := by
    intro v hv
    rw [anf f, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [map_smul, LinearMap.smul_apply, mono s v hv, smul_zero]
  exact finrank_le_one (p.values one)

private theorem PairLine.double {M : Pencil (Tables n) U V} {D : ℕ} (line : PairLine M)
    (h : Kills M D) : ∃ a : U, Kills (M.compr₂ (Submodule.span K {a}).mkQ) (D + D) := by
  obtain ⟨a, ha⟩ := line
  let L := Submodule.span K {a}
  refine ⟨a, ?_⟩
  intro f hf
  rw [anf f, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_smul]
  by_cases low : s.card ≤ D + D
  · suffices M.compr₂ L.mkQ (mon s) = 0 by rw [this, smul_zero]
    obtain ⟨t, sub, num⟩ := Finset.exists_subset_card_eq (min_le_left s.card D)
    have e : mon s = mon (s \ t) * mon t := by
      funext x
      simp only [mon, Pi.mul_apply]
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset sub]
    rw [e]
    apply LinearMap.ext
    intro v
    change L.mkQ (M _ v) = 0
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    have hh := ha (mon (s \ t)) (mon t)
      (h _ ((boolAlgDeg_monomial _).le.trans (by rw [Finset.card_sdiff_of_subset sub]; omega)))
      (h _ ((boolAlgDeg_monomial _).le.trans (by omega))) v
    rcases hh with hz | he
    · rw [hz]; exact L.zero_mem
    rw [he]; exact Submodule.subset_span (Set.mem_singleton_self _)
  rw [(boolAlgDeg_le_iff f _).mp hf s (lt_of_not_ge low), zero_smul]

private theorem rounds [FiniteDimensional K U] (t : ℕ) (M : Pencil (Tables n) U V)
    (gate : Gate M) (D : ℕ) (pos : 1 ≤ D) (h : Kills M D) (f : Tables n)
    (deg : boolAlgDeg f ≤ 2 ^ t * D) : cost (M f) ≤ t := by
  induction t generalizing U D with
  | zero =>
    rw [pow_zero, one_mul] at deg
    rw [h f deg, finrank_zero]
  | succ t ih =>
    have idem (x : Tables n) : x * x = x := by
      funext i
      change x i * x i = _
      rcases ZMod.eq_zero_or_one (x i) with e | e <;> simp [e]
    rcases dichotomy idem gate with line | stable
    · obtain ⟨a, hh⟩ := line.double h
      apply (finrank_le_quotient_add_one (M f) a).trans
      apply Nat.add_le_add_right
      rw [pow_succ, mul_assoc, two_mul] at deg
      let q := (Submodule.span K {a}).mkQ
      have recBound := ih (M.compr₂ q) (gate.project q) (D + D) (by omega) hh deg
      exact recBound
    exact (stable.small (fun x hx => h x (hx.trans pos)) f).trans (by omega)

end Degree

/-- An admissible test measures at most the ceiling of the base-two logarithm of the
algebraic degree of each truth table. -/
public theorem IsAdmissible.finrank_le {n : ℕ} {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    {M : ((Fin n → ZMod 2) → ZMod 2) →ₗ[ZMod 2] V →ₗ[ZMod 2] U}
    (h : IsAdmissible M) (f : (Fin n → ZMod 2) → ZMod 2) :
    finrank (ZMod 2) (M f).range ≤ Nat.clog 2 (boolAlgDeg f) := by
  apply rounds _ M ((gate_iff_finrank_le_one M).mpr h.andGate) 1 le_rfl h.affine
  rw [mul_one]
  exact Nat.le_pow_clog Nat.one_lt_two _

/-! ### A single map attaining the bound at every table -/

/-- Row `i` tests coefficients of monomials of degree greater than `2 ^ i.val` in the algebraic
normal form. Separate columns for each row allow every active row to vary independently. -/
public noncomputable def degreeMap (n : ℕ) :
    ((Fin n → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
      (Fin n → Finset (Fin n) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun f v i =>
    ∑ s : Finset (Fin n), if 2 ^ i.val < s.card then boolAnfCoeff f s * v i s else 0)
    (by
      intro f g v
      funext i
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split
      · simp [boolAnfCoeff, Finset.sum_add_distrib, add_mul]
      simp)
    (by
      intro a f v
      funext i
      rcases ZMod.eq_zero_or_one a with ha | ha <;> simp [ha, boolAnfCoeff])
    (by
      intro f v w
      funext i
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp [mul_add])
    (by
      intro a f v
      funext i
      rcases ZMod.eq_zero_or_one a with ha | ha <;> simp [ha])

variable {n : ℕ}

private abbrev Rows (n : ℕ) := Fin n → K
private abbrev Cols (n : ℕ) := Fin n → Finset (Fin n) → K

private theorem mem_range_degreeMap_iff (f : Tables n) (y : Rows n) :
    y ∈ (degreeMap n f).range ↔ ∀ i : Fin n, boolAlgDeg f ≤ 2 ^ i.val → y i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i hi
    change (∑ s : Finset (Fin n), if 2 ^ i.val < s.card then boolAnfCoeff f s * v i s else 0) = 0
    apply Finset.sum_eq_zero
    intro s _
    split
    · rename_i hs
      rw [(boolAlgDeg_le_iff _ _).mp hi s hs, zero_mul]
    rfl
  intro h
  have lift (i : Fin n) : ∃ v : Finset (Fin n) → K,
      (∑ s : Finset (Fin n), if 2 ^ i.val < s.card then boolAnfCoeff f s * v s else 0) = y i := by
    by_cases hi : boolAlgDeg f ≤ 2 ^ i.val
    · exact ⟨0, by simp [h i hi]⟩
    rw [boolAlgDeg_le_iff] at hi
    push Not at hi
    obtain ⟨s, hs, ne⟩ := hi
    have ha := (ZMod.eq_zero_or_one _).resolve_left ne
    refine ⟨fun t => if t = s then y i else 0, ?_⟩
    rw [Finset.sum_eq_single s]
    · simp [hs, ha]
    · intro t _ ht; simp [ht]
    simp
  choose v hv using lift
  exact ⟨v, funext hv⟩

private theorem degreeMap_affine (n : ℕ) : Kills (degreeMap n) 1 := by
  intro f hf
  apply LinearMap.ext
  intro v
  funext i
  exact (mem_range_degreeMap_iff f _).mp ⟨v, rfl⟩ i (hf.trans Nat.one_le_two_pow)

private theorem degreeMap_gate (n : ℕ) : Gate (degreeMap n) := by
  intro f g v w
  let k := Nat.clog 2 (max (boolAlgDeg f) (boolAlgDeg g))
  let bit (y : Rows n) := if h : k < n then y ⟨k, h⟩ else 0
  have old (z : Cols n) (hz : bit (degreeMap n (f * g) z) = 0) :
      Old (degreeMap n) f g (degreeMap n (f * g) z) := by
    let y := degreeMap n (f * g) z
    have support (i : Fin n) (hi : max (boolAlgDeg f) (boolAlgDeg g) ≤ 2 ^ i.val) : y i = 0 := by
      have ki : k ≤ i.val := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hi
      rcases ki.eq_or_lt with he | lt
      · have hn : k < n := he.symm ▸ i.isLt
        have e : (⟨k, hn⟩ : Fin n) = i := Fin.ext he
        simpa [bit, hn, e, y] using hz
      have h := Nat.le_pow_clog Nat.one_lt_two (max (boolAlgDeg f) (boolAlgDeg g))
      change max _ _ ≤ 2 ^ k at h
      apply (mem_range_degreeMap_iff (f * g) y).mp ⟨z, rfl⟩ i
      apply (boolAlgDeg_mul_le f g).trans
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
      rw [pow_succ]; omega
    rcases le_total (boolAlgDeg f) (boolAlgDeg g) with le | le
    · rw [max_eq_right le] at support
      obtain ⟨q, hq⟩ := (mem_range_degreeMap_iff g _).mpr support
      exact ⟨0, q, by rw [map_zero, zero_add, hq]⟩
    rw [max_eq_left le] at support
    obtain ⟨q, hq⟩ := (mem_range_degreeMap_iff f _).mpr support
    exact ⟨q, 0, by rw [map_zero, add_zero, hq]⟩
  rcases ZMod.eq_zero_or_one (bit (degreeMap n (f * g) v)) with e | e
  · exact Or.inl (old v e)
  rcases ZMod.eq_zero_or_one (bit (degreeMap n (f * g) w)) with h | h
  · exact Or.inr (Or.inl (old w h))
  right; right; apply old
  rw [map_add]
  by_cases hk : k < n
  · simp only [bit, dite_eq_left hk] at e h ⊢
    rw [Pi.add_apply, e, h, twice]
  simp [bit, hk]

private theorem boolAlgDeg_le_arity (f : Tables n) : boolAlgDeg f ≤ n := by
  apply (boolAlgDeg_le_iff f _).mpr
  intro s hs
  have h : s.card ≤ n := by simpa using Finset.card_le_univ s
  omega

/-- The threshold rows vanish on affine tables. Multiplication can activate at most
one additional row beyond those active in the two factors. -/
public theorem degreeMap_isAdmissible (n : ℕ) : IsAdmissible (degreeMap n) :=
  ⟨degreeMap_affine n, (gate_iff_finrank_le_one _).mp (degreeMap_gate n)⟩

/-- At every arity the same admissible map attains the upper bound on every table. -/
public theorem finrank_degreeMap (f : (Fin n → ZMod 2) → ZMod 2) :
    finrank (ZMod 2) (degreeMap n f).range = Nat.clog 2 (boolAlgDeg f) := by
  apply le_antisymm ((degreeMap_isAdmissible n).finrank_le f)
  let d := Nat.clog 2 (boolAlgDeg f)
  have h : d ≤ n := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((boolAlgDeg_le_arity f).trans Nat.lt_two_pow_self.le)
  let p : (degreeMap n f).range →ₗ[K] (Fin d → K) := {
    toFun := fun y i => y.val (Fin.castLE h i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective p := by
    intro x
    let y : Rows n := fun i => if hi : i.val < d then x ⟨i.val, hi⟩ else 0
    have hy : y ∈ (degreeMap n f).range := by
      apply (mem_range_degreeMap_iff f y).mpr
      intro i hi
      have di : d ≤ i.val := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hi
      simp [y, di.not_gt]
    refine ⟨⟨y, hy⟩, ?_⟩
    funext i
    change y (Fin.castLE h i) = x i
    simp [y, i.isLt]
  simpa [finrank_pi, d] using LinearMap.finrank_le_finrank_of_surjective onto

-- The two-input AND activates exactly the first row.
private example : finrank (ZMod 2) (degreeMap 2 (fun x => x 0 * x 1)).range = 1 := by
  have h : boolAlgDeg (fun x : Fin 2 → ZMod 2 => x 0 * x 1) = 2 := by
    simpa [Fin.prod_univ_two] using boolAlgDeg_monomial (Finset.univ : Finset (Fin 2))
  rw [finrank_degreeMap, h]
  simpa using Nat.clog_pow 2 1 Nat.one_lt_two

-- Evaluation at zero already detects the constant one, violating the affine condition.
private example :
    ¬ IsAdmissible ((LinearMap.proj (0 : Fin 2 → ZMod 2) :
      ((Fin 2 → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2).smulRight
        (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) := by
  intro h
  have e := h.affine (fun _ => 1) (by rw [boolAlgDeg_const]; decide)
  have bad := LinearMap.congr_fun e 1
  simp at bad

end Cslib.Circuits.Boolean.RankTest
