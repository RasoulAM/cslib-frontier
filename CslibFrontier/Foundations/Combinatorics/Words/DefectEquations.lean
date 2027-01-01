/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# The defect theorem for word equations

A constant-free *word equation* `u = v` over a set of unknowns `Ξ` is a pair of words over `Ξ`; a
*solution* is a word morphism `h` with `h u = h v` ([ChoffrutKarhumaki1997], Section 4.5,
p. 366). The defect theorem for equations (Theorem 4.5, p. 367) says that a nontrivial equation
has rank `r(E) < ‖Ξ‖`, where `r(E)` is the largest rank of the set `h(Ξ)` over all solutions `h`.
We prove this bound solution by solution: for a nontrivial equation `E` and every solution `h`,
the free rank, the prefix rank and the combinatorial rank of `h(Ξ)` are all below `‖Ξ‖`. Either
`h` identifies two unknowns, or `h(Ξ)` is not a code.

We also record the degree computation of Example 4.9 (p. 368): for `X = {b, cab, cabca}` and its
composition `X ∘ X = {cab, (cab)³, (cab)⁵}` with itself, `d(X) = 2` and `d(X ∘ X) = 1`.

## Main definitions

* `Cslib.Combinatorics.Words.WordEquation`: a constant-free word equation over unknowns `Ξ`.
* `Cslib.Combinatorics.Words.WordEquation.IsSolution`: a morphism solving an equation.

## Main results

* `Cslib.Combinatorics.Words.WordEquation.IsSolution.freeRank_lt_card`,
  `Cslib.Combinatorics.Words.WordEquation.IsSolution.prefixRank_lt_card`,
  `Cslib.Combinatorics.Words.WordEquation.IsSolution.combinatorialRank_lt_card`:
  every solution of a nontrivial equation has rank below the number of unknowns.
* `Cslib.Combinatorics.Words.combinatorialRank_b_cab_cabca`: Example 4.9.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Combinatorics.Words

universe u v

/-- A constant-free *word equation* `lhs = rhs` over the unknowns `Ξ`
([ChoffrutKarhumaki1997], Section 4.5, p. 366). -/
structure WordEquation (Ξ : Type u) where
  /-- The left-hand side of the equation. -/
  lhs : List Ξ
  /-- The right-hand side of the equation. -/
  rhs : List Ξ

namespace WordEquation

variable {Ξ : Type u} {β : Type v}

/-- A word morphism `h` is a *solution* of the equation `E` if `h E.lhs = h E.rhs`. -/
@[expose] def IsSolution (E : WordEquation Ξ) (h : Language.Hom Ξ β) : Prop :=
  h E.lhs = h E.rhs

/-- **Defect theorem for equations, solution form** ([ChoffrutKarhumaki1997], Theorem 4.5):
every solution `h` of a nontrivial equation over finitely many unknowns `Ξ` has free rank
`f(h(Ξ)) < ‖Ξ‖`. -/
theorem IsSolution.freeRank_lt_card [Fintype Ξ] [DecidableEq β] {E : WordEquation Ξ}
    {h : Language.Hom Ξ β} (hsol : E.IsSolution h) (hE : E.lhs ≠ E.rhs) :
    freeRank (Finset.univ.image fun x : Ξ => h [x]) < Fintype.card Ξ := by
  set X : Finset (List β) := Finset.univ.image fun x : Ξ => h [x]
  have hX : X.card ≤ Fintype.card Ξ := Finset.card_image_le.trans_eq Finset.card_univ
  by_cases hlet : Function.Injective fun x : Ξ => h [x]
  · refine ((freeRank_lt_card_iff_not_isUniquelyDecodable X).mpr fun hcode => hE ?_).trans_le hX
    refine (injective_hom_iff_isUniquelyDecodable h).mpr ⟨hlet, ?_⟩ hsol
    simpa [X] using hcode
  · refine (freeRank_le_card X).trans_lt (lt_of_le_of_ne hX fun hcard => hlet ?_)
    intro x y hxy
    exact Finset.injOn_of_card_image_eq (hcard.trans Finset.card_univ.symm)
      (Finset.mem_univ x) (Finset.mem_univ y) hxy

/-- **Defect theorem for equations, prefix-rank form** ([ChoffrutKarhumaki1997], Theorem 4.5). -/
theorem IsSolution.prefixRank_lt_card [Fintype Ξ] [DecidableEq β] {E : WordEquation Ξ}
    {h : Language.Hom Ξ β} (hsol : E.IsSolution h) (hE : E.lhs ≠ E.rhs) :
    prefixRank (Finset.univ.image fun x : Ξ => h [x]) < Fintype.card Ξ :=
  (prefixRank_le_freeRank _).trans_lt (hsol.freeRank_lt_card hE)

/-- **Defect theorem for equations, combinatorial-rank form** ([ChoffrutKarhumaki1997],
Theorem 4.5): every solution `h` of a nontrivial equation has degree `d(h(Ξ)) < ‖Ξ‖`. -/
theorem IsSolution.combinatorialRank_lt_card [Fintype Ξ] [DecidableEq β] {E : WordEquation Ξ}
    {h : Language.Hom Ξ β} (hsol : E.IsSolution h) (hE : E.lhs ≠ E.rhs) :
    combinatorialRank (Finset.univ.image fun x : Ξ => h [x]) < Fintype.card Ξ :=
  (combinatorialRank_le_prefixRank _).trans_lt (hsol.prefixRank_lt_card hE)

/-- Non-vacuity witness: `xy = yx` is nontrivial and `x, y ↦ a` solves it. -/
private example :
    let E : WordEquation (Fin 2) := ⟨[0, 1], [1, 0]⟩
    E.IsSolution (Language.Hom.lift fun _ : Fin 2 => [()]) ∧ E.lhs ≠ E.rhs := by
  refine ⟨?_, by decide⟩
  simp [IsSolution, Language.Hom.lift_eq_flatMap]

end WordEquation

/-- **Example 4.9** ([ChoffrutKarhumaki1997], p. 368). Over the alphabet `Fin 3` with `a = 0`,
`b = 1`, `c = 2`, let `h` be the morphism `a ↦ b`, `b ↦ cab`, `c ↦ cabca`, so that `h(Σ)` is
`X = {b, cab, cabca}` and `h(h(Σ))` is the composition `X ∘ X = {cab, (cab)³, (cab)⁵}`. Then
`d(X) = 2` and `d(X ∘ X) = 1`. -/
theorem combinatorialRank_b_cab_cabca :
    let h : Language.Hom (Fin 3) (Fin 3) := Language.Hom.lift fun
      | 0 => [1]
      | 1 => [2, 0, 1]
      | 2 => [2, 0, 1, 2, 0]
    combinatorialRank (Finset.univ.image fun a => h [a]) = 2 ∧
      combinatorialRank (Finset.univ.image fun a => h (h [a])) = 1 := by
  intro h
  have himg : Finset.univ.image (fun a => h [a]) = {[1], [2, 0, 1], [2, 0, 1, 2, 0]} := by
    decide
  have himg2 : Finset.univ.image (fun a => h (h [a])) =
      {[2, 0, 1], [2, 0, 1, 2, 0, 1, 2, 0, 1], [2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]} := by
    decide
  have mem (F : Finset (List (Fin 3))) (L : List (List (Fin 3))) (hL : ∀ y ∈ L, y ∈ F) :
      L.flatten ∈ (KStar.kstar (α := Language (Fin 3)) (F : Set (List (Fin 3))) :
        Set (List (Fin 3))) :=
    ⟨L, rfl, fun y hy => Finset.mem_coe.mpr (hL y hy)⟩
  rw [himg, himg2]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine (combinatorialRank_le (F := {[1], [2, 0]}) ?_).trans (by decide)
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem _ [[1]] (by decide)
    · exact mem _ [[2, 0], [1]] (by decide)
    · exact mem _ [[2, 0], [1], [2, 0]] (by decide)
  · rw [le_combinatorialRank_iff]
    intro F hXF
    by_contra hlt
    exact absurd (comm_of_subset_kstar_card_le_one hXF (by omega) (u := [1]) (v := [2, 0, 1])
      (by decide) (by decide)) (by decide)
  · refine (combinatorialRank_le (F := {[2, 0, 1]}) ?_).trans (by decide)
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem _ [[2, 0, 1]] (by decide)
    · exact mem _ (List.replicate 3 [2, 0, 1]) (by decide)
    · exact mem _ (List.replicate 5 [2, 0, 1]) (by decide)
  · rw [le_combinatorialRank_iff]
    intro F hXF
    by_contra hlt
    obtain ⟨L, hL, hLF⟩ := hXF (Finset.mem_coe.mpr (by decide : [2, 0, 1] ∈
      ({[2, 0, 1], [2, 0, 1, 2, 0, 1, 2, 0, 1], [2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]} :
        Finset (List (Fin 3)))))
    have hF : F = ∅ := Finset.card_eq_zero.mp (by omega)
    cases L with
    | nil => exact absurd hL (by decide)
    | cons y _ => exact Finset.notMem_empty y (hF ▸ Finset.mem_coe.mp (hLF y (.head _)))

end Cslib.Combinatorics.Words
