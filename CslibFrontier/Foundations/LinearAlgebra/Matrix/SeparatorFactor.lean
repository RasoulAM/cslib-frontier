/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, separator factorizations and rank bounds)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Fintype.ScopedTensor
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Fintype.Assignment
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Open-variable separator factorization and matrix rank bounds

Given a bipartition of exterior sites into `X` and `Y`, a finite separator `B` with coordinate
alphabets `A : ι → Type*`, and disjoint interior sites `I₁` and `I₂`, summing out the hidden sites
`B ∪ (I₁ ∪ I₂)` of a product of two local weights (or two local-constraint groups sharing only
separator sites `B`) factors across the separator assignment space `S = (i : B) → A i` of
cardinality `∏ i ∈ B, Fintype.card (A i)` (equal to `1` when `B = ∅`):

`F(x, y) = ∑ s : (i : B) → A i, L(x, s) * R(s, y)`.

Closing the exterior variables `X` and `Y` recovers the scalar separator sum
`∑ s, (∑ x, L(x, s)) * (∑ y, R(s, y))`. The relational analogue gives
`(∃ h, P₁(x, h) ∧ P₂(h, y)) ↔ ∃ s, (∃ u₁, P₁(x, s, u₁)) ∧ (∃ u₂, P₂(s, y, u₂))`.

When a matrix `M : Matrix X Y R` factors as `L * R'` through a finite state space `S`, its column
space lies in the span of the columns of `L`, bounding `M.rank ≤ Fintype.card S` over any
commutative semiring with the strong rank condition (in particular any field) without assuming `X`
or `Y` is finite (`Cslib.ForMathlib.Matrix.rank_mul_le_card`, `rank_le_card_of_eq_sum_mul`). When
the factors are nonnegative, the factorization also witnesses `Matrix.HasNonnegFactorization S` and
bounds `M.nonnegRank ≤ Fintype.card S`.

## Main results

* `Cslib.ForMathlib.Matrix.rank_le_card_of_eq_sum_mul`: matrix rank bound from an explicit
  separator sum `M x y = ∑ s, L x s * R' s y`.
* `Cslib.ForMathlib.Matrix.sum_separator_factor`: open-variable separator factorization over any
  semiring and dependent finite alphabets.
* `Cslib.ForMathlib.Matrix.exists_separator_factor`: relational open-variable separator
  factorization.
* `Cslib.ForMathlib.Matrix.sum_prod_separator_factor`: open-variable factorization for two
  disjoint groups of local constraints over a commutative semiring sharing only separator sites
  `B`, together with exterior-variable closure (`sum_sum_prod_separator_factor`), relational
  satisfiability (`exists_forall_separator_factor`), ordinary matrix rank
  (`rank_openConstraintTable_le`), and nonnegative factorization
  (`hasNonnegFactorization_openConstraintTable`).
* `Cslib.ForMathlib.Matrix.marginal_mul_separator_factor`: `ScopedTensor.marginal` separator
  factorization for two local weights whose scopes `S₁`, `S₂` cover `U` and meet only inside
  separator `B`, over any semiring and arbitrary dependent finite alphabets (including empty
  alphabets, with no `Inhabited` instance).
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section RankBounds

variable {X Y S R : Type*}

/-- **Separator-sum rank bound.** Any matrix `M x y = ∑ s : S, L x s * R' s y` over a commutative
semiring with the strong rank condition has rank at most `|S|`. -/
theorem rank_le_card_of_eq_sum_mul [Fintype S] [CommSemiring R] [StrongRankCondition R]
    {M : Matrix X Y R} (L : X → S → R) (R' : S → Y → R)
    (hM : ∀ x y, M x y = ∑ s : S, L x s * R' s y) :
    M.rank ≤ Fintype.card S := by
  rw [show M = Matrix.of L * Matrix.of R' from Matrix.ext fun x y => by
    simp [Matrix.mul_apply, hM x y]]
  exact rank_mul_le_card (Matrix.of L) (Matrix.of R')

end RankBounds

section OpenSeparator

variable {ι R : Type*} [DecidableEq ι]

private lemma piFinsetUnion_split_left (A : ι → Type*) {B I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (s : (i : B) → A i) (u₁ : (i : I₁) → A i) (u₂ : (i : I₂) → A i) :
    (fun i : B => Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂))
      ⟨i.val, Finset.mem_union_left _ i.property⟩) = s :=
  funext fun i => Equiv.piFinsetUnion_left A hBI i.property _

private lemma piFinsetUnion_split_mid (A : ι → Type*) {B I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (s : (i : B) → A i) (u₁ : (i : I₁) → A i) (u₂ : (i : I₂) → A i) :
    (fun i : I₁ => Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂))
      ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_left _ i.property)⟩) = u₁ :=
  funext fun i => (Equiv.piFinsetUnion_right A hBI (Finset.mem_union_left _ i.property) _).trans
    (Equiv.piFinsetUnion_left A hI i.property _)

private lemma piFinsetUnion_split_right (A : ι → Type*) {B I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (s : (i : B) → A i) (u₁ : (i : I₁) → A i) (u₂ : (i : I₂) → A i) :
    (fun i : I₂ => Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂))
      ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_right _ i.property)⟩) = u₂ :=
  funext fun i => (Equiv.piFinsetUnion_right A hBI (Finset.mem_union_right _ i.property) _).trans
    (Equiv.piFinsetUnion_right A hI i.property _)

/-- **Open-variable separator factorization.** Summing a product of two local weights over
disjoint separator sites `B` and interior sites `I₁`, `I₂` (while keeping exterior assignments `x`
and `y` free) factors through the separator assignment type `(i : B) → A i`. -/
theorem sum_separator_factor [NonUnitalNonAssocSemiring R] (A : ι → Type*) [∀ i, Fintype (A i)]
    {X Y B I₁ I₂ : Finset ι} (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (w₁ : ((i : X) → A i) → ((i : B) → A i) → ((i : I₁) → A i) → R)
    (w₂ : ((i : B) → A i) → ((i : Y) → A i) → ((i : I₂) → A i) → R)
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    ∑ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
        w₁ x (fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩)
             (fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_left _ i.property)⟩) *
        w₂ (fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩) y
             (fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_right _ i.property)⟩) =
      ∑ s : (i : B) → A i, (∑ u₁, w₁ x s u₁) * ∑ u₂, w₂ s y u₂ := by
  rw [← (Equiv.piFinsetUnion A hBI).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Cslib.ForMathlib.Fintype.sum_piFinsetUnion_mul A hI fun u₁ u₂ => ?_
  rw [piFinsetUnion_split_left, piFinsetUnion_split_mid, piFinsetUnion_split_right]

/-- **Relational open-variable separator factorization.** Existential projection of two local
predicates over disjoint separator sites `B` and interior sites `I₁`, `I₂` factors through an
existential separator state `s : (i : B) → A i`. -/
theorem exists_separator_factor (A : ι → Type*) {X Y B I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (P₁ : ((i : X) → A i) → ((i : B) → A i) → ((i : I₁) → A i) → Prop)
    (P₂ : ((i : B) → A i) → ((i : Y) → A i) → ((i : I₂) → A i) → Prop)
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    (∃ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
        P₁ x (fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩)
             (fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_left _ i.property)⟩) ∧
        P₂ (fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩) y
             (fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_right _ i.property)⟩)) ↔
      ∃ s : (i : B) → A i, (∃ u₁, P₁ x s u₁) ∧ ∃ u₂, P₂ s y u₂ := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩,
      ⟨fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_left _ i.property)⟩, h₁⟩,
      ⟨fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_right _ i.property)⟩, h₂⟩⟩
  · rintro ⟨s, ⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩
    refine ⟨Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂)), ?_, ?_⟩
    · rwa [piFinsetUnion_split_left, piFinsetUnion_split_mid]
    · rwa [piFinsetUnion_split_left, piFinsetUnion_split_right]

section LocalConstraints

variable {γ : Type*}

private lemma subset_total_of_subset {U W B I J S : Finset ι} (hWU : W ⊆ U) (hIJ : I ⊆ J)
    (hS : S ⊆ W ∪ (B ∪ I)) : S ⊆ U ∪ (B ∪ J) := fun i hi => by
  rcases Finset.mem_union.mp (hS hi) with hiW | hiBI
  · exact Finset.mem_union_left _ (hWU hiW)
  · rcases Finset.mem_union.mp hiBI with hiB | hiI
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hiB)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hIJ hiI))

private lemma restrict_glue (A : ι → Type*) {U W B I J S : Finset ι}
    (hExtInt : Disjoint U (B ∪ J)) (hBJ : Disjoint B J)
    (hW : Disjoint W (B ∪ I)) (hBI : Disjoint B I)
    (hWU : W ⊆ U) (hIJ : I ⊆ J) (hS : S ⊆ W ∪ (B ∪ I))
    (ext : (i : U) → A i) (w : (i : W) → A i)
    (hw : ∀ i : W, ext ⟨i.val, hWU i.property⟩ = w i)
    (int : (i : J) → A i) (u : (i : I) → A i)
    (hu : ∀ i : I, int ⟨i.val, hIJ i.property⟩ = u i)
    (s : (i : B) → A i) :
    (fun i : S =>
        Equiv.piFinsetUnion A hExtInt (ext, Equiv.piFinsetUnion A hBJ (s, int))
          ⟨i.val, subset_total_of_subset hWU hIJ hS i.property⟩) =
      fun i : S =>
        Equiv.piFinsetUnion A hW (w, Equiv.piFinsetUnion A hBI (s, u)) ⟨i.val, hS i.property⟩ := by
  funext ⟨v, hv⟩
  rcases Finset.mem_union.mp (hS hv) with hvW | hvBI
  · rw [Equiv.piFinsetUnion_left A hExtInt (hWU hvW), hw ⟨v, hvW⟩,
      Equiv.piFinsetUnion_left A hW hvW]
  · rcases Finset.mem_union.mp hvBI with hvB | hvI
    · rw [Equiv.piFinsetUnion_right A hExtInt (Finset.mem_union_left _ hvB),
        Equiv.piFinsetUnion_left A hBJ hvB, Equiv.piFinsetUnion_right A hW hvBI,
        Equiv.piFinsetUnion_left A hBI hvB]
    · rw [Equiv.piFinsetUnion_right A hExtInt (Finset.mem_union_right B (hIJ hvI)),
        Equiv.piFinsetUnion_right A hBJ (hIJ hvI), hu ⟨v, hvI⟩,
        Equiv.piFinsetUnion_right A hW hvBI, Equiv.piFinsetUnion_right A hBI hvI]

private lemma restrict_glue_left (A : ι → Type*) {X Y B I₁ I₂ S : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (hX : Disjoint X (B ∪ I₁)) (hBI₁ : Disjoint B I₁) (hS : S ⊆ X ∪ (B ∪ I₁))
    (x : (i : X) → A i) (y : (i : Y) → A i) (s : (i : B) → A i)
    (u₁ : (i : I₁) → A i) (u₂ : (i : I₂) → A i) :
    (fun i : S =>
        Equiv.piFinsetUnion A hExtInt
          (Equiv.piFinsetUnion A hXY (x, y),
            Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂)))
          ⟨i.val, subset_total_of_subset Finset.subset_union_left
            Finset.subset_union_left hS i.property⟩) =
      fun i : S =>
        Equiv.piFinsetUnion A hX
          (x, Equiv.piFinsetUnion A hBI₁ (s, u₁)) ⟨i.val, hS i.property⟩ :=
  restrict_glue A hExtInt hBI hX hBI₁ Finset.subset_union_left Finset.subset_union_left hS
    (Equiv.piFinsetUnion A hXY (x, y)) x (fun i => Equiv.piFinsetUnion_left A hXY i.property _)
    (Equiv.piFinsetUnion A hI (u₁, u₂)) u₁ (fun i => Equiv.piFinsetUnion_left A hI i.property _) s

private lemma restrict_glue_right (A : ι → Type*) {X Y B I₁ I₂ S : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (hY : Disjoint Y (B ∪ I₂)) (hBI₂ : Disjoint B I₂) (hS : S ⊆ Y ∪ (B ∪ I₂))
    (x : (i : X) → A i) (y : (i : Y) → A i) (s : (i : B) → A i)
    (u₁ : (i : I₁) → A i) (u₂ : (i : I₂) → A i) :
    (fun i : S =>
        Equiv.piFinsetUnion A hExtInt
          (Equiv.piFinsetUnion A hXY (x, y),
            Equiv.piFinsetUnion A hBI (s, Equiv.piFinsetUnion A hI (u₁, u₂)))
          ⟨i.val, subset_total_of_subset Finset.subset_union_right
            Finset.subset_union_right hS i.property⟩) =
      fun i : S =>
        Equiv.piFinsetUnion A hY
          (y, Equiv.piFinsetUnion A hBI₂ (s, u₂)) ⟨i.val, hS i.property⟩ :=
  restrict_glue A hExtInt hBI hY hBI₂ Finset.subset_union_right Finset.subset_union_right hS
    (Equiv.piFinsetUnion A hXY (x, y)) y (fun i => Equiv.piFinsetUnion_right A hXY i.property _)
    (Equiv.piFinsetUnion A hI (u₁, u₂)) u₂ (fun i => Equiv.piFinsetUnion_right A hI i.property _) s

private lemma piFinsetUnion_split_eq (A : ι → Type*) {B I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i) :
    h = Equiv.piFinsetUnion A hBI
      (fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩,
        Equiv.piFinsetUnion A hI
          (fun i => h ⟨i.val, Finset.mem_union_right _ (Finset.mem_union_left _ i.property)⟩,
           fun i => h ⟨i.val, Finset.mem_union_right _
             (Finset.mem_union_right _ i.property)⟩)) := by
  funext ⟨v, hv⟩
  rcases Finset.mem_union.mp hv with hvB | hvI
  · rw [Equiv.piFinsetUnion_left A hBI hvB]
  · rcases Finset.mem_union.mp hvI with hvI₁ | hvI₂
    · rw [Equiv.piFinsetUnion_right A hBI hvI, Equiv.piFinsetUnion_left A hI hvI₁]
    · rw [Equiv.piFinsetUnion_right A hBI hvI, Equiv.piFinsetUnion_right A hI hvI₂]

/-- **Open-variable separator factorization for local constraints.** For two disjoint finite groups
`C₁`, `C₂` of local constraints over a commutative semiring whose scopes lie in `X ∪ (B ∪ I₁)`
and `Y ∪ (B ∪ I₂)` respectively (so they share only separator sites `B`), summing over hidden
assignments `B ∪ (I₁ ∪ I₂)` while keeping `x : (i : X) → A i` and `y : (i : Y) → A i` free
factors across `s : (i : B) → A i`. -/
theorem sum_prod_separator_factor [CommSemiring R] [DecidableEq γ] (A : ι → Type*)
    [∀ i, Fintype (A i)] {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → R)
    {C₁ C₂ : Finset γ} (hC : Disjoint C₁ C₂)
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂))
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    let hX : Disjoint X (B ∪ I₁) :=
      (hExtInt.mono_left Finset.subset_union_left).mono_right
        (Finset.union_subset_union_right Finset.subset_union_left)
    let hY : Disjoint Y (B ∪ I₂) :=
      (hExtInt.mono_left Finset.subset_union_right).mono_right
        (Finset.union_subset_union_right Finset.subset_union_right)
    let hBI₁ : Disjoint B I₁ := hBI.mono_right Finset.subset_union_left
    let hBI₂ : Disjoint B I₂ := hBI.mono_right Finset.subset_union_right
    (∑ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
        ∏ c ∈ C₁ ∪ C₂,
          if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
            weight c fun i =>
              Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY (x, y), h)
                ⟨i.val, hc i.property⟩
          else 0) =
      ∑ s : (i : B) → A i,
        (∑ u₁ : (i : I₁) → A i, ∏ c ∈ C₁,
          if hc : scope c ⊆ X ∪ (B ∪ I₁) then
            weight c fun i =>
              Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁))
                ⟨i.val, hc i.property⟩
          else 0) *
        ∑ u₂ : (i : I₂) → A i, ∏ c ∈ C₂,
          if hc : scope c ⊆ Y ∪ (B ∪ I₂) then
            weight c fun i =>
              Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂))
                ⟨i.val, hc i.property⟩
          else 0 := by
  intro hX hY hBI₁ hBI₂
  let w₁ (x : (i : X) → A i) (s : (i : B) → A i) (u₁ : (i : I₁) → A i) : R :=
    ∏ c ∈ C₁, if hc : scope c ⊆ X ∪ (B ∪ I₁) then
      weight c fun i =>
        Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁)) ⟨i.val, hc i.property⟩
    else 0
  let w₂ (s : (i : B) → A i) (y : (i : Y) → A i) (u₂ : (i : I₂) → A i) : R :=
    ∏ c ∈ C₂, if hc : scope c ⊆ Y ∪ (B ∪ I₂) then
      weight c fun i =>
        Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂)) ⟨i.val, hc i.property⟩
    else 0
  rw [← sum_separator_factor A hI hBI w₁ w₂ x y]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_union hC]
  have hrecon := piFinsetUnion_split_eq A hI hBI h
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c hc => ?_)
    (Finset.prod_congr rfl fun c hc => ?_)
  · have hsub₁ := h₁ c hc
    have hsub := subset_total_of_subset (Finset.subset_union_left (s₂ := Y))
      (Finset.subset_union_left (s₂ := I₂)) hsub₁
    simp only [hsub, hsub₁, ↓reduceDIte]
    conv_lhs => rw [hrecon]
    rw [restrict_glue_left A hXY hI hBI hExtInt hX hBI₁ hsub₁]
  · have hsub₂ := h₂ c hc
    have hsub := subset_total_of_subset (Finset.subset_union_right (s₁ := X))
      (Finset.subset_union_right (s₁ := I₁)) hsub₂
    simp only [hsub, hsub₂, ↓reduceDIte]
    conv_lhs => rw [hrecon]
    rw [restrict_glue_right A hXY hI hBI hExtInt hY hBI₂ hsub₂]

/-- **Closing exterior variables.** Summing the open-variable separator factorization over `(x, y)`
recovers the closed scalar separator contraction `∑ s, (∑ x, L x s) * (∑ y, R s y)`. -/
theorem sum_sum_prod_separator_factor [CommSemiring R] [DecidableEq γ] (A : ι → Type*)
    [∀ i, Fintype (A i)] {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → R)
    {C₁ C₂ : Finset γ} (hC : Disjoint C₁ C₂)
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂)) :
    let hX : Disjoint X (B ∪ I₁) :=
      (hExtInt.mono_left Finset.subset_union_left).mono_right
        (Finset.union_subset_union_right Finset.subset_union_left)
    let hY : Disjoint Y (B ∪ I₂) :=
      (hExtInt.mono_left Finset.subset_union_right).mono_right
        (Finset.union_subset_union_right Finset.subset_union_right)
    let hBI₁ : Disjoint B I₁ := hBI.mono_right Finset.subset_union_left
    let hBI₂ : Disjoint B I₂ := hBI.mono_right Finset.subset_union_right
    (∑ z : (i : ↥((X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)))) → A i,
        ∏ c ∈ C₁ ∪ C₂,
          if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
            weight c fun i => z ⟨i.val, hc i.property⟩
          else 0) =
      ∑ s : (i : B) → A i,
        (∑ x : (i : X) → A i, ∑ u₁ : (i : I₁) → A i, ∏ c ∈ C₁,
          if hc : scope c ⊆ X ∪ (B ∪ I₁) then
            weight c fun i =>
              Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁))
                ⟨i.val, hc i.property⟩
          else 0) *
        (∑ y : (i : Y) → A i, ∑ u₂ : (i : I₂) → A i, ∏ c ∈ C₂,
          if hc : scope c ⊆ Y ∪ (B ∪ I₂) then
            weight c fun i =>
              Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂))
                ⟨i.val, hc i.property⟩
          else 0) := by
  intro hX hY hBI₁ hBI₂
  rw [← (Equiv.piFinsetUnion A hExtInt).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.piFinsetUnion A hXY).sum_comp, Fintype.sum_prod_type]
  simp_rw [sum_prod_separator_factor A hXY hI hBI hExtInt scope weight hC h₁ h₂]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum]

/-- **Relational open-variable separator factorization for local constraints.** -/
theorem exists_forall_separator_factor [DecidableEq γ] (A : ι → Type*)
    {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (rel : ∀ c : γ, ((i : scope c) → A i) → Prop)
    {C₁ C₂ : Finset γ}
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂))
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    let hX : Disjoint X (B ∪ I₁) :=
      (hExtInt.mono_left Finset.subset_union_left).mono_right
        (Finset.union_subset_union_right Finset.subset_union_left)
    let hY : Disjoint Y (B ∪ I₂) :=
      (hExtInt.mono_left Finset.subset_union_right).mono_right
        (Finset.union_subset_union_right Finset.subset_union_right)
    let hBI₁ : Disjoint B I₁ := hBI.mono_right Finset.subset_union_left
    let hBI₂ : Disjoint B I₂ := hBI.mono_right Finset.subset_union_right
    (∃ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
        ∀ c ∈ C₁ ∪ C₂, ∀ hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)),
          rel c fun i =>
            Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY (x, y), h)
              ⟨i.val, hc i.property⟩) ↔
      ∃ s : (i : B) → A i,
        (∃ u₁ : (i : I₁) → A i, ∀ c ∈ C₁, ∀ hc : scope c ⊆ X ∪ (B ∪ I₁),
          rel c fun i =>
            Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁))
              ⟨i.val, hc i.property⟩) ∧
        (∃ u₂ : (i : I₂) → A i, ∀ c ∈ C₂, ∀ hc : scope c ⊆ Y ∪ (B ∪ I₂),
          rel c fun i =>
            Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂))
              ⟨i.val, hc i.property⟩) := by
  intro hX hY hBI₁ hBI₂
  let P₁ (x : (i : X) → A i) (s : (i : B) → A i) (u₁ : (i : I₁) → A i) : Prop :=
    ∀ c ∈ C₁, ∀ hc : scope c ⊆ X ∪ (B ∪ I₁),
      rel c fun i =>
        Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁)) ⟨i.val, hc i.property⟩
  let P₂ (s : (i : B) → A i) (y : (i : Y) → A i) (u₂ : (i : I₂) → A i) : Prop :=
    ∀ c ∈ C₂, ∀ hc : scope c ⊆ Y ∪ (B ∪ I₂),
      rel c fun i =>
        Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂)) ⟨i.val, hc i.property⟩
  rw [← exists_separator_factor A hI hBI P₁ P₂ x y]
  refine exists_congr fun h => ?_
  have hrecon := piFinsetUnion_split_eq A hI hBI h
  constructor
  · intro hall
    refine ⟨fun c hc hsub₁ => ?_, fun c hc hsub₂ => ?_⟩
    · rw [← restrict_glue_left A hXY hI hBI hExtInt hX hBI₁ hsub₁, ← hrecon]
      exact hall c (Finset.mem_union_left _ hc)
        (subset_total_of_subset Finset.subset_union_left Finset.subset_union_left hsub₁)
    · rw [← restrict_glue_right A hXY hI hBI hExtInt hY hBI₂ hsub₂, ← hrecon]
      exact hall c (Finset.mem_union_right _ hc)
        (subset_total_of_subset Finset.subset_union_right Finset.subset_union_right hsub₂)
  · rintro ⟨hl, hr⟩ c hc hsub
    rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · conv_rhs => rw [hrecon]
      rw [restrict_glue_left A hXY hI hBI hExtInt hX hBI₁ (h₁ c hc₁)]
      exact hl c hc₁ (h₁ c hc₁)
    · conv_rhs => rw [hrecon]
      rw [restrict_glue_right A hXY hI hBI hExtInt hY hBI₂ (h₂ c hc₂)]
      exact hr c hc₂ (h₂ c hc₂)

/-- **Matrix rank bound for an open-variable local-constraint table.** Over any commutative
semiring with the strong rank condition (in particular any field), the open-variable matrix across
separator `B` has rank at most `∏ i ∈ B, Fintype.card (A i)` (equal to `1` when `B = ∅`). -/
theorem rank_openConstraintTable_le [CommSemiring R] [StrongRankCondition R] [DecidableEq γ]
    (A : ι → Type*) [∀ i, Fintype (A i)] {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → R)
    {C₁ C₂ : Finset γ} (hC : Disjoint C₁ C₂)
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂)) :
    (Matrix.of fun (x : (i : X) → A i) (y : (i : Y) → A i) =>
        ∑ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
          ∏ c ∈ C₁ ∪ C₂,
            if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
              weight c fun i =>
                Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY (x, y), h)
                  ⟨i.val, hc i.property⟩
            else 0).rank ≤
      ∏ i ∈ B, Fintype.card (A i) := by
  have hcard : Fintype.card ((i : B) → A i) = ∏ i ∈ B, Fintype.card (A i) := by
    rw [Fintype.card_pi]
    exact Finset.prod_coe_sort B fun i => Fintype.card (A i)
  rw [← hcard]
  exact rank_le_card_of_eq_sum_mul _ _ fun x y =>
    sum_prod_separator_factor A hXY hI hBI hExtInt scope weight hC h₁ h₂ x y

/-- **Nonnegative factorization for an open-variable local-constraint table.** When every local
factor weight is nonnegative in an ordered commutative semiring (such as `ℝ` or `ℕ`), the
open-variable matrix admits a `Matrix.HasNonnegFactorization` through `(i : B) → A i`, bounding
its nonnegative rank by `∏ i ∈ B, Fintype.card (A i)`. -/
theorem hasNonnegFactorization_openConstraintTable [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [DecidableEq γ] (A : ι → Type*) [∀ i, Fintype (A i)]
    {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂) (hBI : Disjoint B (I₁ ∪ I₂))
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → R)
    {C₁ C₂ : Finset γ} (hC : Disjoint C₁ C₂)
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂))
    (hnonneg : ∀ c ∈ C₁ ∪ C₂, ∀ τ, 0 ≤ weight c τ) :
    (Matrix.of fun (x : (i : X) → A i) (y : (i : Y) → A i) =>
        ∑ h : (i : ↥(B ∪ (I₁ ∪ I₂))) → A i,
          ∏ c ∈ C₁ ∪ C₂,
            if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
              weight c fun i =>
                Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY (x, y), h)
                  ⟨i.val, hc i.property⟩
            else 0).HasNonnegFactorization ((i : B) → A i) := by
  let hX : Disjoint X (B ∪ I₁) :=
    (hExtInt.mono_left Finset.subset_union_left).mono_right
      (Finset.union_subset_union_right Finset.subset_union_left)
  let hY : Disjoint Y (B ∪ I₂) :=
    (hExtInt.mono_left Finset.subset_union_right).mono_right
      (Finset.union_subset_union_right Finset.subset_union_right)
  let hBI₁ : Disjoint B I₁ := hBI.mono_right Finset.subset_union_left
  let hBI₂ : Disjoint B I₂ := hBI.mono_right Finset.subset_union_right
  refine ⟨Matrix.of fun x s => ∑ u₁ : (i : I₁) → A i, ∏ c ∈ C₁,
      if hc : scope c ⊆ X ∪ (B ∪ I₁) then
        weight c fun i =>
          Equiv.piFinsetUnion A hX (x, Equiv.piFinsetUnion A hBI₁ (s, u₁)) ⟨i.val, hc i.property⟩
      else 0,
    Matrix.of fun s y => ∑ u₂ : (i : I₂) → A i, ∏ c ∈ C₂,
      if hc : scope c ⊆ Y ∪ (B ∪ I₂) then
        weight c fun i =>
          Equiv.piFinsetUnion A hY (y, Equiv.piFinsetUnion A hBI₂ (s, u₂)) ⟨i.val, hc i.property⟩
      else 0,
    fun x s => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun c hc => by
      split_ifs
      · exact hnonneg c (Finset.mem_union_left _ hc) _
      · exact le_rfl,
    fun s y => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun c hc => by
      split_ifs
      · exact hnonneg c (Finset.mem_union_right _ hc) _
      · exact le_rfl,
    Matrix.ext fun x y => by
      simpa only [Matrix.mul_apply, Matrix.of_apply] using
        (sum_prod_separator_factor A hXY hI hBI hExtInt scope weight hC h₁ h₂ x y).symm⟩

end LocalConstraints

section ScopedTensorBridge

open Cslib.BitString

private lemma marginal_eq_sum_sdiff [AddCommMonoid R] (A : ι → Type*) [∀ i, Fintype (A i)]
    {s t u : Finset ι} (hd : Disjoint u t) (hu : u ∪ t = s)
    (f : ((i : s) → A i) → R) (x : (i : t) → A i) :
    ScopedTensor.marginal A (Finset.subset_union_right.trans hu.le) f x =
      ∑ y : (i : u) → A i, f fun i =>
        Equiv.piFinsetUnion A hd (y, x) ⟨i.val, hu.symm ▸ i.property⟩ := by
  subst hu
  exact ScopedTensor.marginal_eq_sum A hd f x

private lemma piFinsetUnion_restrict_side (A : ι → Type*) {U S W B I J E : Finset ι}
    (hdisj : Disjoint (B ∪ J) E) (hu : (B ∪ J) ∪ E = U)
    (hd : Disjoint I (W ∪ B)) (huS : I ∪ (W ∪ B) = S) (hWB : Disjoint W B)
    (hS : S ⊆ U) (hWE : W ⊆ E) (hIJ : I ⊆ J)
    (e : (i : E) → A i) (w : (i : W) → A i) (hw : ∀ i : W, e ⟨i.val, hWE i.property⟩ = w i)
    (h : (i : ↥(B ∪ J)) → A i) :
    (Finset.restrict₂ hS fun i : U =>
        Equiv.piFinsetUnion A hdisj (h, e) ⟨i.val, hu.symm ▸ i.property⟩) =
      fun i : S => Equiv.piFinsetUnion A hd
        (fun j => h ⟨j.val, Finset.mem_union_right _ (hIJ j.property)⟩,
          Equiv.piFinsetUnion A hWB (w, fun j => h ⟨j.val, Finset.mem_union_left _ j.property⟩))
        ⟨i.val, huS.symm ▸ i.property⟩ := by
  funext ⟨v, hv⟩
  dsimp only [Finset.restrict₂]
  by_cases hvW : v ∈ W
  · rw [Equiv.piFinsetUnion_right A hdisj (hWE hvW), hw ⟨v, hvW⟩,
      Equiv.piFinsetUnion_right A hd (Finset.mem_union_left _ hvW),
      Equiv.piFinsetUnion_left A hWB hvW]
  · by_cases hvB : v ∈ B
    · rw [Equiv.piFinsetUnion_left A hdisj (Finset.mem_union_left _ hvB),
        Equiv.piFinsetUnion_right A hd (Finset.mem_union_right _ hvB),
        Equiv.piFinsetUnion_right A hWB hvB]
    · have hvI : v ∈ I := by
        have hv' := huS.symm ▸ hv
        simp only [Finset.mem_union] at hv'
        tauto
      rw [Equiv.piFinsetUnion_left A hdisj (Finset.mem_union_right _ (hIJ hvI)),
        Equiv.piFinsetUnion_left A hd hvI]

/-- **Separator factorization for `ScopedTensor.marginal` of two local factors.** Over any
semiring (without commutativity) and arbitrary dependent finite alphabets (including empty
alphabets, with no `Inhabited` instance), if two scopes `S₁` and `S₂` cover `U = S₁ ∪ S₂` and
meet only inside separator `B` (`S₁ ∩ S₂ ⊆ B`), then marginalizing `f₁ * f₂` onto disjoint open
sets `X ∪ Y` factors through the separator states `s : (i : B) → A i`. -/
theorem marginal_mul_separator_factor [NonUnitalNonAssocSemiring R] (A : ι → Type*)
    [∀ i, Fintype (A i)] {U S₁ S₂ X Y B : Finset ι}
    (hXY : Disjoint X Y) (hXB : Disjoint X B) (hYB : Disjoint Y B)
    (hXB₁ : X ∪ B ⊆ S₁) (hYB₂ : Y ∪ B ⊆ S₂)
    (hsep : S₁ ∩ S₂ ⊆ B) (hU : S₁ ∪ S₂ = U)
    (f₁ : ((i : S₁) → A i) → R) (f₂ : ((i : S₂) → A i) → R)
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    ScopedTensor.marginal A
        ((Finset.union_subset_union (Finset.subset_union_left.trans hXB₁)
          (Finset.subset_union_left.trans hYB₂)).trans hU.le)
        (fun z => f₁ (Finset.restrict₂ (Finset.subset_union_left.trans hU.le) z) *
          f₂ (Finset.restrict₂ (Finset.subset_union_right.trans hU.le) z))
        (Equiv.piFinsetUnion A hXY (x, y)) =
      ∑ s : (i : B) → A i,
        ScopedTensor.marginal A hXB₁ f₁ (Equiv.piFinsetUnion A hXB (x, s)) *
        ScopedTensor.marginal A hYB₂ f₂ (Equiv.piFinsetUnion A hYB (y, s)) := by
  have hS₁ : S₁ ⊆ U := Finset.subset_union_left.trans hU.le
  have hS₂ : S₂ ⊆ U := Finset.subset_union_right.trans hU.le
  set I₁ := S₁ \ (X ∪ B)
  set I₂ := S₂ \ (Y ∪ B)
  have hd₁ : Disjoint I₁ (X ∪ B) := disjoint_sdiff_self_left
  have hd₂ : Disjoint I₂ (Y ∪ B) := disjoint_sdiff_self_left
  have hu₁ : I₁ ∪ (X ∪ B) = S₁ := Finset.sdiff_union_of_subset hXB₁
  have hu₂ : I₂ ∪ (Y ∪ B) = S₂ := Finset.sdiff_union_of_subset hYB₂
  have hI : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
    (Finset.mem_sdiff.mp hv₁).2 <| Finset.mem_union_right _ <|
      hsep (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv₁).1, (Finset.mem_sdiff.mp hv₂).1⟩)
  have hBI : Disjoint B (I₁ ∪ I₂) := Finset.disjoint_union_right.mpr
    ⟨(hd₁.mono_right Finset.subset_union_right).symm,
      (hd₂.mono_right Finset.subset_union_right).symm⟩
  have hdisj : Disjoint (B ∪ (I₁ ∪ I₂)) (X ∪ Y) := Finset.disjoint_left.mpr fun v hv hxy => by
    have hXBv : v ∈ X → v ∉ B := fun h => Finset.disjoint_left.mp hXB h
    have hYBv : v ∈ Y → v ∉ B := fun h => Finset.disjoint_left.mp hYB h
    have hsepv := @hsep v
    have h₁v := @hXB₁ v
    have h₂v := @hYB₂ v
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter] at hv hxy hsepv h₁v h₂v
    tauto
  have hu : (B ∪ (I₁ ∪ I₂)) ∪ (X ∪ Y) = U := by
    rw [← hU, ← hu₁, ← hu₂]
    ext v
    simp only [Finset.mem_union]
    tauto
  rw [marginal_eq_sum_sdiff A hdisj hu]
  simp_rw [marginal_eq_sum_sdiff A hd₁ hu₁ f₁, marginal_eq_sum_sdiff A hd₂ hu₂ f₂]
  rw [← sum_separator_factor A hI hBI
    (fun x s u₁ => f₁ fun i => Equiv.piFinsetUnion A hd₁
      (u₁, Equiv.piFinsetUnion A hXB (x, s)) ⟨i.val, hu₁.symm ▸ i.property⟩)
    (fun s y u₂ => f₂ fun i => Equiv.piFinsetUnion A hd₂
      (u₂, Equiv.piFinsetUnion A hYB (y, s)) ⟨i.val, hu₂.symm ▸ i.property⟩) x y]
  refine Finset.sum_congr rfl fun h _ => congrArg₂ (· * ·)
    (congrArg f₁ <| piFinsetUnion_restrict_side A hdisj hu hd₁ hu₁ hXB hS₁
      Finset.subset_union_left Finset.subset_union_left _ x
      (fun i => Equiv.piFinsetUnion_left A hXY i.property _) h)
    (congrArg f₂ <| piFinsetUnion_restrict_side A hdisj hu hd₂ hu₂ hYB hS₂
      Finset.subset_union_right Finset.subset_union_right _ y
      (fun i => Equiv.piFinsetUnion_right A hXY i.property _) h)

end ScopedTensorBridge

end OpenSeparator

end Cslib.ForMathlib.Matrix
