/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.PrimeIdeal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Order
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Heyting.Hom
import Mathlib.Order.PrimeSeparator

/-!
# Stone Duality, Boolean Prime Filters, De Bruijn–Erdős Coloring, and Prime-Field Transfer

Strictly zero-`Real`, zero-`Complex`, and zero-`TopologicalSpace` development built directly on
Mathlib's zero-`Topology` `Order.PFilter`, `Order.PFilter.IsPrime`, `BoundedLatticeHom`,
`Ultrafilter`, `Filter.Product`, and `FirstOrder.Language` APIs (reusing Mathlib's
`DistribLattice.prime_ideal_of_disjoint_filter_ideal`, `CompleteAtomicBooleanAlgebra.toSetOfIsAtom`,
Łoś's theorem `FirstOrder.Language.Ultraproduct.sentence_realize`, and first-order compactness
`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable` without duplicating them):

* A. Tarski's (1930, locator not verified offline) Boolean prime-filter four-way characterization,
  finite-intersection extension, and separation theorem on `Order.PFilter` / `Order.PFilter.IsPrime`
  and `BoundedLatticeHom B Bool`.
* M. H. Stone's (1936, locator not verified offline) topology-free representation theorem,
  basic-cover compactness, clopen characterization, order duality (`B ≃o StoneClopen B`),
  contravariant morphism duality (`BoundedLatticeHom A B ≃ StoneContMap B A`), and finite atomic
  cardinality (`|B| = 2 ^ |Atoms B|`).
* N. G. de Bruijn and P. Erdős's (1951, locator not verified offline) infinite graph `k`-coloring
  theorem (`iff`).
* Upward finite-to-infinite model theorem via Mathlib's first-order compactness
  (K. Gödel 1930 / A. I. Mal'cev 1936, locators not verified offline) and A. Robinson's (1963,
  locator not verified offline) one-way prime-field characteristic-transfer implications between
  characteristic-zero fields and prime fields `ZMod p`, via
  `PrimeUltraField U = Filter.Product (U : Filter Nat.Primes) (fun p => ZMod p.val)`, Mathlib's
  first-order field theory (`FirstOrder.Field.fieldOfModelField`,
  `FirstOrder.Field.charP_of_model_fieldOfChar`), and Mathlib's Łoś ultraproduct theorem
  (`FirstOrder.Language.Ultraproduct.sentence_realize`). Note: this proves the `PrimeUltraField U`
  ultraproduct equivalence (`↔`) and one-way `ZMod p` transfer implications, not Lefschetz's
  two-way `ACF` equivalence.

## Computability note

Four public definitions/instances are marked `noncomputable`: the three equivalences
`primeFilterEquivBoolHom`, `stoneDualityOrderIso`, and `stoneHomDualityEquiv` (which invert
existential/propositional characterizations via `Classical.decPred` or `Classical.choose`), and
`instFieldPrimeUltraField` (built via Mathlib's `FirstOrder.Field.fieldOfModelField`, which uses
`Classical.choose` for multiplicative inverses and `Classical.decEq`). All other public
definitions and instances — including `primeFilterSetEquivUltrafilter`,
`instBooleanAlgebraStoneClopen` (built directly via set operations on `.carrier`), and
`PrimeUltraField` — are computable.

## Main definitions

* `Cslib.Logic.StoneDualityAndUltrafilters.HasBoolFIP`: Boolean finite-intersection property.
* `Cslib.Logic.StoneDualityAndUltrafilters.primeFilterEquivBoolHom`: canonical bijection
  `{F : Order.PFilter B // F.IsPrime} ≃ BoundedLatticeHom B Bool` (`noncomputable`).
* `Cslib.Logic.StoneDualityAndUltrafilters.primeFilterSetEquivUltrafilter`: computable canonical
  equivalence `{F : Order.PFilter (Set ι) // F.IsPrime} ≃ Ultrafilter ι`.
* `Cslib.Logic.StoneDualityAndUltrafilters.stoneClopenMap`,
  `Cslib.Logic.StoneDualityAndUltrafilters.IsStoneOpen`,
  `Cslib.Logic.StoneDualityAndUltrafilters.IsStoneClopen`,
  `Cslib.Logic.StoneDualityAndUltrafilters.StoneClopen`,
  `Cslib.Logic.StoneDualityAndUltrafilters.StoneContMap`: topology-free Stone clopen algebra and
  continuous maps between Stone spaces of Boolean algebras.
* `Cslib.Logic.StoneDualityAndUltrafilters.stoneDualityOrderIso`,
  `Cslib.Logic.StoneDualityAndUltrafilters.stoneHomDualityEquiv`: Stone order duality and
  contravariant morphism duality (`noncomputable`).
* `Cslib.Logic.StoneDualityAndUltrafilters.PrimeUltraField`: `abbrev` for the prime-field
  ultraproduct `Filter.Product (U : Filter Nat.Primes) (fun p => ZMod p.val)`, equipped with a
  `noncomputable` `Field` instance (`instFieldPrimeUltraField`) via
  `FirstOrder.Field.fieldOfModelField`.

## Main results

* `Cslib.Logic.StoneDualityAndUltrafilters.pfilter_isPrime_four_way_iff`: four-way
  characterization of prime filters on a `BooleanAlgebra`.
* `Cslib.Logic.StoneDualityAndUltrafilters.tarski_ultrafilter_extension_and_separation`: Tarski's
  ultrafilter extension from `HasBoolFIP` and separation theorem.
* `Cslib.Logic.StoneDualityAndUltrafilters.stone_representation_compact_and_clopen_iff`: Stone's
  representation, basic-cover compactness, and clopen characterization.
* `Cslib.Logic.StoneDualityAndUltrafilters.finiteBoolAlg_card_eq_two_pow_atoms`: atomic
  bijection and cardinality `|B| = 2 ^ |Atoms B|` of finite Boolean algebras.
* `Cslib.Logic.StoneDualityAndUltrafilters.de_bruijn_erdos_colorable_iff`: De Bruijn–Erdős
  infinite graph `k`-coloring theorem.
* `Cslib.Logic.StoneDualityAndUltrafilters.fo_exists_infinite_model_of_arbitrarily_large`: upward
  finite-to-infinite model theorem for arbitrary `FirstOrder.Language`.
* `Cslib.Logic.StoneDualityAndUltrafilters.primeUltraField_charZero` and
  `Cslib.Logic.StoneDualityAndUltrafilters.robinson_prime_field_transfer`: characteristic zero of
  nonprincipal prime ultraproducts, Łoś equivalence on `PrimeUltraField U`, and one-way
  Robinson prime-field (`ZMod p`) characteristic-transfer implications.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.StoneDualityAndUltrafilters

universe u v

/-! ### 1. Tarski's Boolean prime-filter theorem, Stone duality, and De Bruijn–Erdős coloring -/

/-- A subsingleton Boolean algebra has no prime filters because `⊤ = ⊥`. -/
instance instIsEmptyPrimeFilterOfSubsingleton {B : Type u} [BooleanAlgebra B]
    [Subsingleton B] : IsEmpty {F : Order.PFilter B // F.IsPrime} :=
  ⟨fun U => by
    rcases U.property.compl_ideal.toIdeal.nonempty with ⟨x, hx⟩
    have htop : x ∈ U.val := by
      rw [Subsingleton.elim x (⊤ : B)]
      exact Order.PFilter.top_mem
    exact hx htop⟩

private theorem pfilter_not_mem_compl {B : Type u} [BooleanAlgebra B]
    {F : Order.PFilter B} (hF : (⊥ : B) ∉ F) {x : B} (hx : x ∈ F) : xᶜ ∉ F := by
  intro hxc
  have hbot : (⊥ : B) ∈ F := by
    simpa only [inf_compl_eq_bot] using Order.PFilter.inf_mem hx hxc
  exact hF hbot

private theorem primeFilter_bot_not_mem {B : Type u} [BooleanAlgebra B]
    (U : {F : Order.PFilter B // F.IsPrime}) : (⊥ : B) ∉ U.val := by
  rcases U.property.compl_ideal.toIdeal.nonempty with ⟨y, hy⟩
  exact U.property.compl_ideal.toIdeal.lower bot_le hy

private theorem primeFilter_compl_mem_iff {B : Type u} [BooleanAlgebra B]
    (U : {F : Order.PFilter B // F.IsPrime}) (x : B) : xᶜ ∈ U.val ↔ x ∉ U.val := by
  constructor
  · intro hxc hx
    exact pfilter_not_mem_compl (primeFilter_bot_not_mem U) hx hxc
  · intro hx
    by_contra hxc
    have htop : (⊤ : B) ∈ (U.val : Set B)ᶜ := by
      rcases U.property.compl_ideal.toIdeal.directed x hx xᶜ hxc with ⟨z, hz, hxz, hxcz⟩
      have hsup : (⊤ : B) ≤ z := by
        rw [← sup_compl_eq_top]
        exact sup_le hxz hxcz
      exact U.property.compl_ideal.toIdeal.lower hsup hz
    exact htop Order.PFilter.top_mem

private theorem primeFilter_mem_sup_iff {B : Type u} [BooleanAlgebra B]
    (U : {F : Order.PFilter B // F.IsPrime}) (x y : B) : x ⊔ y ∈ U.val ↔ x ∈ U.val ∨ y ∈ U.val := by
  constructor
  · intro hxy
    by_cases hx : x ∈ U.val
    · exact Or.inl hx
    · by_cases hy : y ∈ U.val
      · exact Or.inr hy
      · have hxc : xᶜ ∈ U.val := (primeFilter_compl_mem_iff U x).mpr hx
        have hyc : yᶜ ∈ U.val := (primeFilter_compl_mem_iff U y).mpr hy
        have hcompl : (x ⊔ y)ᶜ ∈ U.val := by
          rw [compl_sup]
          exact Order.PFilter.inf_mem hxc hyc
        exact False.elim (pfilter_not_mem_compl (primeFilter_bot_not_mem U) hxy hcompl)
  · rintro (hx | hy)
    · exact Order.PFilter.mem_of_le le_sup_left hx
    · exact Order.PFilter.mem_of_le le_sup_right hy

private def pfilterOfSets {B : Type u} [BooleanAlgebra B] (S : Set B)
    (htop : (⊤ : B) ∈ S) (hinf : ∀ {x y : B}, x ∈ S → y ∈ S → x ⊓ y ∈ S)
    (hup : ∀ {x y : B}, x ≤ y → x ∈ S → y ∈ S) : Order.PFilter B :=
  Order.IsPFilter.toPFilter
    (Order.IsPFilter.of_def ⟨⊤, htop⟩
      (fun x hx y hy => ⟨x ⊓ y, hinf hx hy, inf_le_left, inf_le_right⟩)
      hup)

private def pfilterExtend {B : Type u} [BooleanAlgebra B]
    (F : Order.PFilter B) (x : B) : Order.PFilter B :=
  pfilterOfSets {z : B | ∃ y ∈ F, y ⊓ x ≤ z}
    ⟨⊤, Order.PFilter.top_mem, le_top⟩
    (by
      rintro z₁ z₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      refine ⟨y₁ ⊓ y₂, Order.PFilter.inf_mem hy₁ hy₂, le_inf ?_ ?_⟩
      · exact (inf_le_inf_right x inf_le_left).trans h₁
      · exact (inf_le_inf_right x inf_le_right).trans h₂)
    (by
      rintro z₁ z₂ hle ⟨y, hy, h₁⟩
      exact ⟨y, hy, h₁.trans hle⟩)

private theorem pfilterExtend_le {B : Type u} [BooleanAlgebra B]
    (F : Order.PFilter B) (x : B) : F ≤ pfilterExtend F x :=
  fun y hy => ⟨y, hy, inf_le_left⟩

private theorem mem_pfilterExtend_self {B : Type u} [BooleanAlgebra B]
    (F : Order.PFilter B) (x : B) : x ∈ pfilterExtend F x :=
  ⟨⊤, Order.PFilter.top_mem, inf_le_right⟩

private theorem pfilter_isPrime_of_compl_iff {B : Type u} [BooleanAlgebra B]
    {F : Order.PFilter B} (hF : (⊥ : B) ∉ F) (hcomp : ∀ x : B, x ∈ F ↔ xᶜ ∉ F) :
    F.IsPrime := by
  refine ⟨⟨?_, ⟨⊥, hF⟩, ?_⟩⟩
  · intro a b hba ha hb
    exact ha (Order.PFilter.mem_of_le hba hb)
  · intro a ha b hb
    refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
    have hac : aᶜ ∈ F := by
      by_contra h
      exact ha ((hcomp a).mpr h)
    have hbc : bᶜ ∈ F := by
      by_contra h
      exact hb ((hcomp b).mpr h)
    have hinf : (a ⊔ b)ᶜ ∈ F := by
      rw [compl_sup]
      exact Order.PFilter.inf_mem hac hbc
    exact fun hsup => pfilter_not_mem_compl hF hsup hinf

/-- Canonical bijection between prime filters on `B` and bounded lattice homomorphisms
`B → Bool`. -/
noncomputable def primeFilterEquivBoolHom (B : Type u) [BooleanAlgebra B] :
    {F : Order.PFilter B // F.IsPrime} ≃ BoundedLatticeHom B Bool where
  toFun U :=
    letI : DecidablePred (fun x : B => x ∈ U.val) := Classical.decPred _
    { toFun := fun x => decide (x ∈ U.val)
      map_sup' := fun x y => by
        by_cases hx : x ∈ U.val <;> by_cases hy : y ∈ U.val
        · have hxy : x ⊔ y ∈ U.val := (primeFilter_mem_sup_iff U x y).mpr (Or.inl hx)
          simp only [hx, hy, hxy, decide_true, Bool.sup_eq_bor, Bool.true_or]
        · have hxy : x ⊔ y ∈ U.val := (primeFilter_mem_sup_iff U x y).mpr (Or.inl hx)
          simp only [hx, hy, hxy, decide_true, decide_false, Bool.sup_eq_bor, Bool.true_or]
        · have hxy : x ⊔ y ∈ U.val := (primeFilter_mem_sup_iff U x y).mpr (Or.inr hy)
          simp only [hx, hy, hxy, decide_true, decide_false, Bool.sup_eq_bor, Bool.false_or]
        · have hxy : x ⊔ y ∉ U.val := fun h => by
            rcases (primeFilter_mem_sup_iff U x y).mp h with hx' | hy'
            · exact hx hx'
            · exact hy hy'
          simp only [hx, hy, hxy, decide_false, Bool.sup_eq_bor, Bool.false_or]
      map_inf' := fun x y => by
        by_cases hx : x ∈ U.val <;> by_cases hy : y ∈ U.val
        · have hxy : x ⊓ y ∈ U.val := Order.PFilter.inf_mem hx hy
          simp only [hx, hy, hxy, decide_true, Bool.inf_eq_band, Bool.true_and]
        · have hxy : x ⊓ y ∉ U.val := fun h => hy (Order.PFilter.mem_of_le inf_le_right h)
          simp only [hx, hy, hxy, decide_true, decide_false, Bool.inf_eq_band, Bool.true_and]
        · have hxy : x ⊓ y ∉ U.val := fun h => hx (Order.PFilter.mem_of_le inf_le_left h)
          simp only [hx, hy, hxy, decide_true, decide_false, Bool.inf_eq_band, Bool.false_and]
        · have hxy : x ⊓ y ∉ U.val := fun h => hx (Order.PFilter.mem_of_le inf_le_left h)
          simp only [hx, hy, hxy, decide_false, Bool.inf_eq_band, Bool.false_and]
      map_top' := decide_eq_true Order.PFilter.top_mem
      map_bot' := decide_eq_false (primeFilter_bot_not_mem U) }
  invFun φ :=
    let F : Order.PFilter B :=
      pfilterOfSets {x : B | φ x = true}
        (map_top φ)
        (fun hx hy => by
          change φ (_ ⊓ _) = true
          rw [map_inf, hx, hy]
          rfl)
        (fun {x y} hle hx => by
          change φ y = true
          have hinf : x ⊓ y = x := inf_eq_left.mpr hle
          have h1 : φ x ⊓ φ y = true := by
            rw [← map_inf, hinf]
            exact hx
          cases hy : φ y
          · rw [hx, hy] at h1
            exact False.elim (Bool.false_ne_true h1)
          · rfl)
    ⟨F, by
      have hbot : (⊥ : B) ∉ F := by
        change φ ⊥ ≠ true
        rw [map_bot]
        decide
      refine pfilter_isPrime_of_compl_iff hbot fun x => ?_
      change φ x = true ↔ φ xᶜ ≠ true
      have hcompl : φ xᶜ = (φ x)ᶜ := map_compl φ x
      rw [hcompl]
      cases φ x <;> decide⟩
  left_inv U := by
    apply Subtype.ext
    apply Order.PFilter.ext
    ext x
    exact @decide_eq_true_iff (x ∈ U.val) (Classical.propDecidable _)
  right_inv φ := by
    ext x
    change @decide (φ x = true) (Classical.propDecidable _) = φ x
    cases h : φ x
    · exact @decide_eq_false (false = true) (Classical.propDecidable _) Bool.false_ne_true
    · exact @decide_eq_true (true = true) (Classical.propDecidable _) rfl

/-- Four-way Boolean prime-filter characterization (Tarski 1930, Stone 1936; locators not verified
offline) on Mathlib's `Order.PFilter` and `BoundedLatticeHom`. -/
theorem pfilter_isPrime_four_way_iff {B : Type u} [BooleanAlgebra B]
    (F : Order.PFilter B) (hF : (⊥ : B) ∉ F) :
    (F.IsPrime ↔ ∀ G : Order.PFilter B, (⊥ : B) ∉ G → F ≤ G → F = G) ∧
    ((∀ G : Order.PFilter B, (⊥ : B) ∉ G → F ≤ G → F = G) ↔
      (∀ x y : B, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F)) ∧
    ((∀ x y : B, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F) ↔
      (∀ x : B, x ∈ F ↔ xᶜ ∉ F)) ∧
    ((∀ x : B, x ∈ F ↔ xᶜ ∉ F) ↔
      ∃ φ : BoundedLatticeHom B Bool, ∀ x : B, x ∈ F ↔ φ x = true) := by
  have h03 : F.IsPrime → (∀ x : B, x ∈ F ↔ xᶜ ∉ F) := fun hp x =>
    ⟨fun hx hxc => (primeFilter_compl_mem_iff ⟨F, hp⟩ x).mp hxc hx,
     fun hxc =>
       Classical.byContradiction fun hx => hxc ((primeFilter_compl_mem_iff ⟨F, hp⟩ x).mpr hx)⟩
  have h30 : (∀ x : B, x ∈ F ↔ xᶜ ∉ F) → F.IsPrime := pfilter_isPrime_of_compl_iff hF
  have h12 : (∀ G : Order.PFilter B, (⊥ : B) ∉ G → F ≤ G → F = G) →
      (∀ x y : B, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F) := by
    intro hmax x y hxy
    by_cases hx : x ∈ F
    · exact Or.inl hx
    · refine Or.inr ?_
      have hbad : ¬ (⊥ : B) ∉ pfilterExtend F x := by
        intro hbot
        have heq := hmax (pfilterExtend F x) hbot (pfilterExtend_le F x)
        have hmem : x ∈ pfilterExtend F x := mem_pfilterExtend_self F x
        rw [← heq] at hmem
        exact hx hmem
      have hbot_mem : (⊥ : B) ∈ pfilterExtend F x := Classical.byContradiction hbad
      rcases hbot_mem with ⟨a, ha, hax⟩
      have hax_eq : a ⊓ x = ⊥ := le_bot_iff.mp hax
      have hay : a ⊓ (x ⊔ y) ∈ F := Order.PFilter.inf_mem ha hxy
      have hdist : a ⊓ (x ⊔ y) = a ⊓ y := by
        rw [inf_sup_left, hax_eq, bot_sup_eq]
      rw [hdist] at hay
      exact Order.PFilter.mem_of_le inf_le_right hay
  have h23 : (∀ x y : B, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F) → (∀ x : B, x ∈ F ↔ xᶜ ∉ F) := by
    intro hprime x
    refine ⟨pfilter_not_mem_compl hF, fun hxc => ?_⟩
    have htop : x ⊔ xᶜ ∈ F := by
      rw [sup_compl_eq_top]
      exact Order.PFilter.top_mem
    rcases hprime x xᶜ htop with hx | hxc'
    · exact hx
    · exact False.elim (hxc hxc')
  have h34 : (∀ x : B, x ∈ F ↔ xᶜ ∉ F) →
      ∃ φ : BoundedLatticeHom B Bool, ∀ x : B, x ∈ F ↔ φ x = true := by
    intro hcomp
    let U : {G : Order.PFilter B // G.IsPrime} := ⟨F, h30 hcomp⟩
    refine ⟨primeFilterEquivBoolHom B U, fun x => ?_⟩
    exact (@decide_eq_true_iff (x ∈ U.val) (Classical.propDecidable _)).symm
  have h41 : (∃ φ : BoundedLatticeHom B Bool, ∀ x : B, x ∈ F ↔ φ x = true) →
      (∀ G : Order.PFilter B, (⊥ : B) ∉ G → F ≤ G → F = G) := by
    rintro ⟨φ, hφ⟩ G hG hFG
    apply Order.PFilter.ext
    apply Set.Subset.antisymm hFG
    intro x hxG
    by_contra hxF
    have hfalse : φ x = false := by
      cases h : φ x
      · rfl
      · exact False.elim (hxF ((hφ x).mpr h))
    have hctrue : φ xᶜ = true := by
      rw [map_compl, hfalse, Bool.compl_eq_bnot, Bool.not_false]
    have hxcF : xᶜ ∈ F := (hφ xᶜ).mpr hctrue
    have hxcG : xᶜ ∈ G := hFG hxcF
    exact pfilter_not_mem_compl hG hxG hxcG
  exact ⟨⟨fun hp => h41 (h34 (h03 hp)), fun hmax => h30 (h23 (h12 hmax))⟩,
    ⟨h12, fun h2 => h41 (h34 (h23 h2))⟩,
    ⟨h23, fun h3 => h12 (h41 (h34 h3))⟩,
    ⟨h34, fun h4 => h23 (h12 (h41 h4))⟩⟩

/-- The Boolean finite-intersection property for a subset `S` of a Boolean algebra `B`. -/
@[expose] def HasBoolFIP {B : Type u} [BooleanAlgebra B] (S : Set B) : Prop :=
  ∀ T : Finset B, (T : Set B) ⊆ S → T.inf id ≠ ⊥

/-- If a finite join belongs to a prime filter `U`, then at least one summand belongs to `U`. -/
theorem primeFilter_mem_finset_sup {B : Type u} [BooleanAlgebra B] {α : Type v}
    (U : {F : Order.PFilter B // F.IsPrime}) (T : Finset α) (f : α → B) (h : T.sup f ∈ U.val) :
    ∃ i ∈ T, f i ∈ U.val := by
  let _ := Classical.decEq α
  induction T using Finset.induction with
  | empty =>
    rw [Finset.sup_empty] at h
    exact False.elim (primeFilter_bot_not_mem U h)
  | @insert a s ha ih =>
    rw [Finset.sup_insert] at h
    rcases (primeFilter_mem_sup_iff U (f a) (s.sup f)).mp h with haU | hsU
    · exact ⟨a, Finset.mem_insert_self a s, haU⟩
    · rcases ih hsU with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private theorem exists_primeFilter_ge {B : Type u} [BooleanAlgebra B]
    (F : Order.PFilter B) (hF : (⊥ : B) ∉ F) :
    ∃ U : {G : Order.PFilter B // G.IsPrime}, F ≤ U.val := by
  have hdisj : Disjoint (F : Set B) ((⊥ : Order.Ideal B) : Set B) := by
    rw [Set.disjoint_left]
    intro x hxF hxI
    have hxle : x ≤ ⊥ := Order.Ideal.mem_principal.mp hxI
    have hxbot : x = ⊥ := le_bot_iff.mp hxle
    rw [hxbot] at hxF
    exact hF hxF
  rcases DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj with ⟨J, hJprime, _, hFJ⟩
  let U : {G : Order.PFilter B // G.IsPrime} :=
    ⟨hJprime.toPrimePair.F, hJprime.toPrimePair.F_isPrime⟩
  refine ⟨U, fun x hxF => ?_⟩
  have hxJ : x ∉ J := Set.disjoint_left.mp hFJ hxF
  exact hxJ

/-- A. Tarski's Boolean ultrafilter extension and separation theorem (1930, `iff`; locator not
verified offline), built directly on Mathlib's `Order.PFilter`, `Order.PFilter.IsPrime`, and
`DistribLattice.prime_ideal_of_disjoint_filter_ideal`. -/
theorem tarski_ultrafilter_extension_and_separation {B : Type u} [BooleanAlgebra B] :
    (∀ (U : {F : Order.PFilter B // F.IsPrime}) (x : B),
      x ∈ U.val ↔ primeFilterEquivBoolHom B U x = true) ∧
    (∀ S : Set B, HasBoolFIP S ↔ ∃ U : {F : Order.PFilter B // F.IsPrime}, S ⊆ (U.val : Set B)) ∧
    (∀ F : Order.PFilter B, (⊥ : B) ∉ F →
      ∃ U : {G : Order.PFilter B // G.IsPrime}, F ≤ U.val) ∧
    (∀ x y : B, ¬ x ≤ y ↔ ∃ U : {F : Order.PFilter B // F.IsPrime}, x ∈ U.val ∧ y ∉ U.val) ∧
    (Nontrivial B ↔ Nonempty {F : Order.PFilter B // F.IsPrime}) := by
  have h1 : ∀ (U : {F : Order.PFilter B // F.IsPrime}) (x : B),
      x ∈ U.val ↔ primeFilterEquivBoolHom B U x = true := fun U x =>
    (@decide_eq_true_iff (x ∈ U.val) (Classical.propDecidable _)).symm
  have h2 : ∀ S : Set B, HasBoolFIP S ↔
      ∃ U : {F : Order.PFilter B // F.IsPrime}, S ⊆ (U.val : Set B) := by
    intro S
    constructor
    · intro hFIP
      let _ := Classical.decEq B
      let F₀ : Order.PFilter B :=
        pfilterOfSets {z : B | ∃ T : Finset B, (T : Set B) ⊆ S ∧ T.inf id ≤ z}
          ⟨∅, by simp only [Finset.coe_empty, Set.empty_subset], le_top⟩
          (by
            rintro z₁ z₂ ⟨T₁, h₁, hle₁⟩ ⟨T₂, h₂, hle₂⟩
            refine ⟨T₁ ∪ T₂, ?_, ?_⟩
            · rw [Finset.coe_union]
              exact Set.union_subset h₁ h₂
            · rw [Finset.inf_union]
              exact inf_le_inf hle₁ hle₂)
          (by
            rintro z₁ z₂ hle₂ ⟨T, hT, hle₁⟩
            exact ⟨T, hT, hle₁.trans hle₂⟩)
      have hbot : (⊥ : B) ∉ F₀ := by
        rintro ⟨T, hTS, hle⟩
        exact hFIP T hTS (le_bot_iff.mp hle)
      rcases exists_primeFilter_ge F₀ hbot with ⟨U, hFU⟩
      refine ⟨U, fun x hx => hFU ⟨{x}, ?_, ?_⟩⟩
      · rw [Finset.coe_singleton]
        exact Set.singleton_subset_iff.mpr hx
      · rw [Finset.inf_singleton]
        exact le_rfl
    · rintro ⟨U, hSU⟩ T hTS hbot
      have hmem : T.inf id ∈ U.val :=
        (Order.Ideal.finsetSup_mem_iff U.val.dual).mpr fun x hx => hSU (hTS hx)
      rw [hbot] at hmem
      exact primeFilter_bot_not_mem U hmem
  have h3 : ∀ F : Order.PFilter B, (⊥ : B) ∉ F →
      ∃ U : {G : Order.PFilter B // G.IsPrime}, F ≤ U.val :=
    exists_primeFilter_ge
  have h4 : ∀ x y : B, ¬ x ≤ y ↔
      ∃ U : {F : Order.PFilter B // F.IsPrime}, x ∈ U.val ∧ y ∉ U.val := by
    intro x y
    constructor
    · intro hnot
      have hne : x ⊓ yᶜ ≠ ⊥ := by
        intro hbot
        apply hnot
        have hx : x = x ⊓ (y ⊔ yᶜ) := by
          rw [sup_compl_eq_top, inf_top_eq]
        rw [inf_sup_left, hbot, sup_bot_eq] at hx
        exact hx ▸ inf_le_right
      have hFIP : HasBoolFIP ({x, yᶜ} : Set B) := by
        intro T hT hbot
        have hle : x ⊓ yᶜ ≤ T.inf id := by
          refine Finset.le_inf fun z hz => ?_
          rcases hT hz with rfl | rfl
          · exact inf_le_left
          · exact inf_le_right
        rw [hbot] at hle
        exact hne (le_bot_iff.mp hle)
      rcases (h2 {x, yᶜ}).mp hFIP with ⟨U, hU⟩
      have hxU : x ∈ U.val := hU (Set.mem_insert_self x {yᶜ})
      have hycU : yᶜ ∈ U.val := hU (Set.mem_insert_of_mem x (Set.mem_singleton_self yᶜ))
      exact ⟨U, hxU, (primeFilter_compl_mem_iff U y).mp hycU⟩
    · rintro ⟨U, hxU, hyU⟩ hle
      exact hyU (Order.PFilter.mem_of_le hle hxU)
  have h5 : Nontrivial B ↔ Nonempty {F : Order.PFilter B // F.IsPrime} := by
    constructor
    · intro hnt
      have htop_ne : ¬ (⊤ : B) ≤ ⊥ := fun h =>
        bot_ne_top (le_antisymm bot_le h)
      rcases (h4 ⊤ ⊥).mp htop_ne with ⟨U, _, _⟩
      exact ⟨U⟩
    · rintro ⟨U⟩
      refine ⟨⟨⊤, ⊥, fun h => ?_⟩⟩
      exact primeFilter_bot_not_mem U (h ▸ Order.PFilter.top_mem)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Computable canonical equivalence between prime filters on `Set ι` and Mathlib's
`Ultrafilter ι`. -/
def primeFilterSetEquivUltrafilter (ι : Type u) :
    {F : Order.PFilter (Set ι) // F.IsPrime} ≃ Ultrafilter ι where
  toFun U :=
    let flt : Filter ι :=
      { sets := (U.val : Set (Set ι))
        univ_sets := Order.PFilter.top_mem
        sets_of_superset := fun hs hst => Order.PFilter.mem_of_le hst hs
        inter_sets := fun hs ht => Order.PFilter.inf_mem hs ht }
    { toFilter := flt
      neBot' := ⟨fun hbot => by
        have hemp : (∅ : Set ι) ∈ flt := by
          rw [hbot]
          trivial
        exact primeFilter_bot_not_mem U hemp⟩
      le_of_le := fun g hg hgle s hs => by
        by_contra hsU
        have hscU : sᶜ ∈ U.val := (primeFilter_compl_mem_iff U s).mpr hsU
        have hscg : sᶜ ∈ g := hgle hscU
        have hemp : (∅ : Set ι) ∈ g := by
          have hinter : s ∩ sᶜ ∈ g := Filter.inter_mem hs hscg
          simpa only [Set.inter_compl_self] using hinter
        exact Filter.empty_notMem g hemp }
  invFun u :=
    let F : Order.PFilter (Set ι) :=
      pfilterOfSets u.sets
        u.toFilter.univ_sets
        (fun hs ht => u.toFilter.inter_sets hs ht)
        (fun hle hs => u.toFilter.sets_of_superset hs hle)
    ⟨F, by
      have hbot : (∅ : Set ι) ∉ F := Filter.empty_notMem (u : Filter ι)
      refine pfilter_isPrime_of_compl_iff hbot fun s => ?_
      exact (Ultrafilter.compl_notMem_iff (f := u) (s := s)).symm⟩
  left_inv U := by
    apply Subtype.ext
    apply Order.PFilter.ext
    rfl
  right_inv u := by
    apply Ultrafilter.ext
    intro s
    rfl

/-- Membership law for `primeFilterSetEquivUltrafilter`. -/
theorem primeFilterSetEquivUltrafilter_mem {ι : Type u}
    (U : {F : Order.PFilter (Set ι) // F.IsPrime}) (s : Set ι) :
    s ∈ primeFilterSetEquivUltrafilter ι U ↔ s ∈ U.val :=
  Iff.rfl

/-- The Stone clopen set associated to an element `x : B`. -/
@[expose] def stoneClopenMap {B : Type u} [BooleanAlgebra B] (x : B) :
    Set {F : Order.PFilter B // F.IsPrime} :=
  {U | x ∈ U.val}

/-- A subset of `{F : Order.PFilter B // F.IsPrime}` is Stone-open if it is a union of basic sets
`stoneClopenMap x`. -/
@[expose] def IsStoneOpen {B : Type u} [BooleanAlgebra B]
    (W : Set {F : Order.PFilter B // F.IsPrime}) : Prop :=
  ∃ S : Set B, W = ⋃ x ∈ S, stoneClopenMap x

/-- A subset of `{F : Order.PFilter B // F.IsPrime}` is Stone-clopen if both it and its complement
are Stone-open. -/
@[expose] def IsStoneClopen {B : Type u} [BooleanAlgebra B]
    (W : Set {F : Order.PFilter B // F.IsPrime}) : Prop :=
  IsStoneOpen W ∧ IsStoneOpen Wᶜ

/-- Clopen subsets of the Stone space of `B` (defined without `TopologicalSpace`). -/
@[ext]
structure StoneClopen (B : Type u) [BooleanAlgebra B] where
  /-- The underlying set of prime filters. -/
  carrier : Set {F : Order.PFilter B // F.IsPrime}
  /-- Proof that both the carrier and its complement are Stone-open. -/
  isClopen : IsStoneClopen carrier

private theorem stoneClopenMap_top {B : Type u} [BooleanAlgebra B] :
    stoneClopenMap (⊤ : B) = Set.univ := by
  ext U
  exact ⟨fun _ => trivial, fun _ => Order.PFilter.top_mem⟩

private theorem stoneClopenMap_bot {B : Type u} [BooleanAlgebra B] :
    stoneClopenMap (⊥ : B) = ∅ := by
  ext U
  exact ⟨fun h => primeFilter_bot_not_mem U h, False.elim⟩

private theorem stoneClopenMap_inf {B : Type u} [BooleanAlgebra B] (x y : B) :
    stoneClopenMap (x ⊓ y) = stoneClopenMap x ∩ stoneClopenMap y := by
  ext U
  exact Order.PFilter.inf_mem_iff

private theorem stoneClopenMap_sup {B : Type u} [BooleanAlgebra B] (x y : B) :
    stoneClopenMap (x ⊔ y) = stoneClopenMap x ∪ stoneClopenMap y := by
  ext U
  exact primeFilter_mem_sup_iff U x y

private theorem stoneClopenMap_compl {B : Type u} [BooleanAlgebra B] (x : B) :
    stoneClopenMap xᶜ = (stoneClopenMap x)ᶜ := by
  ext U
  exact primeFilter_compl_mem_iff U x

private theorem isStoneOpen_basic {B : Type u} [BooleanAlgebra B] (x : B) :
    IsStoneOpen (stoneClopenMap x) := by
  refine ⟨{x}, ?_⟩
  ext U
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩

private theorem isStoneClopen_basic {B : Type u} [BooleanAlgebra B] (x : B) :
    IsStoneClopen (stoneClopenMap x) := by
  refine ⟨isStoneOpen_basic x, ?_⟩
  rw [← stoneClopenMap_compl]
  exact isStoneOpen_basic xᶜ

private theorem isStoneOpen_union {B : Type u} [BooleanAlgebra B]
    {W₁ W₂ : Set {F : Order.PFilter B // F.IsPrime}}
    (h₁ : IsStoneOpen W₁) (h₂ : IsStoneOpen W₂) :
    IsStoneOpen (W₁ ∪ W₂) := by
  rcases h₁ with ⟨S₁, rfl⟩
  rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨S₁ ∪ S₂, ?_⟩
  ext U
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨x, hx, hU⟩ | ⟨y, hy, hU⟩)
    · exact ⟨x, Or.inl hx, hU⟩
    · exact ⟨y, Or.inr hy, hU⟩
  · rintro ⟨z, hz | hz, hU⟩
    · exact Or.inl ⟨z, hz, hU⟩
    · exact Or.inr ⟨z, hz, hU⟩

private theorem isStoneOpen_inter {B : Type u} [BooleanAlgebra B]
    {W₁ W₂ : Set {F : Order.PFilter B // F.IsPrime}}
    (h₁ : IsStoneOpen W₁) (h₂ : IsStoneOpen W₂) :
    IsStoneOpen (W₁ ∩ W₂) := by
  rcases h₁ with ⟨S₁, rfl⟩
  rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨{z : B | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x ⊓ y}, ?_⟩
  ext U
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hx, hUx⟩, ⟨y, hy, hUy⟩⟩
    refine ⟨x ⊓ y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [stoneClopenMap_inf]
    exact ⟨hUx, hUy⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hU⟩
    rw [stoneClopenMap_inf] at hU
    exact ⟨⟨x, hx, hU.left⟩, ⟨y, hy, hU.right⟩⟩

private theorem isStoneClopen_compl {B : Type u} [BooleanAlgebra B]
    {W : Set {F : Order.PFilter B // F.IsPrime}} (h : IsStoneClopen W) : IsStoneClopen Wᶜ :=
  ⟨h.right, by rw [compl_compl]; exact h.left⟩

private theorem isStoneClopen_union {B : Type u} [BooleanAlgebra B]
    {W₁ W₂ : Set {F : Order.PFilter B // F.IsPrime}}
    (h₁ : IsStoneClopen W₁) (h₂ : IsStoneClopen W₂) :
    IsStoneClopen (W₁ ∪ W₂) :=
  ⟨isStoneOpen_union h₁.left h₂.left, by
    rw [Set.compl_union]
    exact isStoneOpen_inter h₁.right h₂.right⟩

private theorem isStoneClopen_inter {B : Type u} [BooleanAlgebra B]
    {W₁ W₂ : Set {F : Order.PFilter B // F.IsPrime}}
    (h₁ : IsStoneClopen W₁) (h₂ : IsStoneClopen W₂) :
    IsStoneClopen (W₁ ∩ W₂) :=
  ⟨isStoneOpen_inter h₁.left h₂.left, by
    rw [Set.compl_inter]
    exact isStoneOpen_union h₁.right h₂.right⟩

private theorem isStoneClopen_sdiff {B : Type u} [BooleanAlgebra B]
    {W₁ W₂ : Set {F : Order.PFilter B // F.IsPrime}}
    (h₁ : IsStoneClopen W₁) (h₂ : IsStoneClopen W₂) :
    IsStoneClopen (W₁ \ W₂) :=
  isStoneClopen_inter h₁ (isStoneClopen_compl h₂)

/-- Computable Boolean algebra structure on `StoneClopen B` via direct set operations. -/
instance instBooleanAlgebraStoneClopen {B : Type u} [BooleanAlgebra B] :
    BooleanAlgebra (StoneClopen B) where
  le W₁ W₂ := W₁.carrier ⊆ W₂.carrier
  lt W₁ W₂ := W₁.carrier ⊂ W₂.carrier
  le_refl W := Set.Subset.refl W.carrier
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := StoneClopen.ext (Set.Subset.antisymm h₁ h₂)
  sup W₁ W₂ := ⟨W₁.carrier ∪ W₂.carrier, by exact isStoneClopen_union W₁.isClopen W₂.isClopen⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf W₁ W₂ := ⟨W₁.carrier ∩ W₂.carrier, by exact isStoneClopen_inter W₁.isClopen W₂.isClopen⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  le_sup_inf W₁ W₂ W₃ := by
    intro U hU
    rcases hU with ⟨h₁ | h₂, h₁' | h₃⟩
    · exact Or.inl h₁
    · exact Or.inl h₁
    · exact Or.inl h₁'
    · exact Or.inr ⟨h₂, h₃⟩
  compl W := ⟨W.carrierᶜ, by exact isStoneClopen_compl W.isClopen⟩
  sdiff W₁ W₂ := ⟨W₁.carrier \ W₂.carrier, by exact isStoneClopen_sdiff W₁.isClopen W₂.isClopen⟩
  himp W₁ W₂ := ⟨W₂.carrier ∪ W₁.carrierᶜ,
    by exact isStoneClopen_union W₂.isClopen (isStoneClopen_compl W₁.isClopen)⟩
  top := ⟨Set.univ, by rw [← stoneClopenMap_top]; exact isStoneClopen_basic ⊤⟩
  bot := ⟨∅, by rw [← stoneClopenMap_bot]; exact isStoneClopen_basic ⊥⟩
  inf_compl_le_bot W := by
    intro U hU
    exact hU.right hU.left
  top_le_sup_compl W := by
    intro U _
    exact Classical.em (U ∈ W.carrier)
  le_top W := Set.subset_univ W.carrier
  bot_le W := Set.empty_subset W.carrier
  sdiff_eq _ _ := StoneClopen.ext rfl
  himp_eq _ _ := StoneClopen.ext rfl

private theorem stoneClopenMap_le_iff {B : Type u} [BooleanAlgebra B] (x y : B) :
    stoneClopenMap x ⊆ stoneClopenMap y ↔ x ≤ y := by
  constructor
  · intro hsub
    by_contra hnot
    rcases ((tarski_ultrafilter_extension_and_separation (B := B)).right.right.right.left x y).mp
      hnot with ⟨U, hxU, hyU⟩
    exact hyU (hsub hxU)
  · intro hle U hxU
    exact Order.PFilter.mem_of_le hle hxU

private theorem stoneClopenMap_injective {B : Type u} [BooleanAlgebra B] :
    Function.Injective (stoneClopenMap (B := B)) := by
  intro x y hxy
  exact le_antisymm
    ((stoneClopenMap_le_iff x y).mp (le_of_eq hxy))
    ((stoneClopenMap_le_iff y x).mp (le_of_eq hxy.symm))

private theorem stoneClopenMap_finset_sup {B : Type u} [BooleanAlgebra B] (T : Finset B) :
    stoneClopenMap (T.sup id) = ⋃ x ∈ T, stoneClopenMap x := by
  ext U
  simp only [stoneClopenMap, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    rcases primeFilter_mem_finset_sup U T id h with ⟨x, hxT, hxU⟩
    exact ⟨x, hxT, hxU⟩
  · rintro ⟨x, hxT, hxU⟩
    exact Order.PFilter.mem_of_le (Finset.le_sup (f := id) hxT) hxU

private theorem stone_basic_cover_compact_iff {B : Type u} [BooleanAlgebra B] (S : Set B) :
    (⋃ x ∈ S, stoneClopenMap x) = Set.univ ↔
      ∃ T : Finset B, (T : Set B) ⊆ S ∧
        (⋃ x ∈ T, stoneClopenMap x) = Set.univ ∧ T.sup id = ⊤ := by
  constructor
  · intro hcov
    by_contra hno
    let _ := Classical.decEq B
    let Scompl : Set B := compl '' S
    have hFIP : HasBoolFIP Scompl := by
      intro F hFS hbot
      have hex : ∀ y ∈ F, ∃ x ∈ S, xᶜ = y := fun y hy => hFS hy
      let T : Finset B := F.attach.image (fun y => Classical.choose (hex y.val y.property))
      have hTS : (T : Set B) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
        exact (Classical.choose_spec (hex y.val y.property)).left
      have hTsup_compl : (T.sup id)ᶜ ≤ F.inf id := by
        refine Finset.le_inf fun y hyF => ?_
        have hmem : Classical.choose (hex y hyF) ∈ T :=
          Finset.mem_image.mpr ⟨⟨y, hyF⟩, Finset.mem_attach F _, rfl⟩
        have hle : Classical.choose (hex y hyF) ≤ T.sup id := Finset.le_sup (f := id) hmem
        have hcle := compl_le_compl hle
        rw [(Classical.choose_spec (hex y hyF)).right] at hcle
        exact hcle
      have hTtop : T.sup id = ⊤ := by
        rw [hbot] at hTsup_compl
        have hcb : (T.sup id)ᶜ = ⊥ := le_bot_iff.mp hTsup_compl
        simpa only [compl_compl, compl_bot] using congrArg Compl.compl hcb
      have hTcov : (⋃ x ∈ T, stoneClopenMap x) = Set.univ := by
        rw [← stoneClopenMap_finset_sup, hTtop, stoneClopenMap_top]
      exact hno ⟨T, hTS, hTcov, hTtop⟩
    rcases ((tarski_ultrafilter_extension_and_separation (B := B)).right.left Scompl).mp hFIP with
      ⟨U, hU⟩
    have hUmem : U ∈ ⋃ x ∈ S, stoneClopenMap x := by
      rw [hcov]
      trivial
    rcases Set.mem_iUnion₂.mp hUmem with ⟨x, hxS, hxU⟩
    have hxcU : xᶜ ∈ U.val := hU ⟨x, hxS, rfl⟩
    exact pfilter_not_mem_compl (primeFilter_bot_not_mem U) hxU hxcU
  · rintro ⟨T, hTS, hTcov, _⟩
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hTcov]
    intro U hU
    rcases Set.mem_iUnion₂.mp hU with ⟨x, hxT, hxU⟩
    exact Set.mem_biUnion (hTS hxT) hxU

private theorem mem_range_stoneClopenMap_iff {B : Type u} [BooleanAlgebra B]
    (W : Set {F : Order.PFilter B // F.IsPrime}) :
    W ∈ Set.range (stoneClopenMap (B := B)) ↔ IsStoneClopen W := by
  constructor
  · rintro ⟨x, rfl⟩
    exact isStoneClopen_basic x
  · rintro ⟨⟨S₁, hW₁⟩, ⟨S₂, hW₂⟩⟩
    let _ := Classical.decEq B
    have hcov : (⋃ x ∈ (S₁ ∪ S₂), stoneClopenMap x) = Set.univ := by
      ext U
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hU : U ∈ W
      · rw [hW₁] at hU
        rcases Set.mem_iUnion₂.mp hU with ⟨x, hx, hUx⟩
        exact ⟨x, Or.inl hx, hUx⟩
      · have hUc : U ∈ Wᶜ := hU
        rw [hW₂] at hUc
        rcases Set.mem_iUnion₂.mp hUc with ⟨y, hy, hUy⟩
        exact ⟨y, Or.inr hy, hUy⟩
    rcases (stone_basic_cover_compact_iff (S₁ ∪ S₂)).mp hcov with ⟨T, hTS, hTcov, _⟩
    let _ : DecidablePred (fun x : B => x ∈ S₁) := Classical.decPred _
    let T₁ : Finset B := T.filter (fun x => x ∈ S₁)
    refine ⟨T₁.sup id, ?_⟩
    rw [stoneClopenMap_finset_sup]
    ext U
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨x, hxT₁, hxU⟩
      have hxS₁ : x ∈ S₁ := (Finset.mem_filter.mp hxT₁).right
      rw [hW₁]
      exact Set.mem_biUnion hxS₁ hxU
    · intro hUW
      have hUmem : U ∈ ⋃ x ∈ T, stoneClopenMap x := by
        rw [hTcov]
        trivial
      rcases Set.mem_iUnion₂.mp hUmem with ⟨x, hxT, hxU⟩
      rcases hTS hxT with hxS₁ | hxS₂
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hxS₁⟩, hxU⟩
      · have hUc : U ∈ Wᶜ := by
          rw [hW₂]
          exact Set.mem_biUnion hxS₂ hxU
        exact False.elim (hUc hUW)

/-- M. H. Stone's order-duality isomorphism `B ≃o StoneClopen B` (1936, locator not verified
offline). -/
noncomputable def stoneDualityOrderIso (B : Type u) [BooleanAlgebra B] :
    B ≃o StoneClopen B where
  toFun x := ⟨stoneClopenMap x, isStoneClopen_basic x⟩
  invFun W := Classical.choose ((mem_range_stoneClopenMap_iff W.carrier).mpr W.isClopen)
  left_inv x := stoneClopenMap_injective
    (Classical.choose_spec ((mem_range_stoneClopenMap_iff (stoneClopenMap x)).mpr
      (isStoneClopen_basic x)))
  right_inv W := StoneClopen.ext
    (Classical.choose_spec ((mem_range_stoneClopenMap_iff W.carrier).mpr W.isClopen))
  map_rel_iff' := stoneClopenMap_le_iff _ _

/-- M. H. Stone's representation, basic-cover compactness, and clopen characterization (1936,
locator not verified offline). -/
theorem stone_representation_compact_and_clopen_iff {B : Type u} [BooleanAlgebra B] :
    (∀ x : B, (stoneDualityOrderIso B x).carrier = stoneClopenMap x) ∧
    Function.Injective (stoneClopenMap (B := B)) ∧
    stoneClopenMap (⊤ : B) = Set.univ ∧
    stoneClopenMap (⊥ : B) = ∅ ∧
    (∀ x y : B, stoneClopenMap (x ⊓ y) = stoneClopenMap x ∩ stoneClopenMap y) ∧
    (∀ x y : B, stoneClopenMap (x ⊔ y) = stoneClopenMap x ∪ stoneClopenMap y) ∧
    (∀ x : B, stoneClopenMap xᶜ = (stoneClopenMap x)ᶜ) ∧
    (∀ S : Set B,
      (⋃ x ∈ S, stoneClopenMap x) = Set.univ ↔
        ∃ T : Finset B, (T : Set B) ⊆ S ∧
          (⋃ x ∈ T, stoneClopenMap x) = Set.univ ∧ T.sup id = ⊤) ∧
    ∀ W : Set {F : Order.PFilter B // F.IsPrime},
      W ∈ Set.range (stoneClopenMap (B := B)) ↔ IsStoneClopen W :=
  ⟨fun _ => rfl, stoneClopenMap_injective, stoneClopenMap_top, stoneClopenMap_bot,
    stoneClopenMap_inf, stoneClopenMap_sup, stoneClopenMap_compl,
    stone_basic_cover_compact_iff, mem_range_stoneClopenMap_iff⟩

/-- A Stone-continuous map between Stone spaces of Boolean algebras `A` and `B`. -/
@[ext]
structure StoneContMap (A : Type u) (B : Type v) [BooleanAlgebra A] [BooleanAlgebra B] where
  /-- Underlying function on prime filters. -/
  toFun : {F : Order.PFilter A // F.IsPrime} → {F : Order.PFilter B // F.IsPrime}
  /-- Preimages of basic clopen sets are clopen. -/
  preimage_clopen : ∀ y : B, IsStoneClopen (toFun ⁻¹' stoneClopenMap y)

private def boundedLatticeHomPullback {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (U : {F : Order.PFilter B // F.IsPrime}) :
    {F : Order.PFilter A // F.IsPrime} :=
  let F : Order.PFilter A :=
    pfilterOfSets {a : A | f a ∈ U.val}
      (by
        change f ⊤ ∈ U.val
        rw [map_top]
        exact Order.PFilter.top_mem)
      (fun ha hb => by
        change f (_ ⊓ _) ∈ U.val
        rw [map_inf]
        exact Order.PFilter.inf_mem ha hb)
      (fun {x y} hle hx => by
        change f y ∈ U.val
        exact Order.PFilter.mem_of_le (OrderHomClass.mono f hle) hx)
  ⟨F, by
    have hbot : (⊥ : A) ∉ F := by
      change f ⊥ ∉ U.val
      rw [map_bot]
      exact primeFilter_bot_not_mem U
    refine pfilter_isPrime_of_compl_iff hbot fun a => ?_
    change f a ∈ U.val ↔ f aᶜ ∉ U.val
    rw [map_compl, primeFilter_compl_mem_iff]
    exact not_not.symm⟩

/-- Stone's contravariant morphism duality `BoundedLatticeHom A B ≃ StoneContMap B A` (1936,
locator not verified offline). -/
noncomputable def stoneHomDualityEquiv (A : Type u) (B : Type v)
    [BooleanAlgebra A] [BooleanAlgebra B] :
    BoundedLatticeHom A B ≃ StoneContMap B A where
  toFun f :=
    { toFun := boundedLatticeHomPullback f
      preimage_clopen := fun a => by
        have heq : boundedLatticeHomPullback f ⁻¹' stoneClopenMap a = stoneClopenMap (f a) := by
          ext U
          rfl
        rw [heq]
        exact isStoneClopen_basic (f a) }
  invFun g :=
    let hspec := fun a : A =>
      Classical.choose_spec ((mem_range_stoneClopenMap_iff (g.toFun ⁻¹' stoneClopenMap a)).mpr
        (g.preimage_clopen a))
    let f : A → B := fun a =>
      Classical.choose ((mem_range_stoneClopenMap_iff (g.toFun ⁻¹' stoneClopenMap a)).mpr
        (g.preimage_clopen a))
    { toFun := f
      map_sup' := fun x y => stoneClopenMap_injective (by
        rw [hspec (x ⊔ y), stoneClopenMap_sup, Set.preimage_union, ← hspec x, ← hspec y,
          stoneClopenMap_sup])
      map_inf' := fun x y => stoneClopenMap_injective (by
        rw [hspec (x ⊓ y), stoneClopenMap_inf, Set.preimage_inter, ← hspec x, ← hspec y,
          stoneClopenMap_inf])
      map_top' := stoneClopenMap_injective (by
        rw [hspec ⊤, stoneClopenMap_top, Set.preimage_univ, stoneClopenMap_top])
      map_bot' := stoneClopenMap_injective (by
        rw [hspec ⊥, stoneClopenMap_bot, Set.preimage_empty, stoneClopenMap_bot]) }
  left_inv f := by
    ext a
    apply stoneClopenMap_injective
    have hspec := Classical.choose_spec
      ((mem_range_stoneClopenMap_iff (boundedLatticeHomPullback f ⁻¹' stoneClopenMap a)).mpr
        (by
          have heq : boundedLatticeHomPullback f ⁻¹' stoneClopenMap a = stoneClopenMap (f a) := by
            ext U; rfl
          rw [heq]; exact isStoneClopen_basic (f a)))
    change stoneClopenMap (Classical.choose _) = stoneClopenMap (f a)
    rw [hspec]
    ext U
    rfl
  right_inv g := by
    apply StoneContMap.ext
    funext U
    apply Subtype.ext
    refine SetLike.ext fun a => ?_
    have hspec :
        stoneClopenMap
          (Classical.choose
            ((mem_range_stoneClopenMap_iff (g.toFun ⁻¹' stoneClopenMap a)).mpr
              (g.preimage_clopen a))) =
          g.toFun ⁻¹' stoneClopenMap a :=
      Classical.choose_spec
        ((mem_range_stoneClopenMap_iff (g.toFun ⁻¹' stoneClopenMap a)).mpr (g.preimage_clopen a))
    have hiff : U ∈ stoneClopenMap
          (Classical.choose
            ((mem_range_stoneClopenMap_iff (g.toFun ⁻¹' stoneClopenMap a)).mpr
              (g.preimage_clopen a))) ↔
        U ∈ g.toFun ⁻¹' stoneClopenMap a := by
      rw [hspec]
    exact hiff

/-- Evaluation law for Stone's contravariant morphism duality. -/
theorem stoneHomDualityEquiv_apply_mem {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (U : {F : Order.PFilter B // F.IsPrime}) (a : A) :
    a ∈ ((stoneHomDualityEquiv A B f).toFun U).val ↔ f a ∈ U.val :=
  Iff.rfl

private theorem finPrimeFilter_inf_atom {B : Type u} [BooleanAlgebra B] [Fintype B]
    (U : {F : Order.PFilter B // F.IsPrime}) :
    letI : DecidablePred (fun x : B => x ∈ U.val) := Classical.decPred _
    IsAtom ((Finset.univ.filter (fun x : B => x ∈ U.val)).inf id) := by
  let _ : DecidablePred (fun x : B => x ∈ U.val) := Classical.decPred _
  set a : B := (Finset.univ.filter (fun x : B => x ∈ U.val)).inf id
  have haU : a ∈ U.val :=
    (Order.Ideal.finsetSup_mem_iff U.val.dual).mpr fun x hx => (Finset.mem_filter.mp hx).right
  have ha_ne : a ≠ ⊥ := fun h => primeFilter_bot_not_mem U (h ▸ haU)
  refine ⟨ha_ne, fun x hxa => ?_⟩
  by_cases hxU : x ∈ U.val
  · have hle : a ≤ x := Finset.inf_le (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU⟩)
    exact False.elim (not_le_of_gt hxa hle)
  · have hxcU : xᶜ ∈ U.val := (primeFilter_compl_mem_iff U x).mpr hxU
    have hle : a ≤ xᶜ := Finset.inf_le (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ xᶜ, hxcU⟩)
    have hbot : x ≤ x ⊓ xᶜ := le_inf le_rfl (hxa.le.trans hle)
    rw [inf_compl_eq_bot] at hbot
    exact le_bot_iff.mp hbot

private def atomToPrimeFilter {B : Type u} [BooleanAlgebra B] (a : {a : B // IsAtom a}) :
    {F : Order.PFilter B // F.IsPrime} :=
  ⟨Order.PFilter.principal a.val, by
    have hbot : (⊥ : B) ∉ Order.PFilter.principal a.val := fun h =>
      a.property.left (le_bot_iff.mp h)
    refine pfilter_isPrime_of_compl_iff hbot fun x => ?_
    change a.val ≤ x ↔ ¬ a.val ≤ xᶜ
    constructor
    · intro hle hlec
      have hbot' : a.val ≤ ⊥ := by
        simpa only [inf_compl_eq_bot] using le_inf hle hlec
      exact a.property.left (le_bot_iff.mp hbot')
    · intro hnot
      by_contra hx
      have hlt : a.val ⊓ x < a.val := lt_of_le_of_ne inf_le_left fun heq =>
        hx (heq ▸ inf_le_right)
      have hbot' : a.val ⊓ x = ⊥ := a.property.right (a.val ⊓ x) hlt
      have ha : a.val = a.val ⊓ (x ⊔ xᶜ) := by
        rw [sup_compl_eq_top, inf_top_eq]
      rw [inf_sup_left, hbot', bot_sup_eq] at ha
      exact hnot ((le_of_eq ha).trans inf_le_right)⟩

private theorem finPrimeFilter_exists_atom {B : Type u} [BooleanAlgebra B] [Finite B]
    (U : {F : Order.PFilter B // F.IsPrime}) :
    ∃ a : {a : B // IsAtom a}, U = atomToPrimeFilter a := by
  let _ : Fintype B := Fintype.ofFinite B
  let _ : DecidablePred (fun x : B => x ∈ U.val) := Classical.decPred _
  refine ⟨⟨(Finset.univ.filter (fun x : B => x ∈ U.val)).inf id, finPrimeFilter_inf_atom U⟩, ?_⟩
  apply Subtype.ext
  apply Order.PFilter.ext
  ext x
  change x ∈ U.val ↔ (Finset.univ.filter (fun y : B => y ∈ U.val)).inf id ≤ x
  constructor
  · intro hxU
    exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU⟩)
  · intro hle
    have haU : (Finset.univ.filter (fun y : B => y ∈ U.val)).inf id ∈ U.val :=
      (Order.Ideal.finsetSup_mem_iff U.val.dual).mpr fun y hy => (Finset.mem_filter.mp hy).right
    exact Order.PFilter.mem_of_le hle haU

/-- Finite Boolean algebra prime-filter/atom bijection and cardinality `|B| = 2 ^ |Atoms B|`
(Stone 1936, locator not verified offline), using Mathlib's `Fintype.toCompleteAtomicBooleanAlgebra`
and `CompleteAtomicBooleanAlgebra.toSetOfIsAtom` + `Fintype.card_set`. -/
theorem finiteBoolAlg_card_eq_two_pow_atoms (B : Type u) [BooleanAlgebra B] [Fintype B]
    [Fintype {a : B // IsAtom a}] :
    Nonempty ({F : Order.PFilter B // F.IsPrime} ≃ {a : B // IsAtom a}) ∧
    Fintype.card B = 2 ^ Fintype.card {a : B // IsAtom a} := by
  have hequiv : Nonempty ({F : Order.PFilter B // F.IsPrime} ≃ {a : B // IsAtom a}) := by
    refine ⟨{
      toFun := fun U => Classical.choose (finPrimeFilter_exists_atom U)
      invFun := atomToPrimeFilter
      left_inv := fun U => (Classical.choose_spec (finPrimeFilter_exists_atom U)).symm
      right_inv := fun a => by
        have hspec := Classical.choose_spec (finPrimeFilter_exists_atom (atomToPrimeFilter a))
        set b : {x : B // IsAtom x} :=
          Classical.choose (finPrimeFilter_exists_atom (atomToPrimeFilter a))
        have hba : b.val ≤ a.val := by
          have ha : a.val ∈ (atomToPrimeFilter a).val := le_rfl
          rw [hspec] at ha
          exact ha
        have hab : a.val ≤ b.val := by
          have hb : b.val ∈ (atomToPrimeFilter b).val := le_rfl
          rw [← hspec] at hb
          exact hb
        exact Subtype.ext (le_antisymm hba hab) }⟩
  refine ⟨hequiv, ?_⟩
  let caba : CompleteAtomicBooleanAlgebra B := Fintype.toCompleteAtomicBooleanAlgebra B
  let eAtomRaw := @CompleteAtomicBooleanAlgebra.toSetOfIsAtom B caba
  let eSub : {a : B // @IsAtom B caba.toPreorder caba.toOrderBot a} ≃ {a : B // IsAtom a} :=
    Equiv.subtypeEquivRight fun _ => Iff.rfl
  let _ : DecidableEq {a : B // IsAtom a} := Classical.decEq _
  have hcard : Fintype.card B = Fintype.card (Set {a : B // IsAtom a}) :=
    Fintype.card_congr (eAtomRaw.toEquiv.trans (Equiv.setCongr eSub))
  rw [hcard, Fintype.card_set]

/-- N. G. de Bruijn and P. Erdős's infinite graph `k`-coloring theorem (1951, `iff`; locator not
verified offline). -/
theorem de_bruijn_erdos_colorable_iff {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∀ S : Finset V, (G.induce (S : Set V)).Colorable k := by
  constructor
  · rintro ⟨c⟩ S
    exact ⟨SimpleGraph.Coloring.mk (fun v => c v.val) fun h => c.valid h⟩
  · intro hfin
    cases k with
    | zero =>
      have hempty : IsEmpty V := ⟨fun v => by
        rcases hfin {v} with ⟨c⟩
        exact Fin.elim0 (c ⟨v, Finset.mem_singleton_self v⟩)⟩
      exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
    | succ m =>
      let _ := Classical.decEq V
      let cone : Finset V → Set (Finset V) := fun S => {T : Finset V | S ⊆ T}
      have hFIP : ∀ K : Finset (Set (Finset V)), (K : Set (Set (Finset V))) ⊆ Set.range cone →
          (⋂₀ (K : Set (Set (Finset V)))).Nonempty := by
        intro K hK
        let T₀ : Finset V := K.attach.biUnion fun A => Classical.choose (hK A.property)
        refine ⟨T₀, fun A hAK => ?_⟩
        have hspec := Classical.choose_spec (hK hAK)
        rw [← hspec]
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨⟨A, hAK⟩, Finset.mem_attach K _, hv⟩
      rcases Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range cone) hFIP with
        ⟨U, hU⟩
      let cT : ∀ T : Finset V, (G.induce (T : Set V)).Coloring (Fin (m + 1)) :=
        fun T => Classical.choice (hfin T)
      let f : Finset V → V → Fin (m + 1) :=
        fun T v => if hv : v ∈ T then cT T ⟨v, hv⟩ else 0
      have hexCol : ∀ v : V, ∃ c : Fin (m + 1), {T : Finset V | f T v = c} ∈ U := by
        intro v
        have hunion : (⋃ c ∈ (Set.univ : Set (Fin (m + 1))), {T : Finset V | f T v = c}) ∈ U := by
          have heq : (⋃ c ∈ (Set.univ : Set (Fin (m + 1))), {T : Finset V | f T v = c}) =
              Set.univ := by
            ext T
            simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
            exact ⟨f T v, trivial, rfl⟩
          rw [heq]
          exact U.toFilter.univ_sets
        rcases (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hunion with ⟨c, _, hcU⟩
        exact ⟨c, hcU⟩
      let col : V → Fin (m + 1) := fun v => Classical.choose (hexCol v)
      have hcol : ∀ v : V, {T : Finset V | f T v = col v} ∈ U :=
        fun v => Classical.choose_spec (hexCol v)
      refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj => ?_⟩
      have hcone : cone {u, v} ∈ U := hU ⟨{u, v}, rfl⟩
      have hinter : {T : Finset V | f T u = col u} ∩ {T : Finset V | f T v = col v} ∩
          cone {u, v} ∈ U :=
        Filter.inter_mem (Filter.inter_mem (hcol u) (hcol v)) hcone
      rcases Filter.nonempty_of_mem hinter with ⟨T, ⟨hTu, hTv⟩, hTuv⟩
      have huT : u ∈ T := hTuv (Finset.mem_insert_self u {v})
      have hvT : v ∈ T := hTuv (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hfu : f T u = cT T ⟨u, huT⟩ := by simp only [f, huT, ↓reduceDIte]
      have hfv : f T v = cT T ⟨v, hvT⟩ := by simp only [f, hvT, ↓reduceDIte]
      rw [← hTu, ← hTv, hfu, hfv]
      exact (cT T).valid hadj

/-! ### 2. Upward compactness and prime-field ultraproduct transfer -/

/-- Upward finite-to-infinite model theorem via Mathlib's first-order compactness
(K. Gödel 1930, A. I. Mal'cev 1936; locators not verified offline). -/
theorem fo_exists_infinite_model_of_arbitrarily_large {L : FirstOrder.Language.{u, v}}
    (T : L.Theory)
    (harb : ∀ N : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M),
      M ⊨ T ∧ ∃ f : Fin N → M, Function.Injective f) :
    ∃ (M : Type (max u v)) (_ : Infinite M) (_ : L.Structure M), M ⊨ T := by
  have hsat : (T ∪ L.infiniteTheory).IsSatisfiable := by
    refine FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun Δ hΔ => ?_
    let _ := Classical.decEq L.Sentence
    let _ : DecidablePred (fun σ : L.Sentence => σ ∈ L.infiniteTheory) := Classical.decPred _
    let Δinf : Finset L.Sentence := Δ.filter fun σ => σ ∈ L.infiniteTheory
    let N : ℕ := Δinf.sup fun σ =>
      if h : σ ∈ L.infiniteTheory then Classical.choose h else 0
    rcases harb (max N 1) with ⟨M, hS, hMT, fN, hfN⟩
    have _ : Nonempty M := ⟨fN ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)⟩⟩
    have hMΔ : M ⊨ (Δ : L.Theory) := by
      refine ⟨fun σ hσ => ?_⟩
      rcases hΔ hσ with hσT | hσInf
      · exact FirstOrder.Language.Theory.realize_sentence_of_mem T hσT
      · have hmem : σ ∈ Δinf := Finset.mem_filter.mpr ⟨hσ, hσInf⟩
        let k : ℕ := Classical.choose hσInf
        have hk_eq : FirstOrder.Language.Sentence.cardGe L k = σ := Classical.choose_spec hσInf
        have hk_le : k ≤ max N 1 := by
          have hle := Finset.le_sup (f := fun τ =>
            if h : τ ∈ L.infiniteTheory then Classical.choose h else 0) hmem
          have hkN : k ≤ N := by simpa only [hσInf, ↓reduceDIte] using hle
          exact le_trans hkN (le_max_left N 1)
        rw [← hk_eq, FirstOrder.Language.Sentence.realize_cardGe]
        have hfinCard : (k : Cardinal) ≤ Cardinal.mk M := by
          have hinj : Function.Injective
              (fun i : ULift.{max u v} (Fin k) =>
                fN ⟨i.down.val, Nat.lt_of_lt_of_le i.down.isLt hk_le⟩) := by
            intro i j hij
            exact ULift.ext (Fin.ext (Fin.mk.inj (hfN hij)))
          have hmk := Cardinal.mk_le_of_injective hinj
          simpa only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin] using hmk
        exact hfinCard
    exact FirstOrder.Language.Theory.Model.isSatisfiable M
  rcases hsat with ⟨M⟩
  have hMT : M ⊨ T := FirstOrder.Language.Theory.Model.mono M.is_model Set.subset_union_left
  have hMinf : M ⊨ L.infiniteTheory :=
    FirstOrder.Language.Theory.Model.mono M.is_model Set.subset_union_right
  have hInf : Infinite M := (FirstOrder.Language.model_infiniteTheory_iff L).mp hMinf
  exact ⟨M.Carrier, hInf, M.struc, hMT⟩

/-- Prime-field ultraproduct `∏_p ZMod p / U` as a `Filter.Product`. -/
abbrev PrimeUltraField (U : Ultrafilter Nat.Primes) : Type :=
  Filter.Product (U : Filter Nat.Primes) (fun p : Nat.Primes => ZMod p.val)

private theorem primeUltraField_model_field (U : Ultrafilter Nat.Primes) :
    letI : ∀ p : Nat.Primes, FirstOrder.Ring.CompatibleRing (ZMod p.val) :=
      fun p => FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
    FirstOrder.Language.Theory.field.Model (PrimeUltraField U) := by
  let _ : ∀ p : Nat.Primes, FirstOrder.Ring.CompatibleRing (ZMod p.val) :=
    fun p => FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
  let _ : ∀ p : Nat.Primes, Nonempty (ZMod p.val) := fun _ => ⟨0⟩
  refine ⟨fun φ hφ => (FirstOrder.Language.Ultraproduct.sentence_realize φ).mpr ?_⟩
  exact Filter.Eventually.of_forall fun p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    FirstOrder.Language.Theory.realize_sentence_of_mem _ hφ

/-- `noncomputable` `Field` instance on `PrimeUltraField U`, induced from Mathlib's first-order
theory of fields (`FirstOrder.Field.fieldOfModelField`) via Łoś's theorem. -/
noncomputable instance instFieldPrimeUltraField (U : Ultrafilter Nat.Primes) :
    Field (PrimeUltraField U) :=
  letI : ∀ p : Nat.Primes, FirstOrder.Ring.CompatibleRing (ZMod p.val) :=
    fun p => FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
  haveI : FirstOrder.Language.Theory.field.Model (PrimeUltraField U) := by
    exact primeUltraField_model_field U
  FirstOrder.Field.fieldOfModelField (PrimeUltraField U)

private theorem primeUltraField_realize_sentence_iff (U : Ultrafilter Nat.Primes)
    (σ : FirstOrder.Language.ring.Sentence) :
    letI := FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U)
    PrimeUltraField U ⊨ σ ↔
      {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
        ZMod p.val ⊨ σ} ∈ U := by
  let _ : ∀ p : Nat.Primes, FirstOrder.Ring.CompatibleRing (ZMod p.val) :=
    fun p => FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
  let _ : ∀ p : Nat.Primes, Nonempty (ZMod p.val) := fun _ => ⟨0⟩
  have _ : FirstOrder.Language.Theory.field.Model (PrimeUltraField U) :=
    primeUltraField_model_field U
  let e := (@FirstOrder.Ring.languageEquivEquivRingEquiv (PrimeUltraField U) (PrimeUltraField U)
    _ _ (FirstOrder.Field.compatibleRingOfModelField (PrimeUltraField U))
    (FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U))).symm (RingEquiv.refl _)
  exact (@FirstOrder.Language.StrongHomClass.realize_sentence _ _ _
    FirstOrder.Language.Ultraproduct.structure
    (FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U)).toStructure _ _ _ e σ).symm.trans
    (FirstOrder.Language.Ultraproduct.sentence_realize σ)

/-- Any nonprincipal prime-field ultraproduct `PrimeUltraField U` has characteristic zero. -/
theorem primeUltraField_charZero {U : Ultrafilter Nat.Primes}
    (hnp : (U : Filter Nat.Primes) ≤ Filter.cofinite) : CharZero (PrimeUltraField U) := by
  let _ : FirstOrder.Ring.CompatibleRing (PrimeUltraField U) :=
    FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U)
  have _ : (FirstOrder.Language.Theory.fieldOfChar 0).Model (PrimeUltraField U) := by
    simp only [FirstOrder.Language.Theory.fieldOfChar, ↓reduceIte,
      FirstOrder.Language.Theory.model_union_iff]
    refine ⟨inferInstance, ⟨?_⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    refine (primeUltraField_realize_sentence_iff U _).mpr ?_
    have hc : ({⟨q, hq⟩} : Set Nat.Primes)ᶜ ∈ U :=
      hnp (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using Set.finite_singleton _))
    refine Filter.mem_of_superset hc fun p hp => ?_
    let _ : FirstOrder.Ring.CompatibleRing (ZMod p.val) :=
      FirstOrder.Ring.compatibleRingOfRing (ZMod p.val)
    simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.realize_not,
      FirstOrder.Field.realize_eqZero]
    intro hzero
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property hq).mp
      ((ZMod.natCast_eq_zero_iff q p.val).mp hzero)))
  have _ : CharP (PrimeUltraField U) 0 :=
    FirstOrder.Field.charP_of_model_fieldOfChar 0 (PrimeUltraField U)
  exact CharP.charP_to_charZero (PrimeUltraField U)

/-- A. Robinson's (1963; locator not verified offline) prime-field characteristic-transfer theorem
directly on Mathlib's `FirstOrder.Language.ring` and `Ultrafilter Nat.Primes`:
1. Łoś equivalence (`↔`, from `FirstOrder.Language.Ultraproduct.sentence_realize`) on
   `PrimeUltraField U`.
2. Equivalence (`↔`) between holding in all nonprincipal `PrimeUltraField U` and failing in only
   finitely many prime fields `ZMod p`.
3. One-way transfer: valid in every characteristic-zero field ⇒ fails in only finitely many
   `ZMod p`.
4. One-way transfer: holds in infinitely many `ZMod p` ⇒ holds in some characteristic-zero field
   (apply to `∼σ` for the negated version). -/
theorem robinson_prime_field_transfer (σ : FirstOrder.Language.ring.Sentence) :
    (∀ U : Ultrafilter Nat.Primes,
      (letI := FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U); PrimeUltraField U ⊨ σ) ↔
        {p : Nat.Primes |
          letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ} ∈ U) ∧
    ((∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
        letI := FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U); PrimeUltraField U ⊨ σ) ↔
      {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ}.Finite) ∧
    ((∀ (K : Type) [Field K] [CharZero K] [FirstOrder.Ring.CompatibleRing K], K ⊨ σ) →
      {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ}.Finite) ∧
    ({p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ}.Infinite →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : FirstOrder.Ring.CompatibleRing K),
        K ⊨ σ) := by
  have h1 : ∀ U : Ultrafilter Nat.Primes,
      (letI := FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U); PrimeUltraField U ⊨ σ) ↔
        {p : Nat.Primes |
          letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ} ∈ U :=
    fun U => primeUltraField_realize_sentence_iff U σ
  have h2 : (∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
        letI := FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U); PrimeUltraField U ⊨ σ) ↔
      {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ}.Finite := by
    constructor
    · intro hall
      by_contra hinf
      rcases Filter.exists_ultrafilter_iff.mpr
          (Filter.cofinite_inf_principal_neBot_iff.mpr hinf) with
        ⟨U, hUle⟩
      have hholds :
          {p : Nat.Primes |
            letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ} ∈ U :=
        (h1 U).mp (hall U (hUle.trans inf_le_left))
      have hnotU :
          {p : Nat.Primes |
            letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ} ∈ U :=
        Filter.le_principal_iff.mp (hUle.trans inf_le_right)
      exact Filter.compl_notMem hholds hnotU
    · intro hfin U hnp
      refine (h1 U).mpr ?_
      have hc :
          {p : Nat.Primes |
            letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ}ᶜ ∈ U :=
        hnp (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hfin))
      exact Filter.mem_of_superset hc fun _ h => Classical.byContradiction h
  have h3 : (∀ (K : Type) [Field K] [CharZero K] [FirstOrder.Ring.CompatibleRing K], K ⊨ σ) →
      {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ σ}.Finite := by
    intro hall
    refine h2.mp fun U hnp => ?_
    let _ : CharZero (PrimeUltraField U) := primeUltraField_charZero hnp
    let _ : FirstOrder.Ring.CompatibleRing (PrimeUltraField U) :=
      FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U)
    exact hall (PrimeUltraField U)
  have h4 : {p : Nat.Primes |
        letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ}.Infinite →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : FirstOrder.Ring.CompatibleRing K),
        K ⊨ σ := by
    intro hinf
    rcases Filter.exists_ultrafilter_iff.mpr
        (Filter.cofinite_inf_principal_neBot_iff.mpr hinf) with
      ⟨U, hUle⟩
    have hnp : (U : Filter Nat.Primes) ≤ Filter.cofinite := hUle.trans inf_le_left
    have hmem :
        {p : Nat.Primes |
          letI := FirstOrder.Ring.compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ σ} ∈ U :=
      Filter.le_principal_iff.mp (hUle.trans inf_le_right)
    exact ⟨PrimeUltraField U, instFieldPrimeUltraField U, primeUltraField_charZero hnp,
      FirstOrder.Ring.compatibleRingOfRing (PrimeUltraField U), (h1 U).mpr hmem⟩
  exact ⟨h1, h2, h3, h4⟩

end Cslib.Logic.StoneDualityAndUltrafilters
