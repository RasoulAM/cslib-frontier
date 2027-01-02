/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Logic.StoneDualityUltrafiltersLosAndCompactness
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

/-!
# Verification tests for `StoneDualityUltrafiltersLosAndCompactness`

Strict-module (`import`, `0 import all`, `0` public declarations) verification of
`CslibFrontier.Foundations.Logic.StoneDualityUltrafiltersLosAndCompactness`:
1. `assert_not_exists Real`, `assert_not_exists Complex`, `assert_not_exists TopologicalSpace`.
2. Concrete binder-free full-conjunct witnesses (zero `.left`/`.right` conjunct discarding) for
   every main theorem: Tarski's four-way prime-filter characterization, FIP extension & separation
   (`Unit` and `Bool`), `primeFilterSetEquivUltrafilter`, Stone representation / basic-cover
   compactness / clopen characterization (`Bool`), contravariant Stone morphism duality, finite
   atomic cardinality (`Unit`, `Bool`, `Fin 3 → Bool`), De Bruijn–Erdős infinite graph coloring
   (`k = 0, 1, 2, 3`, including `natPathGraph` on `ℕ`), upward finite-to-infinite model compactness
   on a nonempty ring theory, and Robinson prime-field transfer on `1 + 1 ≠ 0` and
   `∃ x, x * x + 1 = 0`.
-/

namespace CslibFrontierTests.Foundations.Logic.StoneDualityUltrafiltersLosAndCompactness

open Cslib.Logic.StoneDualityAndUltrafilters

/-! ### 1. Tarski's prime-filter theorem, Stone duality, and finite atomic representation -/

private instance instDecidableIsAtom {B : Type} [BooleanAlgebra B] [Fintype B]
    [DecidableEq B] [DecidableLE B] (a : B) : Decidable (IsAtom a) :=
  decidable_of_iff (a ≠ ⊥ ∧ ∀ b : B, (b ≤ a ∧ ¬ a ≤ b) → b = ⊥) (by
    change (a ≠ ⊥ ∧ ∀ b : B, (b ≤ a ∧ ¬ a ≤ b) → b = ⊥) ↔ a ≠ ⊥ ∧ ∀ b : B, b < a → b = ⊥
    simp only [lt_iff_le_not_ge])

private def boolTruePFilter : Order.PFilter Bool :=
  Order.PFilter.principal true

private theorem boolTruePFilter_bot_not_mem : (⊥ : Bool) ∉ boolTruePFilter := by
  change ¬ (true ≤ false)
  decide

private theorem boolTruePFilter_isPrime : boolTruePFilter.IsPrime := by
  have ⟨h1, h2, h3, h4⟩ := pfilter_isPrime_four_way_iff boolTruePFilter boolTruePFilter_bot_not_mem
  have hhom : ∃ φ : BoundedLatticeHom Bool Bool, ∀ x : Bool, x ∈ boolTruePFilter ↔ φ x = true :=
    ⟨BoundedLatticeHom.id Bool, fun x => by
      change true ≤ x ↔ x = true
      cases x <;> decide⟩
  have hcomp : ∀ x : Bool, x ∈ boolTruePFilter ↔ xᶜ ∉ boolTruePFilter := h4.mpr hhom
  have hprime : ∀ x y : Bool, x ⊔ y ∈ boolTruePFilter →
      x ∈ boolTruePFilter ∨ y ∈ boolTruePFilter := h3.mpr hcomp
  have hmax : ∀ G : Order.PFilter Bool, (⊥ : Bool) ∉ G → boolTruePFilter ≤ G →
      boolTruePFilter = G := h2.mpr hprime
  exact h1.mpr hmax

private def boolTruePrimeFilter : {F : Order.PFilter Bool // F.IsPrime} :=
  ⟨boolTruePFilter, boolTruePFilter_isPrime⟩

example : IsEmpty {F : Order.PFilter Unit // F.IsPrime} := inferInstance

example : ¬ HasBoolFIP (∅ : Set Unit) := by
  intro h
  exact h ∅ (by simp only [Finset.coe_empty, Set.Subset.rfl]) rfl

example :
    (∀ (U : {F : Order.PFilter Unit // F.IsPrime}) (x : Unit),
      x ∈ U.val ↔ primeFilterEquivBoolHom Unit U x = true) ∧
    ¬ HasBoolFIP (∅ : Set Unit) ∧
    (∀ F : Order.PFilter Unit, (⊥ : Unit) ∉ F →
      ∃ U : {G : Order.PFilter Unit // G.IsPrime}, F ≤ U.val) ∧
    ¬ (∃ U : {F : Order.PFilter Unit // F.IsPrime}, () ∈ U.val ∧ () ∉ U.val) ∧
    (¬ Nontrivial Unit ∧ ¬ Nonempty {F : Order.PFilter Unit // F.IsPrime}) := by
  have ⟨h1, h2, h3, h4, h5⟩ := tarski_ultrafilter_extension_and_separation (B := Unit)
  have hne : ¬ Nonempty {F : Order.PFilter Unit // F.IsPrime} :=
    not_nonempty_iff.mpr (instIsEmptyPrimeFilterOfSubsingleton (B := Unit))
  refine ⟨h1, ?_, h3, ?_, fun hnt => hne (h5.mp hnt), hne⟩
  · intro hfip
    rcases (h2 ∅).mp hfip with ⟨U, _⟩
    exact hne ⟨U⟩
  · intro hex
    exact ((h4 () ()).mpr hex) le_rfl

example :
    (primeFilterEquivBoolHom Bool boolTruePrimeFilter true = true ∧
      primeFilterEquivBoolHom Bool boolTruePrimeFilter false = false) ∧
    HasBoolFIP ({true} : Set Bool) ∧
    (∃ U : {G : Order.PFilter Bool // G.IsPrime}, boolTruePFilter ≤ U.val) ∧
    (∃ U : {F : Order.PFilter Bool // F.IsPrime}, true ∈ U.val ∧ false ∉ U.val) ∧
    Nonempty {F : Order.PFilter Bool // F.IsPrime} := by
  have ⟨h1, h2, h3, h4, h5⟩ := tarski_ultrafilter_extension_and_separation (B := Bool)
  have ht : primeFilterEquivBoolHom Bool boolTruePrimeFilter true = true :=
    (h1 boolTruePrimeFilter true).mp (by change true ≤ true; decide)
  have hf : primeFilterEquivBoolHom Bool boolTruePrimeFilter false = false := by
    cases h : primeFilterEquivBoolHom Bool boolTruePrimeFilter false
    · rfl
    · exact False.elim (boolTruePFilter_bot_not_mem ((h1 boolTruePrimeFilter false).mpr h))
  have hfip : HasBoolFIP ({true} : Set Bool) :=
    (h2 {true}).mpr ⟨boolTruePrimeFilter, by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      change true ≤ true
      decide⟩
  have hext : ∃ U : {G : Order.PFilter Bool // G.IsPrime}, boolTruePFilter ≤ U.val :=
    h3 boolTruePFilter boolTruePFilter_bot_not_mem
  have hsep : ∃ U : {F : Order.PFilter Bool // F.IsPrime}, true ∈ U.val ∧ false ∉ U.val :=
    (h4 true false).mp (by decide)
  have hne : Nonempty {F : Order.PFilter Bool // F.IsPrime} := h5.mp inferInstance
  exact ⟨⟨ht, hf⟩, hfip, hext, hsep, hne⟩

example :
    ((∀ G : Order.PFilter Bool, (⊥ : Bool) ∉ G → boolTruePFilter ≤ G → boolTruePFilter = G) ∧
      (∀ x y : Bool, x ⊔ y ∈ boolTruePFilter → x ∈ boolTruePFilter ∨ y ∈ boolTruePFilter) ∧
      (∀ x : Bool, x ∈ boolTruePFilter ↔ xᶜ ∉ boolTruePFilter) ∧
      ∃ φ : BoundedLatticeHom Bool Bool, ∀ x : Bool, x ∈ boolTruePFilter ↔ φ x = true) := by
  have ⟨h1, h2, h3, h4⟩ := pfilter_isPrime_four_way_iff boolTruePFilter boolTruePFilter_bot_not_mem
  have hmax := h1.mp boolTruePFilter_isPrime
  have hprime := h2.mp hmax
  have hcomp := h3.mp hprime
  have hhom := h4.mp hcomp
  exact ⟨hmax, hprime, hcomp, hhom⟩

example : ∃ i ∈ ({false, true} : Finset Bool), i ∈ boolTruePrimeFilter.val :=
  primeFilter_mem_finset_sup boolTruePrimeFilter ({false, true} : Finset Bool) id (by
    change true ≤ ({false, true} : Finset Bool).sup id
    decide)

example :
    ∃ U : {F : Order.PFilter (Set (Fin 3)) // F.IsPrime},
      ({(0 : Fin 3)} : Set (Fin 3)) ∈ primeFilterSetEquivUltrafilter (Fin 3) U ∧
      ({(0 : Fin 3)} : Set (Fin 3)) ∈ U.val ∧
      ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) ∉ primeFilterSetEquivUltrafilter (Fin 3) U ∧
      ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) ∉ U.val := by
  let U := (primeFilterSetEquivUltrafilter (Fin 3)).symm (pure (0 : Fin 3))
  have hmem0 : ({(0 : Fin 3)} : Set (Fin 3)) ∈ primeFilterSetEquivUltrafilter (Fin 3) U := by
    dsimp only [U]
    rw [Equiv.apply_symm_apply]
    exact Set.mem_singleton_self (0 : Fin 3)
  have hnot12 : ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) ∉
      primeFilterSetEquivUltrafilter (Fin 3) U := by
    dsimp only [U]
    rw [Equiv.apply_symm_apply]
    change (0 : Fin 3) ∉ ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3))
    decide
  exact ⟨U, hmem0, (primeFilterSetEquivUltrafilter_mem U _).mp hmem0,
    hnot12, fun h => hnot12 ((primeFilterSetEquivUltrafilter_mem U _).mpr h)⟩

example :
    (stoneDualityOrderIso Bool true).carrier = stoneClopenMap true ∧
    stoneClopenMap (true : Bool) ≠ stoneClopenMap (false : Bool) ∧
    stoneClopenMap (⊤ : Bool) = Set.univ ∧
    stoneClopenMap (⊥ : Bool) = ∅ ∧
    stoneClopenMap (true ⊓ false) = stoneClopenMap true ∩ stoneClopenMap false ∧
    stoneClopenMap (true ⊔ false) = stoneClopenMap true ∪ stoneClopenMap false ∧
    stoneClopenMap (true : Bool)ᶜ = (stoneClopenMap (true : Bool))ᶜ ∧
    (∃ T : Finset Bool, (T : Set Bool) ⊆ ({true, false} : Set Bool) ∧
      (⋃ x ∈ T, stoneClopenMap x) = Set.univ ∧ T.sup id = ⊤) ∧
    IsStoneClopen (stoneClopenMap (true : Bool)) ∧
    (Set.univ : Set {F : Order.PFilter Bool // F.IsPrime}) ∈
      Set.range (stoneClopenMap (B := Bool)) := by
  have ⟨hiso, hinj, htop, hbot, hinf, hsup, hcompl, hcomp, hclopen⟩ :=
    stone_representation_compact_and_clopen_iff (B := Bool)
  have hcov : (⋃ x ∈ ({true, false} : Set Bool), stoneClopenMap x) = Set.univ := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    refine ⟨true, Or.inl rfl, ?_⟩
    exact Order.PFilter.top_mem
  have huniv_clopen : IsStoneClopen (Set.univ : Set {F : Order.PFilter Bool // F.IsPrime}) :=
    ⟨⟨{true, false}, hcov.symm⟩, ⟨∅, by simp only [Set.compl_univ, Set.mem_empty_iff_false,
      Set.iUnion_of_empty, Set.iUnion_empty]⟩⟩
  exact ⟨hiso true, fun heq => Bool.false_ne_true (hinj heq).symm, htop, hbot, hinf true false,
    hsup true false, hcompl true, (hcomp {true, false}).mp hcov,
    (hclopen (stoneClopenMap true)).mp ⟨true, rfl⟩,
    (hclopen Set.univ).mpr huniv_clopen⟩

example :
    true ∈ ((stoneHomDualityEquiv Bool Bool (BoundedLatticeHom.id Bool)).toFun
      boolTruePrimeFilter).val ∧
    false ∉ ((stoneHomDualityEquiv Bool Bool (BoundedLatticeHom.id Bool)).toFun
      boolTruePrimeFilter).val := by
  have ht := stoneHomDualityEquiv_apply_mem (BoundedLatticeHom.id Bool) boolTruePrimeFilter true
  have hf := stoneHomDualityEquiv_apply_mem (BoundedLatticeHom.id Bool) boolTruePrimeFilter false
  exact ⟨ht.mpr (by change true ≤ true; decide), fun h => boolTruePFilter_bot_not_mem (hf.mp h)⟩

example :
    Nonempty ({F : Order.PFilter Unit // F.IsPrime} ≃ {a : Unit // IsAtom a}) ∧
    Fintype.card Unit = 2 ^ Fintype.card {a : Unit // IsAtom a} ∧
    Fintype.card Unit = 1 ∧ Fintype.card {a : Unit // IsAtom a} = 0 := by
  have ⟨heq, hcard⟩ := finiteBoolAlg_card_eq_two_pow_atoms Unit
  exact ⟨heq, hcard, rfl, by decide⟩

example :
    Nonempty ({F : Order.PFilter Bool // F.IsPrime} ≃ {a : Bool // IsAtom a}) ∧
    Fintype.card Bool = 2 ^ Fintype.card {a : Bool // IsAtom a} ∧
    Fintype.card Bool = 2 ∧ Fintype.card {a : Bool // IsAtom a} = 1 := by
  have ⟨heq, hcard⟩ := finiteBoolAlg_card_eq_two_pow_atoms Bool
  exact ⟨heq, hcard, rfl, by decide⟩

private instance instDecidableLEFin3Bool : DecidableLE (Fin 3 → Bool) := fun _ _ =>
  Fintype.decidableForallFintype

example :
    Nonempty ({F : Order.PFilter (Fin 3 → Bool) // F.IsPrime} ≃ {a : Fin 3 → Bool // IsAtom a}) ∧
    Fintype.card (Fin 3 → Bool) = 2 ^ Fintype.card {a : Fin 3 → Bool // IsAtom a} ∧
    Fintype.card (Fin 3 → Bool) = 8 ∧ Fintype.card {a : Fin 3 → Bool // IsAtom a} = 3 := by
  have ⟨heq, hcard⟩ := finiteBoolAlg_card_eq_two_pow_atoms (Fin 3 → Bool)
  exact ⟨heq, hcard, by decide, by decide⟩

/-! ### 2. De Bruijn–Erdős infinite graph coloring (`k = 0, 1, 2, 3`) -/

example : (⊥ : SimpleGraph Empty).Colorable 0 :=
  (de_bruijn_erdos_colorable_iff (⊥ : SimpleGraph Empty) 0).mpr fun _ =>
    ⟨SimpleGraph.Coloring.mk (fun v => Empty.elim v.val) fun {v} => Empty.elim v.val⟩

example : ¬ (⊤ : SimpleGraph PUnit).Colorable 0 := by
  intro h
  have hfin := (de_bruijn_erdos_colorable_iff (⊤ : SimpleGraph PUnit) 0).mp h {PUnit.unit}
  rcases hfin with ⟨c⟩
  exact Fin.elim0 (c ⟨PUnit.unit, Finset.mem_singleton_self PUnit.unit⟩)

example : (⊥ : SimpleGraph ℕ).Colorable 1 :=
  (de_bruijn_erdos_colorable_iff (⊥ : SimpleGraph ℕ) 1).mpr fun _ =>
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => False.elim h⟩

example : ¬ (⊤ : SimpleGraph (Fin 2)).Colorable 1 := by
  intro h
  rcases h with ⟨c⟩
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hne := c.valid h01
  have heq : c 0 = c 1 := Subsingleton.elim _ _
  exact hne heq

private def natPathGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

example : natPathGraph.Colorable 2 := by
  refine (de_bruijn_erdos_colorable_iff natPathGraph 2).mpr fun S => ?_
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt v.val (by decide)⟩) ?_⟩
  intro u v hadj heq
  have hmod : u.val % 2 = v.val % 2 := Fin.mk.inj heq
  change u.val + 1 = v.val ∨ v.val + 1 = u.val at hadj
  rcases hadj with h | h <;> omega

example : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  intro h
  rcases h with ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have hv01 : (c 0).val ≠ (c 1).val := fun hv => h01 (Fin.ext hv)
  have hv02 : (c 0).val ≠ (c 2).val := fun hv => h02 (Fin.ext hv)
  have hv12 : (c 1).val ≠ (c 2).val := fun hv => h12 (Fin.ext hv)
  omega

example : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk id fun h => h⟩

/-! ### 3. Upward compactness and Robinson prime-field transfer -/

open FirstOrder FirstOrder.Language FirstOrder.Ring

private def ringTwoEqZeroSentence : Language.ring.Sentence :=
  ((1 : Language.ring.Term Empty) + 1).equal 0

private def ringTwoNeZeroSentence : Language.ring.Sentence :=
  ∼ringTwoEqZeroSentence

private def ringNegOneIsSquareSentence : Language.ring.Sentence :=
  ∃' (((Term.var (Sum.inr 0) : Language.ring.Term (Empty ⊕ Fin 1)) *
    Term.var (Sum.inr 0) + 1).bdEqual 0)

private theorem realize_ringTwoEqZero (R : Type) [Ring R] [CompatibleRing R] :
    (R ⊨ ringTwoEqZeroSentence) ↔ (1 + 1 : R) = 0 := by
  simp only [ringTwoEqZeroSentence, Sentence.Realize, Formula.Realize, Term.equal,
    BoundedFormula.realize_bdEqual, Term.realize_relabel, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_one, FirstOrder.Ring.realize_zero]

private theorem realize_ringTwoNeZero (R : Type) [Ring R] [CompatibleRing R] :
    (R ⊨ ringTwoNeZeroSentence) ↔ (1 + 1 : R) ≠ 0 := by
  simp only [ringTwoNeZeroSentence, Sentence.realize_not, realize_ringTwoEqZero]

private theorem realize_ringNegOneIsSquare (R : Type) [Ring R] [CompatibleRing R] :
    (R ⊨ ringNegOneIsSquareSentence) ↔ ∃ x : R, x * x + 1 = 0 := by
  simp only [ringNegOneIsSquareSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one, FirstOrder.Ring.realize_zero,
    Term.realize_var, Sum.elim_inr]
  refine exists_congr fun a => ?_
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, Fin.snoc_last]

example :
    ∃ (M : Type) (_ : Infinite M) (_ : Language.ring.Structure M),
      M ⊨ ({ringTwoNeZeroSentence} : Language.ring.Theory) := by
  refine fo_exists_infinite_model_of_arbitrarily_large
    ({ringTwoNeZeroSentence} : Language.ring.Theory) fun N => ?_
  rcases Nat.exists_infinite_primes (max N 3) with ⟨p, hpge, hpprime⟩
  have hp3 : 3 ≤ p := le_trans (le_max_right N 3) hpge
  have hpN : N ≤ p := le_trans (le_max_left N 3) hpge
  let _ : NeZero p := ⟨by omega⟩
  let _ : CompatibleRing (ZMod p) := compatibleRingOfRing (ZMod p)
  refine ⟨ZMod p, (compatibleRingOfRing (ZMod p)).toStructure, ?_,
    fun i : Fin N => (i.val : ZMod p), fun i j hij => ?_⟩
  · refine ⟨fun σ hσ => ?_⟩
    rw [Set.mem_singleton_iff.mp hσ, realize_ringTwoNeZero]
    intro h2
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · have hi : i.val < p := Nat.lt_of_lt_of_le i.isLt hpN
    have hj : j.val < p := Nat.lt_of_lt_of_le j.isLt hpN
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

private theorem robinson_transfer_two_ne_zero_witness :
    (∃ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite ∧
      (letI := compatibleRingOfRing (PrimeUltraField U);
        PrimeUltraField U ⊨ ringTwoNeZeroSentence)) ∧
    {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ ringTwoNeZeroSentence}.Finite ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      K ⊨ ringTwoNeZeroSentence) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      ¬ K ⊨ ringTwoEqZeroSentence) ∧
    (¬ ∀ (K : Type) [Field K] [CharZero K] [CompatibleRing K], K ⊨ ringTwoEqZeroSentence) ∧
    (∃ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite ∧
      ¬ (letI := compatibleRingOfRing (PrimeUltraField U);
        PrimeUltraField U ⊨ ringTwoEqZeroSentence)) := by
  have ⟨h1, h2, h3, h4⟩ := robinson_prime_field_transfer ringTwoNeZeroSentence
  have hchar0 : ∀ (K : Type) [Field K] [CharZero K] [CompatibleRing K],
      K ⊨ ringTwoNeZeroSentence := by
    intro K _ _ _
    rw [realize_ringTwoNeZero K]
    intro h2z
    have hcast : ((2 : ℕ) : K) = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h2z
    have h0 : (2 : ℕ) = 0 := Nat.cast_eq_zero.mp hcast
    omega
  have hfin : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ ringTwoNeZeroSentence}.Finite :=
    h3 hchar0
  have hall_np : ∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
      letI := compatibleRingOfRing (PrimeUltraField U);
      PrimeUltraField U ⊨ ringTwoNeZeroSentence :=
    h2.mpr hfin
  let U₀ : Ultrafilter Nat.Primes := Filter.hyperfilter Nat.Primes
  have hU₀ : (U₀ : Filter Nat.Primes) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  have hU₀_mem : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoNeZeroSentence} ∈ U₀ :=
    (h1 U₀).mp (hall_np U₀ hU₀)
  have hinf_pos : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoNeZeroSentence}.Infinite := by
    intro hfin_pos
    have hc : {p : Nat.Primes |
        letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoNeZeroSentence}ᶜ ∈ U₀ :=
      hU₀ (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hfin_pos))
    exact Filter.compl_notMem hU₀_mem hc
  have hK_pos := h4 hinf_pos
  have hK_neg : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      ¬ K ⊨ ringTwoEqZeroSentence := by
    rcases hK_pos with ⟨K, hF, hCZ, hCR, hsat⟩
    exact ⟨K, hF, hCZ, hCR, (Sentence.realize_not K).mp hsat⟩
  have ⟨h1e, h2e, h3e, _⟩ := robinson_prime_field_transfer ringTwoEqZeroSentence
  have hinf_eq_neg : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val);
      ¬ ZMod p.val ⊨ ringTwoEqZeroSentence}.Infinite := by
    refine hinf_pos.mono fun p hp => ?_
    let _ : CompatibleRing (ZMod p.val) := compatibleRingOfRing (ZMod p.val)
    exact (Sentence.realize_not (ZMod p.val)).mp hp
  have hnot_all_eq : ¬ ∀ (K : Type) [Field K] [CharZero K] [CompatibleRing K],
      K ⊨ ringTwoEqZeroSentence := fun hall => hinf_eq_neg (h3e hall)
  have hnot_u0 : ¬ (letI := compatibleRingOfRing (PrimeUltraField U₀);
      PrimeUltraField U₀ ⊨ ringTwoEqZeroSentence) := by
    intro hsat
    have hmem : {p : Nat.Primes |
        letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoEqZeroSentence} ∈ U₀ :=
      (h1e U₀).mp hsat
    have hsub : {p : Nat.Primes |
        letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoEqZeroSentence} ⊆
        {p : Nat.Primes |
          letI := compatibleRingOfRing (ZMod p.val); ¬ ZMod p.val ⊨ ringTwoNeZeroSentence} := by
      intro p hp hne
      let _ : CompatibleRing (ZMod p.val) := compatibleRingOfRing (ZMod p.val)
      exact (Sentence.realize_not (ZMod p.val)).mp hne hp
    have hfin_eq : {p : Nat.Primes |
        letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoEqZeroSentence}.Finite :=
      hfin.subset hsub
    have hc : {p : Nat.Primes |
        letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringTwoEqZeroSentence}ᶜ ∈ U₀ :=
      hU₀ (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hfin_eq))
    exact Filter.compl_notMem hmem hc
  have _ : ¬ (∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
      letI := compatibleRingOfRing (PrimeUltraField U);
      PrimeUltraField U ⊨ ringTwoEqZeroSentence) := fun hall => hinf_eq_neg (h2e.mp hall)
  exact ⟨⟨U₀, hU₀, (h1 U₀).mpr hU₀_mem⟩, hfin, hK_pos, hK_neg, hnot_all_eq, ⟨U₀, hU₀, hnot_u0⟩⟩

private theorem infinite_primes_of_unbounded {S : Set Nat.Primes}
    (hunb : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ p ∈ S) : S.Infinite := by
  intro hfin
  let T : Finset Nat.Primes := hfin.toFinset
  let N : ℕ := T.sup fun p => p.val
  rcases hunb N with ⟨p, hgt, hpS⟩
  have hpT : p ∈ T := hfin.mem_toFinset.mpr hpS
  have hle : p.val ≤ N := Finset.le_sup (f := fun q : Nat.Primes => q.val) hpT
  omega

private theorem exists_prime_gt_neg_one_sq (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧
      (letI := compatibleRingOfRing (ZMod p.val); ZMod p.val ⊨ ringNegOneIsSquareSentence) := by
  let a : ℕ := 2 * (n + 1).factorial
  let m : ℕ := a ^ 2 + 1
  have hm_ne : m ≠ 1 := by
    have hf : 1 ≤ (n + 1).factorial := Nat.factorial_pos (n + 1)
    have ha : 2 ≤ a := by omega
    have hsq : 4 ≤ a ^ 2 := by nlinarith
    omega
  let p : ℕ := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm_ne
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hgt : n < p := by
    by_contra hle
    have hpf : p ∣ (n + 1).factorial := Nat.dvd_factorial hp.pos (by omega)
    have hpa : p ∣ a := dvd_mul_of_dvd_right hpf 2
    have hpa2 : p ∣ a ^ 2 := dvd_pow hpa (by decide)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpa2).mp hpm
    exact hp.not_dvd_one hp1
  refine ⟨⟨p, hp⟩, hgt, ?_⟩
  let _ : CompatibleRing (ZMod p) := compatibleRingOfRing (ZMod p)
  rw [realize_ringNegOneIsSquare (ZMod p)]
  refine ⟨(a : ZMod p), ?_⟩
  have hzero : ((m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
  simpa only [m, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one, sq] using hzero

private theorem exists_prime_dvd_mod_four_eq_three :
    ∀ k : ℕ, k % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p % 4 = 3 := by
  intro k
  refine Nat.strongRecOn k fun m ih hm => ?_
  let p : ℕ := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpm
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact False.elim (hp_ne2 h2)
    · exact hodd
  by_cases hp3 : p % 4 = 3
  · exact ⟨p, hp, hpm, hp3⟩
  · have hp1 : p % 4 = 1 := by omega
    set q : ℕ := m / p
    have hmul : p * q = m := Nat.mul_div_cancel' hpm
    have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
    have hq3 : q % 4 = 3 := by
      have hmod : (p * q) % 4 = 3 := by rw [hmul]; exact hm
      have hmul_mod : (p * q) % 4 = ((p % 4) * (q % 4)) % 4 := Nat.mul_mod p q 4
      rw [hp1, one_mul] at hmul_mod
      omega
    rcases ih q hq_lt hq3 with ⟨r, hr, hrq, hr3⟩
    exact ⟨r, hr, hrq.trans ⟨p, by rw [mul_comm, hmul]⟩, hr3⟩

private theorem exists_prime_gt_not_neg_one_sq (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧
      (letI := compatibleRingOfRing (ZMod p.val);
        ¬ ZMod p.val ⊨ ringNegOneIsSquareSentence) := by
  let f : ℕ := (n + 1).factorial
  have hf : 1 ≤ f := Nat.factorial_pos (n + 1)
  let m : ℕ := 4 * f - 1
  have hm3 : m % 4 = 3 := by omega
  rcases exists_prime_dvd_mod_four_eq_three m hm3 with ⟨p, hp, hpm, hp3⟩
  have hgt : n < p := by
    by_contra hle
    have hpf : p ∣ f := Nat.dvd_factorial hp.pos (by omega)
    have hp4f : p ∣ 4 * f := dvd_mul_of_dvd_right hpf 4
    have hm1 : m + 1 = 4 * f := by omega
    rw [← hm1] at hp4f
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpm).mp hp4f
    exact hp.not_dvd_one hp1
  refine ⟨⟨p, hp⟩, hgt, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CompatibleRing (ZMod p) := compatibleRingOfRing (ZMod p)
  rw [realize_ringNegOneIsSquare (ZMod p)]
  rintro ⟨x, hx⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul, zero_add] at hx
    exact one_ne_zero hx
  have hx2 : x ^ 2 = -1 := by
    rw [sq]
    exact eq_neg_of_add_eq_zero_left hx
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
  have hodd_exp : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [hodd_exp, pow_mul, hx2] at hflt
  have hneg1 : (-1 : ZMod p) ^ (2 * (p / 4) + 1) = -1 := Odd.neg_one_pow ⟨p / 4, rfl⟩
  rw [hneg1] at hflt
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have h11 : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [hflt]
        _ = 0 := neg_add_cancel 1
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h11
  have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

private theorem robinson_transfer_neg_one_sq_witness :
    (letI := compatibleRingOfRing (ZMod 5); ZMod 5 ⊨ ringNegOneIsSquareSentence) ∧
    (letI := compatibleRingOfRing (ZMod 3); ¬ ZMod 3 ⊨ ringNegOneIsSquareSentence) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      K ⊨ ringNegOneIsSquareSentence) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      ¬ K ⊨ ringNegOneIsSquareSentence) ∧
    (¬ ∀ (K : Type) [Field K] [CharZero K] [CompatibleRing K],
      K ⊨ ringNegOneIsSquareSentence) ∧
    (¬ ∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
      letI := compatibleRingOfRing (PrimeUltraField U);
      PrimeUltraField U ⊨ ringNegOneIsSquareSentence) ∧
    (∃ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite ∧
      (letI := compatibleRingOfRing (PrimeUltraField U);
        PrimeUltraField U ⊨ ringNegOneIsSquareSentence)) := by
  have ⟨h1, h2, h3, h4⟩ := robinson_prime_field_transfer ringNegOneIsSquareSentence
  have ⟨_, _, _, h4n⟩ := robinson_prime_field_transfer (∼ringNegOneIsSquareSentence)
  have hinf_pos : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val);
      ZMod p.val ⊨ ringNegOneIsSquareSentence}.Infinite :=
    infinite_primes_of_unbounded exists_prime_gt_neg_one_sq
  have hinf_neg : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val);
      ¬ ZMod p.val ⊨ ringNegOneIsSquareSentence}.Infinite :=
    infinite_primes_of_unbounded exists_prime_gt_not_neg_one_sq
  have hinf_not : {p : Nat.Primes |
      letI := compatibleRingOfRing (ZMod p.val);
      ZMod p.val ⊨ ∼ringNegOneIsSquareSentence}.Infinite := by
    refine hinf_neg.mono fun p hp => ?_
    let _ : CompatibleRing (ZMod p.val) := compatibleRingOfRing (ZMod p.val)
    exact (Sentence.realize_not (ZMod p.val)).mpr hp
  have hK_pos := h4 hinf_pos
  have hK_neg : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : CompatibleRing K),
      ¬ K ⊨ ringNegOneIsSquareSentence := by
    rcases h4n hinf_not with ⟨K, hF, hCZ, hCR, hsat⟩
    exact ⟨K, hF, hCZ, hCR, (Sentence.realize_not K).mp hsat⟩
  have hnot_all_K : ¬ ∀ (K : Type) [Field K] [CharZero K] [CompatibleRing K],
      K ⊨ ringNegOneIsSquareSentence := fun hall => hinf_neg (h3 hall)
  have hnot_all_U : ¬ ∀ U : Ultrafilter Nat.Primes, (U : Filter Nat.Primes) ≤ Filter.cofinite →
      letI := compatibleRingOfRing (PrimeUltraField U);
      PrimeUltraField U ⊨ ringNegOneIsSquareSentence := fun hall => hinf_neg (h2.mp hall)
  rcases Filter.exists_ultrafilter_iff.mpr
      (Filter.cofinite_inf_principal_neBot_iff.mpr hinf_pos) with
    ⟨U, hUle⟩
  have hU_sat : letI := compatibleRingOfRing (PrimeUltraField U);
      PrimeUltraField U ⊨ ringNegOneIsSquareSentence :=
    (h1 U).mpr (Filter.le_principal_iff.mp (hUle.trans inf_le_right))
  have hz5 : letI := compatibleRingOfRing (ZMod 5); ZMod 5 ⊨ ringNegOneIsSquareSentence := by
    let _ : CompatibleRing (ZMod 5) := compatibleRingOfRing (ZMod 5)
    rw [realize_ringNegOneIsSquare (ZMod 5)]
    exact ⟨2, by decide⟩
  have hz3 : letI := compatibleRingOfRing (ZMod 3); ¬ ZMod 3 ⊨ ringNegOneIsSquareSentence := by
    let _ : CompatibleRing (ZMod 3) := compatibleRingOfRing (ZMod 3)
    rw [realize_ringNegOneIsSquare (ZMod 3)]
    rintro ⟨x, hx⟩
    revert hx
    revert x
    decide
  exact ⟨hz5, hz3, hK_pos, hK_neg, hnot_all_K, hnot_all_U, ⟨U, hUle.trans inf_le_left, hU_sat⟩⟩

end CslibFrontierTests.Foundations.Logic.StoneDualityUltrafiltersLosAndCompactness
