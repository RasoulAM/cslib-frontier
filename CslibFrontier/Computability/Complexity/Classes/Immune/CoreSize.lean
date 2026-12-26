/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Immune.CoreDensity
public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Complexity.Classes.EXP.Berman
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.PriorityDiagonal
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Complexity core sizes and exponential-density cores

This module provides an independent native formulation of census functions, exponential lower
density, `P`-incompressibility, exponential-density complexity cores for `P` (and polynomial
complexity cores) for `≤_m^p`-hard problems for `E` and `EXP`, `E`-decidable exponentially
dense cores for `E`-complete and `EXP`-complete problems, and the infinite-complement contrast
with `P`-bi-immune problems in `E`, in the library's binary `MultiTapeTM` / arbitrary-encoding
(`enc : α ↪ List Bool`) model. The constructions and results are inspired by themes from
[Juedes and Lutz][JuedesLutz1995], [Berman][Berman1976], [Berman][Berman1977],
[Balcázar and Schöning][BalcazarSchoening1985], and [Orponen and Schöning][OrponenSchoening1986].

Material formal-setting differences from classical paper accounts:

* `Cslib.Complexity.census`, `Cslib.Complexity.IsExpDense`, and the `PolyTimeHard` /
  `PolyTimeComplete` core theorems are stated over arbitrary injective binary encodings
  `enc : α ↪ List Bool` (using binary multi-tape Turing machines with finite state sets).
* `Cslib.Complexity.IsExpDense` states the lower bound in the length-bounded form
  `∃ k n₀, ∀ n ≥ n₀, 2 ^ n ≤ census enc X ((n + 1) ^ k)`, matching the witness shape of
  `Cslib.Complexity.PolyTimeComplete.exponential_density_of_E` and
  `Cslib.Complexity.PolyTimeComplete.exponential_density_of_EXP`, rather than writing a real
  exponent `2 ^ (n ^ ε)`.
* `Cslib.Complexity.collisionSet` orders `List Bool` by `Cslib.Complexity.Ladner.index`, and
  `Cslib.Complexity.IsPIncompressible`, `Cslib.Complexity.Incompressible.language`, and
  `Cslib.Complexity.IsPolyTimeCore.compl_infinite_of_polyTimeComplete_E` / `_EXP` are specialized
  to bit strings (`encBits`).
* `Cslib.Complexity.Incompressible.language` is built via a 3-way priority diagonalization using
  the shared scheduler `Cslib.Complexity.PriorityDiagonal` and a separate `List Bool`
  course-of-values bit table, rather than mirroring a specific paper construction.

Primary-source theorem numbers, page locators, and exact correspondence with [JuedesLutz1995] have
not yet been verified against the original text, and no source coverage is claimed.

## Construction

To handle arbitrary `≤_m^p`-hard problems (not merely complete ones, whose reductions upgrade to
`≤₁,ₗᵢ` via `Cslib.Complexity.PolyTimeComplete.lengthIncreasingOneOne_of_E`), we construct a single
bit-string language `Cslib.Complexity.Incompressible.language ∈ E encBits` that is simultaneously:

1. **`P`-bi-immune** (`Cslib.Complexity.Incompressible.isBiImmune_language`), so `Set.univ` is a
   polynomial complexity core of it; and
2. **`P`-incompressible** (`Cslib.Complexity.Incompressible.isPIncompressible_language`), meaning
   every polynomial-time function respecting membership in the language has a finite collision set
   (`Cslib.Complexity.collisionSet`).

Requirements `3 * i` and `3 * i + 1` force indexed machine `i` (when accepting infinitely many
words) to accept both a member and a non-member of the language, while requirement `3 * i + 2`
waits for machine `i` (run via `Turing.MultiTapeTM.Universal.runWord`) to emit the same output on
`word n` and an earlier `word m` (`m < n`) within `n` steps. Because readiness does not depend on
earlier membership bits, actions are scheduled directly by `Cslib.Complexity.PriorityDiagonal`, and
a second course-of-values pass over `List Bool` flips the membership bit of `word n` against
`word m` whenever a collision requirement `3 * i + 2` acts.

## Main definitions

* `Cslib.Complexity.census`: the census function `|X ∩ Σ^{≤ n}|` under an encoding `enc`.
* `Cslib.Complexity.IsExpDense`: almost-everywhere exponential lower density
  (`∃ k n₀, ∀ n ≥ n₀, 2 ^ n ≤ census enc X ((n + 1) ^ k)`).
* `Cslib.Complexity.collisionSet`, `Cslib.Complexity.IsPIncompressible`: collision sets and
  polynomial-time incompressibility.
* `Cslib.Complexity.Incompressible.language`: a `P`-bi-immune, `P`-incompressible language in `E`.

## Main results

* `Cslib.Complexity.census_univ_encBits`, `Cslib.Complexity.mem_SPARSE_iff_exists_poly_census`,
  `Cslib.Complexity.IsExpDense.notMem_SPARSE`, `Cslib.Complexity.IsExpDense.infinite`: basic
  census and exponential-density properties.
* `Cslib.Complexity.IsComplexityCore.image_of_polyTimeReducible`,
  `Cslib.Complexity.IsExpDense.of_injOn_cofinite`: transport of cores and exponential density
  under polynomial-time reductions.
* `Cslib.Complexity.exists_mem_E_isBiImmune_isPIncompressible`: `E` contains a `P`-bi-immune,
  `P`-incompressible language.
* `Cslib.Complexity.PolyTimeHard.exists_isExpDense_isComplexityCore_P_E`,
  `Cslib.Complexity.PolyTimeHard.exists_isExpDense_isComplexityCore_P_EXP`,
  `Cslib.Complexity.PolyTimeHard.notMem_APT_of_E`,
  `Cslib.Complexity.PolyTimeHard.notMem_APT_of_EXP`: exponentially dense complexity cores
  for `P` (hence polynomial complexity cores, and `∉ APT`) for every `≤_m^p`-hard problem for
  `E` or `EXP` under any encoding.
* `Cslib.Complexity.PolyTimeComplete.exists_mem_E_isExpDense_isPolyTimeCore_E`,
  `Cslib.Complexity.PolyTimeComplete.exists_mem_E_isExpDense_isPolyTimeCore_EXP`,
  `Cslib.Complexity.BoundedHalting.exists_mem_E_isExpDense_isPolyTimeCore`: `E`-decidable
  exponentially dense complexity cores for `E`-complete and `EXP`-complete problems (including
  `BoundedHalting`).
* `Cslib.Complexity.IsPolyTimeCore.compl_infinite_of_polyTimeComplete_E`,
  `Cslib.Complexity.IsPolyTimeCore.compl_infinite_of_polyTimeComplete_EXP`: every polynomial
  complexity core of an `E`-complete or `EXP`-complete bit-string problem has infinite complement
  in both the problem and its complement, contrasting with `BiImmune.language`.

## References

* [J. L. Balcázar, U. Schöning, *Bi-immune sets for complexity classes*][BalcazarSchoening1985]
* [L. Berman, *On the structure of complete sets: almost everywhere complexity and infinitely often
  speedup*][Berman1976]
* [L. Berman, *Polynomial Reducibilities and Complete Sets*][Berman1977]
* [D. W. Juedes, J. H. Lutz, *The complexity and distribution of hard problems*][JuedesLutz1995]
* [P. Orponen, U. Schöning, *The density and complexity of polynomial cores for intractable
  sets*][OrponenSchoening1986]
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Complexity

/-! ### Census function and exponential density -/

section CensusAndDensity

variable {α : Type*} {enc : α ↪ List Bool} {X Y : Set α}

/-- **The census function** `census enc X n`: the number of members of `X` whose encoding has
length at most `n`. -/
noncomputable def census (enc : α ↪ List Bool) (X : Set α) (n : ℕ) : ℕ :=
  Set.ncard {a ∈ X | (enc a).length ≤ n}

theorem census_eq_encard (enc : α ↪ List Bool) (X : Set α) (n : ℕ) :
    (census enc X n : ℕ∞) = {a ∈ X | (enc a).length ≤ n}.encard :=
  (finite_setOf_length_le (enc := enc) X n).cast_ncard_eq

theorem census_mono {m n : ℕ} (hmn : m ≤ n) : census enc X m ≤ census enc X n :=
  Set.ncard_le_ncard (fun _ ha => ⟨ha.1, ha.2.trans hmn⟩) (finite_setOf_length_le (enc := enc) X n)

theorem census_subset (hXY : X ⊆ Y) (n : ℕ) : census enc X n ≤ census enc Y n :=
  Set.ncard_le_ncard (fun _ ha => ⟨hXY ha.1, ha.2⟩) (finite_setOf_length_le (enc := enc) Y n)

theorem census_union_le (X Y : Set α) (n : ℕ) :
    census enc (X ∪ Y) n ≤ census enc X n + census enc Y n :=
  (Set.ncard_le_ncard
    (fun _ ha => by
      rcases ha with ⟨h | h, hn⟩
      · exact .inl ⟨h, hn⟩
      · exact .inr ⟨h, hn⟩)
    ((finite_setOf_length_le (enc := enc) X n).union
      (finite_setOf_length_le (enc := enc) Y n))).trans
    (Set.ncard_union_le _ _)

/-- **The census of all bit strings up to length `n` is `2 ^ (n + 1) - 1`.** -/
theorem census_univ_encBits (n : ℕ) : census encBits Set.univ n = 2 ^ (n + 1) - 1 := by
  have heq : {w ∈ (Set.univ : Set (List Bool)) | (encBits w).length ≤ n} =
      (BitString.shortWords n : Set (List Bool)) := by
    ext w
    simp [BitString.mem_shortWords]
  rw [census, heq, Set.ncard_coe_finset, BitString.card_shortWords]

/-- **Sparseness in terms of the census function**: `X ∈ SPARSE enc` iff `census enc X` is
polynomially bounded. -/
theorem mem_SPARSE_iff_exists_poly_census :
    X ∈ SPARSE enc ↔ ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n, census enc X n ≤ p n := by
  simp only [mem_SPARSE, ← census_eq_encard, Nat.cast_le]

/-- **Exponential lower density** (after [JuedesLutz1995]): `X` is exponentially dense under `enc`
when there exist `k, n₀` such that for all `n ≥ n₀`, at least `2 ^ n` elements of `X` have
encodings of length at most `(n + 1) ^ k`. Matches the witness shape of
`Cslib.Complexity.PolyTimeComplete.exponential_density_of_E`. -/
def IsExpDense (enc : α ↪ List Bool) (X : Set α) : Prop :=
  ∃ k n₀ : ℕ, ∀ n ≥ n₀, 2 ^ n ≤ census enc X ((n + 1) ^ k)

theorem isExpDense_iff :
    IsExpDense enc X ↔ ∃ k n₀ : ℕ, ∀ n ≥ n₀, 2 ^ n ≤ census enc X ((n + 1) ^ k) := Iff.rfl

theorem IsExpDense.of_subset (h : IsExpDense enc X) (hXY : X ⊆ Y) : IsExpDense enc Y :=
  let ⟨k, n₀, hk⟩ := h
  ⟨k, n₀, fun n hn => (hk n hn).trans (census_subset hXY _)⟩

/-- **Exponentially dense sets are not sparse.** -/
theorem IsExpDense.notMem_SPARSE (h : IsExpDense enc X) : X ∉ SPARSE enc := by
  obtain ⟨k, n₀, hk⟩ := h
  intro hsp
  obtain ⟨p, hp, hpc⟩ := mem_SPARSE_iff_exists_poly_census.mp hsp
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  have hq : PolynomiallyBounded fun n => c * ((n + 1) ^ k + 1) ^ d := by fun_prop
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hq.eventually_lt_two_pow
  let n := max n₀ n₁
  have h1 := hk n (le_max_left _ _)
  have h2 := (hpc ((n + 1) ^ k)).trans (hcd ((n + 1) ^ k))
  have h3 := hn₁ n (le_max_right _ _)
  omega

/-- **Exponentially dense sets are infinite.** -/
theorem IsExpDense.infinite (h : IsExpDense enc X) : X.Infinite :=
  fun hfin => h.notMem_SPARSE hfin.mem_SPARSE

/-- **All bit strings form an exponentially dense set.** -/
theorem isExpDense_univ_encBits : IsExpDense encBits Set.univ := by
  refine ⟨1, 0, fun n _ => ?_⟩
  rw [pow_one, census_univ_encBits]
  have : 2 ^ n < 2 ^ (n + 1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end CensusAndDensity

section CoreTransport

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {X : Set α}

/-- **Transport of complexity cores along `≤_m^p`-reductions**: the image of a `P`-core of `A`
under any polynomial-time many-one reduction from `A` to `B` is a `P`-core of `B`. -/
theorem IsComplexityCore.image_of_polyTimeReducible {A : Set α} {B : Set β} {r : α → β}
    (hr : ComputableInPolyTime r enc encB) (hred : ∀ a, a ∈ A ↔ r a ∈ B)
    (hcore : IsComplexityCore (P enc) A X) :
    IsComplexityCore (P encB) B (r '' X) := by
  refine isComplexityCore_iff.mpr fun D hD hDB => ?_
  have hpreP : r ⁻¹' D ∈ P enc :=
    PolyTimeReducible.mem_P ⟨r, hr, fun _ => Iff.rfl⟩ hD
  have hpreSide : r ⁻¹' D ⊆ A ∨ r ⁻¹' D ⊆ Aᶜ :=
    hDB.imp (fun h a ha => (hred a).mpr (h ha)) fun h a ha => mt (hred a).mp (h ha)
  exact ((isComplexityCore_iff.mp hcore _ hpreP hpreSide).image r).subset
    fun _ ⟨hyD, x, hxX, hxy⟩ => ⟨x, ⟨by simpa [hxy] using hyD, hxX⟩, hxy⟩

/-- **Exponential density of images under co-finitely injective polynomial-time maps**: if `r` is
polynomial-time from bit strings to `α` and injective on a co-finite set `U`, then `r '' U` is
exponentially dense under `enc`. -/
theorem IsExpDense.of_injOn_cofinite {r : List Bool → α}
    (hr : ComputableInPolyTime r encBits enc) {U : Set (List Bool)}
    (hUc : Uᶜ.Finite) (hinj : Set.InjOn r U) :
    IsExpDense enc (r '' U) := by
  classical
  obtain ⟨c, d, hlen⟩ := hr.polyBounded_length.exists_le
  let N₀ : ℕ := hUc.toFinset.sup List.length + 1
  refine ⟨d + 1, max N₀ c, fun n hn => ?_⟩
  have hU : (BitString.wordsOfLength n : Set (List Bool)) ⊆ U := by
    intro w hw
    by_contra hwc
    have hwl : w.length = n := BitString.mem_wordsOfLength.mp (Finset.mem_coe.mp hw)
    have hle := Finset.le_sup (f := List.length) (hUc.mem_toFinset.mpr hwc)
    omega
  let img : Finset α := (BitString.wordsOfLength n).image r
  have hsub : (img : Set α) ⊆ {a ∈ r '' U | (enc a).length ≤ (n + 1) ^ (d + 1)} := by
    intro _ hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hwl : w.length = n := BitString.mem_wordsOfLength.mp hw
    have hrle : (enc (r w)).length ≤ c * (n + 1) ^ d := by
      simpa only [encBits_apply, hwl] using hlen w
    refine ⟨⟨w, hU hw, rfl⟩, hrle.trans ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  calc 2 ^ n = (BitString.wordsOfLength n).card := by rw [BitString.card_wordsOfLength]
    _ = img.card := (Finset.card_image_of_injOn (hinj.mono hU)).symm
    _ = Set.ncard (img : Set α) := (Set.ncard_coe_finset img).symm
    _ ≤ census enc (r '' U) ((n + 1) ^ (d + 1)) :=
        Set.ncard_le_ncard hsub (finite_setOf_length_le (enc := enc) (r '' U) _)

end CoreTransport

/-! ### `P`-incompressibility and 3-way priority diagonalization in `E` -/

section PIncompressible

/-- **The collision set** of `f : List Bool → List Bool` (after [JuedesLutz1995]): words `w` that
share their `f`-image with some word of strictly smaller `Ladner.index`. -/
def collisionSet (f : List Bool → List Bool) : Set (List Bool) :=
  {w | ∃ u : List Bool, Ladner.index u < Ladner.index w ∧ f u = f w}

theorem mem_collisionSet_iff {f : List Bool → List Bool} {w : List Bool} :
    w ∈ collisionSet f ↔ ∃ u : List Bool, Ladner.index u < Ladner.index w ∧ f u = f w := Iff.rfl

/-- A bit-string language `H` is **`P`-incompressible** (after [JuedesLutz1995]) when every
polynomial-time function `f : List Bool → List Bool` respecting membership in `H` has a finite
collision set. -/
def IsPIncompressible (H : Set (List Bool)) : Prop :=
  ∀ f : List Bool → List Bool, ComputableInPolyTime f encBits encBits →
    (∀ u v, f u = f v → (u ∈ H ↔ v ∈ H)) → (collisionSet f).Finite

theorem isPIncompressible_iff {H : Set (List Bool)} :
    IsPIncompressible H ↔ ∀ f : List Bool → List Bool, ComputableInPolyTime f encBits encBits →
      (∀ u v, f u = f v → (u ∈ H ↔ v ∈ H)) → (collisionSet f).Finite := Iff.rfl

/-- **Every polynomial-time many-one reduction out of a `P`-incompressible language is injective
on a co-finite set.** -/
theorem IsPIncompressible.exists_cofinite_injOn {α : Type} {encA : α ↪ List Bool}
    {H : Set (List Bool)} {A : Set α} (hinc : IsPIncompressible H) {r : List Bool → α}
    (hr : ComputableInPolyTime r encBits encA) (hred : ∀ w, w ∈ H ↔ r w ∈ A) :
    ∃ U : Set (List Bool), Uᶜ.Finite ∧ Set.InjOn r U := by
  let f : List Bool → List Bool := fun w => encA (r w)
  have hf : ComputableInPolyTime f encBits encBits :=
    (ComputableInPolyTime.of_eq (f := encA) (encOut := encBits) fun _ => rfl).comp hr
  have hresp : ∀ u v, f u = f v → (u ∈ H ↔ v ∈ H) := fun u v h => by
    rw [hred u, hred v, encA.injective h]
  refine ⟨(collisionSet f)ᶜ, by simpa using hinc f hf hresp, fun u hu v hv huv => ?_⟩
  have hfeq : f u = f v := congrArg encA huv
  rcases lt_trichotomy (Ladner.index u) (Ladner.index v) with hlt | heq | hgt
  · exact absurd ⟨u, hlt, hfeq⟩ hv
  · exact Function.LeftInverse.injective Ladner.word_index heq
  · exact absurd ⟨v, hgt, hfeq.symm⟩ hu

end PIncompressible

namespace Incompressible

open Ladner
open Cslib.ForMathlib.List (courseOfValues courseOfValues_eq length_courseOfValues)

private def sameWordAt (i n m : ℕ) : Bool :=
  let d := decodeDesc (undelimit (word i))
  let rn := runWord d (word n) n
  let rm := runWord d (word m) n
  rn.isSome && rm.isSome && decide (rm.getD [] = rn.getD [])

private def hasCollision (i n : ℕ) : Bool :=
  (List.range n).any fun m => sameWordAt i n m

private def collIdx (i n : ℕ) : ℕ :=
  ((List.range n).find? fun m => sameWordAt i n m).getD 0

private def ready (e n : ℕ) : Bool :=
  if e % 3 = 2 then hasCollision (e / 3) n
  else decide (runIndexed (e / 3) (word n) n = ([eBit true], true))

private def act (n : ℕ) : ℕ := PriorityDiagonal.act ready n

private def bitStep (T : List Bool) : Bool :=
  let a := act T.length
  if a = 0 then false
  else if (a - 1) % 3 = 0 then true
  else if (a - 1) % 3 = 1 then false
  else !T.getD (collIdx ((a - 1) / 3) T.length) false

private def bitTable (n : ℕ) : List Bool := courseOfValues bitStep n

private def bit (n : ℕ) : Bool := bitStep (bitTable n)

/-- **A `P`-bi-immune, `P`-incompressible language in `E`.** -/
def language : Set (List Bool) := {w | bit (index w) = true}

private example : [] ∉ language := by
  have h0 : index [] = 0 := by decide
  have ha : act 0 = 0 := Nat.eq_zero_of_le_zero (PriorityDiagonal.act_le ready 0)
  simp [language, h0, bit, bitStep, bitTable, length_courseOfValues, ha]

private theorem computableInPolyTime_sameWordAt :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => sameWordAt p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encBool := by
  fun_prop [sameWordAt]

private theorem computableInPolyTime_hasCollision :
    ComputableInPolyTime (fun p : ℕ × ℕ => hasCollision p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h := computableInPolyTime_sameWordAt
  fun_prop [hasCollision]

private theorem computableInPolyTime_collIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ => collIdx p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have h := computableInPolyTime_sameWordAt
  fun_prop [collIdx]

private theorem computableInPolyTime_act :
    ComputableInPolyTime act encUnary encUnary := by
  have h := computableInPolyTime_hasCollision
  exact PriorityDiagonal.computableInPolyTime_act (by fun_prop [ready])

private theorem computableInPolyTime_bitStep :
    ComputableInPolyTime bitStep encBits encBool := by
  have h1 := computableInPolyTime_act
  have h2 := computableInPolyTime_collIdx
  fun_prop [bitStep]

/-- **The language lies in `E`.** -/
theorem language_mem_E : language ∈ E encBits := by
  have h1 := computableInPolyTime_bitStep
  have h2 : ComputableInPolyTime bitTable encUnary encBits := .bitsCourseOfValues h1
  exact setOf_index_mem_E_of_computableInPolyTime (by fun_prop [bit])

/-- **The language is `P`-bi-immune.** -/
theorem isBiImmune_language : IsBiImmune (P encBits) language := by
  rw [isBiImmune_P_iff]
  intro B hB hinf
  have hslot {r : ℕ} (hr : r < 2) (i n : ℕ) :
      ready (3 * i + r) n = decide (runIndexed i (word n) n = ([eBit true], true)) := by
    have hdiv : (3 * i + r) / 3 = i := by omega
    have hmod : (3 * i + r) % 3 ≠ 2 := by omega
    simp only [ready, hdiv, hmod, ↓reduceIte]
  obtain ⟨_, n₀, hn₀, ha₀⟩ :=
    PriorityDiagonal.exists_act_mem_of_P (hslot (r := 0) (by omega)) hB hinf
  obtain ⟨_, n₁, hn₁, ha₁⟩ :=
    PriorityDiagonal.exists_act_mem_of_P (hslot (r := 1) (by omega)) hB hinf
  exact ⟨⟨word n₀, hn₀, by simp [language, index_word, bit, bitStep, bitTable,
      length_courseOfValues, act, ha₀]⟩,
    ⟨word n₁, hn₁, by simp [language, index_word, bit, bitStep, bitTable,
      length_courseOfValues, act, ha₁]⟩⟩

private theorem sameWordAt_iff {i n m : ℕ} :
    sameWordAt i n m = true ↔ ∃ o : List Bool,
      runWord (decodeDesc (undelimit (word i))) (word n) n = some o ∧
      runWord (decodeDesc (undelimit (word i))) (word m) n = some o := by
  dsimp only [sameWordAt]
  cases runWord (decodeDesc (undelimit (word i))) (word n) n <;>
    cases runWord (decodeDesc (undelimit (word i))) (word m) n <;>
    simp

private theorem collIdx_spec {i n : ℕ} (h : hasCollision i n = true) :
    collIdx i n < n ∧ sameWordAt i n (collIdx i n) = true := by
  unfold collIdx
  cases hf : (List.range n).find? (fun m => sameWordAt i n m) with
  | none =>
    obtain ⟨m, hm, hsm⟩ := List.any_eq_true.mp h
    exact absurd hsm (by simpa using List.find?_eq_none.mp hf m hm)
  | some m =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

/-- **The language is `P`-incompressible** (after [JuedesLutz1995]). -/
theorem isPIncompressible_language : IsPIncompressible language := by
  intro f hf hresp
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨t, _, ht, -, k, State, _, tm, htm⟩ := hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hrun (x : List Bool) : (tm.runFrom (tm.initCfg x) (t x.length)).Halted ∧
      (tm.runFrom (tm.initCfg x) (t x.length)).output = f x := (htm x).runFrom_of_le le_rfl
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow ht)
  obtain ⟨i, -, hdesc⟩ := exists_index_ge (desc eS eBit tm) 0
  have hdiv : (3 * i + 2) / 3 = i := by omega
  have hmod : (3 * i + 2) % 3 = 2 := by omega
  have hinfty : ∀ N, ∃ n ≥ N, ready (3 * i + 2) n = true := by
    intro N
    let M := max (max L N) ((Finset.range L).sup t + 1)
    obtain ⟨w, ⟨u, huw, hfuw⟩, hw⟩ :=
      (hinf.sdiff (List.finite_length_lt Bool (M + 1))).nonempty
    simp only [Set.mem_ofPred_eq, not_lt] at hw
    have hidx := word_index w ▸ two_pow_length_word_le (index w)
    have hpow (x : ℕ) (hx : x ≤ w.length) : x < 2 ^ w.length :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) hx)
    have htw : t w.length ≤ index w := by
      have := hL w.length (by omega)
      omega
    have htu : t u.length ≤ index w := by
      by_cases hul : u.length < L
      · have := Finset.le_sup (f := t) (Finset.mem_range.mpr hul)
        have := hpow M (by omega)
        omega
      · have := hL u.length (not_lt.mp hul)
        have := word_index u ▸ two_pow_length_word_le (index u)
        omega
    have hN : N ≤ index w := by
      have := hpow N (by omega)
      omega
    refine ⟨index w, hN, ?_⟩
    simp only [ready, hmod, ↓reduceIte, hdiv, hasCollision, List.any_eq_true, List.mem_range]
    refine ⟨index u, huw, sameWordAt_iff.mpr ⟨f w, ?_, ?_⟩⟩
    · rw [hdesc, word_index, runWord_desc_of_halted eS tm (hrun w).1 htw, (hrun w).2]
    · rw [hdesc, word_index, runWord_desc_of_halted eS tm (hrun u).1 htu, (hrun u).2, hfuw]
  obtain ⟨n, hn⟩ := PriorityDiagonal.exists_act_eq_succ hinfty
  have hcoll : hasCollision i n = true := by
    simpa only [ready, hmod, ↓reduceIte, hdiv] using PriorityDiagonal.ready_of_act_eq_succ hn
  obtain ⟨hm_lt, hsame⟩ := collIdx_spec hcoll
  obtain ⟨o, hwn, hwm⟩ := sameWordAt_iff.mp hsame
  have hout {w : List Bool} (h : runWord (decodeDesc (undelimit (word i))) w n = some o) :
      o = f w := by
    rw [hdesc, runWord_desc] at h
    split_ifs at h with hhalt
    exact (Option.some_injective _ h).symm.trans ((htm w).1.output_eq_of_halted hhalt)
  have hbit_flip : bit n = !bit (collIdx i n) := by
    have hlen : (bitTable n).length = n := length_courseOfValues bitStep n
    have hget : (bitTable n)[collIdx i n]?.getD false = bit (collIdx i n) := by
      rw [bitTable, courseOfValues_eq, List.getElem?_map, List.getElem?_range hm_lt]
      rfl
    rw [bit, bitStep]
    simp [hlen, act, hn, hdiv, hget]
  have hiff := hresp (word (collIdx i n)) (word n) ((hout hwm).symm.trans (hout hwn))
  simp [language, index_word, hbit_flip] at hiff

end Incompressible

/-- **`E` contains a language that is both `P`-bi-immune and `P`-incompressible**
(after [JuedesLutz1995]). -/
theorem exists_mem_E_isBiImmune_isPIncompressible :
    ∃ H ∈ E encBits, IsBiImmune (P encBits) H ∧ IsPIncompressible H :=
  ⟨Incompressible.language, Incompressible.language_mem_E,
    Incompressible.isBiImmune_language, Incompressible.isPIncompressible_language⟩

/-! ### Exponential-density core lower bounds -/

section CoreSizes

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-- **Exponential-density complexity cores for `E`-hard problems** (after [JuedesLutz1995]): every
`≤_m^p`-hard problem for `E` under any encoding `encA` has an exponentially dense complexity core
for `P` (which is in particular a polynomial complexity core via
`IsComplexityCore.isPolyTimeCore`; using `IsComplexityCore` avoids vacuity when `A` is
undecidable). -/
theorem PolyTimeHard.exists_isExpDense_isComplexityCore_P_E (hA : PolyTimeHard @E encA A) :
    ∃ X : Set α, IsExpDense encA X ∧ IsComplexityCore (P encA) A X := by
  obtain ⟨r, hr, hred⟩ := hA encBits Incompressible.language Incompressible.language_mem_E
  obtain ⟨U, hUc, hinj⟩ := Incompressible.isPIncompressible_language.exists_cofinite_injOn hr hred
  have hcoreH : IsComplexityCore (P encBits) Incompressible.language U :=
    ((isBiImmune_iff_isComplexityCore_univ.mp Incompressible.isBiImmune_language).2.2).subset
      (Set.subset_univ U)
  exact ⟨r '' U, IsExpDense.of_injOn_cofinite hr hUc hinj,
    hcoreH.image_of_polyTimeReducible hr hred⟩

/-- **Exponential-density complexity cores for `EXP`-hard problems** (after [JuedesLutz1995]):
every `≤_m^p`-hard problem for `EXP` under any encoding `encA` has an exponentially dense
complexity core for `P` (hence a polynomial complexity core via
`IsComplexityCore.isPolyTimeCore`). -/
theorem PolyTimeHard.exists_isExpDense_isComplexityCore_P_EXP (hA : PolyTimeHard @EXP encA A) :
    ∃ X : Set α, IsExpDense encA X ∧ IsComplexityCore (P encA) A X :=
  PolyTimeHard.exists_isExpDense_isComplexityCore_P_E fun _ enc B hB =>
    hA enc B (E_subset_EXP hB)

/-- **No `≤_m^p`-hard problem for `E` lies in `APT`.** -/
theorem PolyTimeHard.notMem_APT_of_E (hA : PolyTimeHard @E encA A) : A ∉ APT encA := fun hAPT =>
  let ⟨_, hdense, hcore⟩ := hA.exists_isExpDense_isComplexityCore_P_E
  hdense.notMem_SPARSE (hcore.isPolyTimeCore.mem_SPARSE_of_mem_APT hAPT)

/-- **No `≤_m^p`-hard problem for `EXP` lies in `APT`.** -/
theorem PolyTimeHard.notMem_APT_of_EXP (hA : PolyTimeHard @EXP encA A) : A ∉ APT encA :=
  PolyTimeHard.notMem_APT_of_E fun _ enc B hB => hA enc B (E_subset_EXP hB)

/-! ### `E`-decidable exponentially dense cores for `E`- and `EXP`-complete problems -/

private theorem range_mem_E_of_lengthIncreasing {r : List Bool → α}
    (hr : ComputableInPolyTime r encBits encA)
    (hinc : ∀ w : List Bool, w.length < (encA (r w)).length) :
    Set.range r ∈ E encA := by
  let Ψ : List Bool × ℕ → Bool := fun p =>
    (List.range p.2).any fun j => decide (encA (r (Ladner.word j)) = p.1)
  have hΨ : ComputableInPolyTime Ψ (encProd encBits encUnary) encBool := by
    have he : ComputableInPolyTime (fun a : α => encA a) encA encBits := .of_eq fun _ => rfl
    unfold Ψ
    polytime
  obtain ⟨k, c₁, c₂, m, State, hF, tm, htm⟩ :=
    mem_E_iff.mp (setOf_mem_E_of_computableInPolyTime_pad hΨ)
  have hmem (a : α) : a ∈ Set.range r ↔ Ψ (encA a, 2 ^ (encA a).length) = true := by
    simp only [Set.mem_range, Ψ, List.any_eq_true, List.mem_range, decide_eq_true_eq,
      encA.injective.eq_iff]
    refine ⟨?_, fun ⟨j, _, hj⟩ => ⟨Ladner.word j, hj⟩⟩
    rintro ⟨w, rfl⟩
    have h1 := Ladner.index_add_two_le w
    have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (hinc w)
    exact ⟨Ladner.index w, by omega, by rw [Ladner.word_index]⟩
  refine mem_E_iff.mpr ⟨k, c₁, c₂, m, State, hF, tm, fun a => ?_⟩
  have hind : indicator (Set.range r) a =
      indicator {y : List Bool | Ψ (y, 2 ^ y.length) = true} (encA a) := by
    simp [indicator, hmem a]
  simpa only [hind, encBits_apply] using htm (encA a)

private theorem exists_mem_E_isExpDense_isPolyTimeCore_of_lengthIncreasing
    (hred : PolyTimeLengthIncreasingOneOneReducible encBits encA BiImmune.language A) :
    ∃ X ∈ E encA, IsExpDense encA X ∧ IsPolyTimeCore encA A X := by
  obtain ⟨r, ⟨hr, hinj, hinc⟩, hmem⟩ := hred
  have hcoreB : IsComplexityCore (P encBits) BiImmune.language Set.univ :=
    (isBiImmune_iff_isComplexityCore_univ.mp BiImmune.isBiImmune_language).2.2
  exact ⟨Set.range r, range_mem_E_of_lengthIncreasing hr hinc,
    Set.image_univ ▸ IsExpDense.of_injOn_cofinite hr (by simp) hinj.injOn,
    (Set.image_univ ▸ hcoreB.image_of_polyTimeReducible hr hmem).isPolyTimeCore⟩

/-- **`E`-decidable exponentially dense polynomial complexity cores for `E`-complete problems**:
combining `PolyTimeComplete.lengthIncreasingOneOne_of_E` (after [Berman1977]) with
`BiImmune.language ∈ E`, every `≤_m^p`-complete problem for `E` has an exponentially dense
polynomial complexity core in `E`. -/
theorem PolyTimeComplete.exists_mem_E_isExpDense_isPolyTimeCore_E
    (hA : PolyTimeComplete @E encA A) :
    ∃ X ∈ E encA, IsExpDense encA X ∧ IsPolyTimeCore encA A X :=
  exists_mem_E_isExpDense_isPolyTimeCore_of_lengthIncreasing
    (hA.lengthIncreasingOneOne_of_E BiImmune.language_mem_E)

/-- **`E`-decidable exponentially dense polynomial complexity cores for `EXP`-complete
problems.** -/
theorem PolyTimeComplete.exists_mem_E_isExpDense_isPolyTimeCore_EXP
    (hA : PolyTimeComplete @EXP encA A) :
    ∃ X ∈ E encA, IsExpDense encA X ∧ IsPolyTimeCore encA A X :=
  exists_mem_E_isExpDense_isPolyTimeCore_of_lengthIncreasing
    (hA.lengthIncreasingOneOne_of_EXP (E_subset_EXP BiImmune.language_mem_E))

/-- **Bounded halting with a binary time bound has an `E`-decidable exponentially dense
polynomial complexity core.** -/
theorem BoundedHalting.exists_mem_E_isExpDense_isPolyTimeCore :
    ∃ X ∈ E encBits, IsExpDense encBits X ∧ IsPolyTimeCore encBits BoundedHalting X :=
  BoundedHalting.polyTimeComplete_E.exists_mem_E_isExpDense_isPolyTimeCore_E

/-! ### Core-size upper-bound contrast for complete problems -/

private theorem IsPolyTimeCore.compl_infinite_of_subsets {A X : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hcore : IsPolyTimeCore encBits A X)
    (hsub : (∃ B ∈ P encBits, B.Infinite ∧ B ⊆ A) ∧ (∃ B ∈ P encBits, B.Infinite ∧ B ⊆ Aᶜ)) :
    (A ∩ Xᶜ).Infinite ∧ (Aᶜ ∩ Xᶜ).Infinite := by
  have hcc := isComplexityCore_iff.mp (hcore.isComplexityCore hdec)
  obtain ⟨⟨B₁, hP₁, hi₁, hs₁⟩, ⟨B₀, hP₀, hi₀, hs₀⟩⟩ := hsub
  refine ⟨(hi₁.sdiff (hcc B₁ hP₁ (.inl hs₁))).mono ?_,
    (hi₀.sdiff (hcc B₀ hP₀ (.inr hs₀))).mono ?_⟩
  · rintro _ ⟨h, hn⟩
    exact ⟨hs₁ h, fun hx => hn ⟨h, hx⟩⟩
  · rintro _ ⟨h, hn⟩
    exact ⟨hs₀ h, fun hx => hn ⟨h, hx⟩⟩

/-- **Every polynomial complexity core of an `E`-complete bit-string problem misses infinite
`P`-subsets of both `A` and `Aᶜ` (in particular has infinite complement)**, from Berman's
non-immunity theorem (after [Berman1976], [JuedesLutz1995]). This contrasts with
`BiImmune.language ∈ E`, whose core `Set.univ` has census `2 ^ (n + 1) - 1`. -/
theorem IsPolyTimeCore.compl_infinite_of_polyTimeComplete_E {A X : Set (List Bool)}
    (hA : PolyTimeComplete @E encBits A) (hcore : IsPolyTimeCore encBits A X) :
    (A ∩ Xᶜ).Infinite ∧ (Aᶜ ∩ Xᶜ).Infinite :=
  hcore.compl_infinite_of_subsets (isDecidable_of_mem_E hA.1)
    (exists_infinite_subset_mem_P_of_polyTimeComplete_E hA)

/-- **Every polynomial complexity core of an `EXP`-complete bit-string problem misses infinite
`P`-subsets of both `A` and `Aᶜ`.** -/
theorem IsPolyTimeCore.compl_infinite_of_polyTimeComplete_EXP {A X : Set (List Bool)}
    (hA : PolyTimeComplete @EXP encBits A) (hcore : IsPolyTimeCore encBits A X) :
    (A ∩ Xᶜ).Infinite ∧ (Aᶜ ∩ Xᶜ).Infinite :=
  hcore.compl_infinite_of_subsets (isDecidable_of_mem_EXP hA.1)
    (exists_infinite_subset_mem_P_of_polyTimeComplete_EXP hA)

end CoreSizes

end Cslib.Complexity
