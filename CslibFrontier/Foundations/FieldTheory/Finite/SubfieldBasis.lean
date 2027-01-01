/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.Extension
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusFixedField
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Finite-field subfield towers, simultaneous bases, and Frobenius intertwining

This module develops the finite-field algebra underlying Umans's optimal-seed pseudorandom
generator [Umans2003, Sections 3-4, pp. 8-12].

1. **Finite-field Lagrange denominator identity**: for every finite field `F` and `a : F`,
   `∏ u ∈ univ.erase a, (a - u) = -1` (hence `1` in characteristic `2`), eliminating field
   inversions from Lagrange interpolation over finite subfields.
2. **Simultaneous subfield basis and `K_{h^d} = K_h^d` grid theorem**
   ([Umans2003, Section 3, Lemma 7, pp. 8-9]): inside a finite field `E` of order `(h ^ c) ^ d`
   with `Nat.Coprime c d`, packaged as `Cslib.FieldTheory.Finite.SubfieldTower E h c d`, the
   subfields `Kh` (order `h`), `Kq` (order `q = h ^ c`), and `Khd` (order `h ^ d`) share the power
   basis `{1, ω, ..., ω ^ (d - 1)}` for `ω = α ^ ((q ^ d - 1) / (h ^ d - 1))`, where `α` is a
   primitive element of `Eˣ` (reusing `Cslib.irreducible_map_of_coprime_finrank` from
   `FrobeniusRoots.lean` and `Cslib.natDegree_minpoly_dvd_iff_orderOf_dvd` from
   `RootOrderDegree.lean`). Consequently, coordinates `coord : E ≃ₗ[Kq] (Fin d → Kq)` identify
   `Khd` with the `d`-dimensional grid `Kh ^ d`, and `i ↦ α ^ (r * i)` embeds `Fin (h ^ d - 1)`
   injectively into `Khd`.
3. **Frobenius normal-basis intertwining**: reusing Hensel-Ore normal-basis existence from
   `CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis`, coordinates in a
   `Kq`-normal basis of `E` intertwine the `q`-Frobenius automorphism `σ(y) = y ^ q` with the
   cyclic coordinate shift `cyclicShift`.
4. **Existence and binary specialization**: `exists_subfieldTower` constructs a tower over any
   finite base field (reusing `Extension.lean`, `FrobeniusFixedField.lean`, and
   `ElementOrder.lean`), and `exists_binarySubfieldTower` instantiates the binary Umans
   parameters `h = 2 ^ b`, `c = 32`, and any odd `d` (in particular every odd prime `d ≥ 3`).

## Main definitions

* `Cslib.FieldTheory.Finite.cyclicShift`: cyclic right-shift linear equivalence on `Fin d → R`.
* `Cslib.FieldTheory.Finite.SubfieldTower`: named-field record packaging the subfield tower
  `Kh ≤ Kq ≤ E`, `Kh ≤ Khd ≤ E` and primitive generator `alpha` of `Eˣ`.
* `Cslib.FieldTheory.Finite.SubfieldTower.r`, `Cslib.FieldTheory.Finite.SubfieldTower.omega`,
  `Cslib.FieldTheory.Finite.SubfieldTower.embedNat`,
  `Cslib.FieldTheory.Finite.SubfieldTower.embedIndex`: exponent `r = (q ^ d - 1) / (h ^ d - 1)`,
  primitive element `ω = α ^ r` of `Khdˣ`, and index embedding `i ↦ α ^ (r * i)`.
* `Cslib.FieldTheory.Finite.SubfieldTower.basisKhd`,
  `Cslib.FieldTheory.Finite.SubfieldTower.basisE`,
  `Cslib.FieldTheory.Finite.SubfieldTower.coord`,
  `Cslib.FieldTheory.Finite.SubfieldTower.khdCoord`: simultaneous basis `{1, ω, ..., ω ^ (d - 1)}`
  and coordinate equivalences of `Khd / Kh` and `E / Kq`.
* `Cslib.FieldTheory.Finite.SubfieldTower.sigma`,
  `Cslib.FieldTheory.Finite.SubfieldTower.sigmaInvPow`,
  `Cslib.FieldTheory.Finite.SubfieldTower.normalBasis`,
  `Cslib.FieldTheory.Finite.SubfieldTower.normalCoord`: `q`-Frobenius automorphism, inverse
  Frobenius powers, and normal-basis coordinate equivalence.

## Main results

* `Cslib.FieldTheory.Finite.prod_sub_erase_eq_neg_one`: finite-field Lagrange denominator identity
  `∏ u ≠ a, (a - u) = -1`.
* `Cslib.FieldTheory.Finite.SubfieldTower.mem_Khd_iff_coord_mem_Kh`: `K_{h^d} = K_h^d` grid
  characterization under `coord`.
* `Cslib.FieldTheory.Finite.SubfieldTower.embedIndex_injective`: injectivity of
  `i ↦ α ^ (r * i)` on `Fin (h ^ d - 1)`.
* `Cslib.FieldTheory.Finite.SubfieldTower.normalCoord_sigma`: Frobenius normal-basis
  intertwining `normalCoord hη (σ y) = cyclicShift (normalCoord hη y)`.
* `Cslib.FieldTheory.Finite.exists_subfieldTower`,
  `Cslib.FieldTheory.Finite.exists_binarySubfieldTower`: existence for arbitrary finite fields and
  for the binary Umans parameters `h = 2 ^ b`, `c = 32`, and odd `d`.

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Section 3 Lemma 7 (p. 8)
  and Sections 3-4 (pp. 8-12) in author preprint `U02-final.ps`.
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], Chapter 2.
* Reuses in-repo finite-field foundations by The Tau Ceti contributors, Brandon Weeks, and Samuel
  Schlesinger (`FrobeniusRoots.lean`), The Tau Ceti contributors and Brandon Weeks
  (`RootOrderDegree.lean`), Brandon Weeks (`ElementOrder.lean`, `FrobeniusFixedField.lean`),
  Samuel Schlesinger and Nick L. Leppelmeier (`Extension.lean`), Karn Seth, Jiahao Zhang,
  Edward Lockhart, and Samuel Schlesinger (`FrobeniusPolynomial.lean`), and Samuel Schlesinger
  (`NormalBasis.lean`, `Subfield.lean`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.Finite

open Polynomial Module
open Cslib.FieldTheory.OreStickelberger
open scoped BigOperators

/-! ### 1. Finite-field Lagrange denominator identity -/

/-- Over any finite field `F`, the product of `(a - u)` over all `u ≠ a` equals `-1` (Wilson's
theorem shifted by `a`). -/
@[simp, scoped grind =]
theorem prod_sub_erase_eq_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (∏ u ∈ Finset.univ.erase a, (a - u)) = -1 := by
  have hbij : (∏ u ∈ Finset.univ.erase a, (a - u)) = ∏ v ∈ Finset.univ.erase (0 : F), v := by
    refine Finset.prod_bij (fun u _ => a - u) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      exact Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hu).1.symm, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact sub_right_injective h
    · intro v hv
      refine ⟨a - v, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (sub_eq_self.mp h),
        Finset.mem_univ _⟩, sub_sub_cancel a v⟩
  rw [hbij]
  have hunits : (∏ v ∈ Finset.univ.erase (0 : F), v) = ∏ x : Fˣ, (x : F) := by
    refine Finset.prod_bij (fun v hv => Units.mk0 v (Finset.mem_erase.mp hv).1)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Units.val h) ?_ (fun _ _ => rfl)
    intro x _
    refine ⟨(x : F), Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_univ _⟩, ?_⟩
    exact Units.ext rfl
  rw [hunits]
  change (∏ x : Fˣ, Units.coeHom F x) = -1
  rw [← map_prod (Units.coeHom F), FiniteField.prod_univ_units_id_eq_neg_one]
  simp

/-! ### 2. Cyclic coordinate shift linear equivalence -/

/-- Cyclic right-shift `R`-linear equivalence on `Fin d → R`, setting output coordinate `j` to
input coordinate `(j + d - 1) % d` (shifting entry `k` right to `(k + 1) % d`). -/
def cyclicShift (R : Type*) [Semiring R] (d : ℕ) : (Fin d → R) ≃ₗ[R] (Fin d → R) where
  toFun v j := v ⟨(j.val + d - 1) % d, Nat.mod_lt _ j.pos⟩
  invFun v j := v ⟨(j.val + 1) % d, Nat.mod_lt _ j.pos⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext j
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases h : j.val + 1 < d
    · rw [Nat.mod_eq_of_lt h, show j.val + 1 + d - 1 = j.val + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · have hj' : j.val + 1 = d := by omega
      rw [hj', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      omega
  right_inv v := by
    funext j
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases h : j.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show j.val + d - 1 = (j.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < d), show j.val - 1 + 1 = j.val by omega,
        Nat.mod_eq_of_lt hj]

/-- Defining coordinate equation of `cyclicShift`. -/
@[simp, scoped grind =]
theorem cyclicShift_apply {R : Type*} [Semiring R] {d : ℕ} (v : Fin d → R) (j : Fin d) :
    cyclicShift R d v j = v ⟨(j.val + d - 1) % d, Nat.mod_lt _ j.pos⟩ := by
  rfl

/-- Defining coordinate equation of `(cyclicShift R d).symm`. -/
@[simp, scoped grind =]
theorem cyclicShift_symm_apply {R : Type*} [Semiring R] {d : ℕ} (v : Fin d → R) (j : Fin d) :
    (cyclicShift R d).symm v j = v ⟨(j.val + 1) % d, Nat.mod_lt _ j.pos⟩ := by
  rfl

/-- Iterating `cyclicShift` `k` times shifts index `j` backward by `k` modulo `d`. -/
theorem cyclicShift_pow_apply {R : Type*} [Semiring R] {d : ℕ} (k : ℕ) (v : Fin d → R)
    (j : Fin d) :
    ((cyclicShift R d) ^ k) v j = v ⟨(j.val + d - k % d) % d, Nat.mod_lt _ j.pos⟩ := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, FunLike.coe_one_eq_id, id_eq, Nat.zero_mod, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShift_apply, ih]
    congr 1
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    have h1 : (j.val + d - 1) % d < d := Nat.mod_lt _ j.pos
    have h2 : k % d < d := Nat.mod_lt _ j.pos
    have hl : ((j.val + d - 1) % d + (d - k % d)) % d =
        (j.val + (d - 1) + (d - k % d)) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    rw [show (j.val + d - 1) % d + d - k % d = (j.val + d - 1) % d + (d - k % d) by omega, hl]
    by_cases hk : k % d + 1 < d
    · have hks : (k + 1) % d = k % d + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hk]
      rw [hks, show j.val + (d - 1) + (d - k % d) = (j.val + d - (k % d + 1)) + d by omega,
        Nat.add_mod_right]
    · have hk' : k % d + 1 = d := by omega
      have hks : (k + 1) % d = 0 := by
        rw [Nat.add_mod, show (k % d + 1 % d) % d = (k % d + 1) % d by
          by_cases hd1 : d = 1 <;> simp [hd1], hk', Nat.mod_self]
      rw [hks, Nat.sub_zero, show j.val + (d - 1) + (d - k % d) = j.val + d by omega]

/-! ### 3. Finite-field subfield tower and simultaneous basis -/

/-- Any subfield `K` of a finite field `E` consists of the fixed points of `x ↦ x ^ |K|`. -/
theorem mem_subfield_iff_pow_card_eq {E : Type*} [Field E] [Finite E] (K : Subfield E) (x : E) :
    x ∈ K ↔ x ^ Nat.card K = x := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let : Fintype K := Fintype.ofFinite K
  constructor
  · intro hx
    have hpow : (⟨x, hx⟩ : K) ^ Fintype.card K = (⟨x, hx⟩ : K) :=
      FiniteField.pow_card (⟨x, hx⟩ : K)
    simpa [Nat.card_eq_fintype_card] using congrArg Subtype.val hpow
  · intro hx
    set m := Nat.card K
    have hm : 1 < m := Finite.one_lt_card
    have hne : (X ^ m - X : E[X]) ≠ 0 := X_pow_sub_X_ne_zero hm
    have hsub : (Finset.univ.image (Subtype.val : K → E)) ⊆
        (X ^ m - X : E[X]).roots.toFinset := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      have hz : z ^ Fintype.card K = z := FiniteField.pow_card z
      simpa [m, Nat.card_eq_fintype_card] using congrArg Subtype.val hz
    have hcard_le : (X ^ m - X : E[X]).roots.toFinset.card ≤ m := by
      calc (X ^ m - X : E[X]).roots.toFinset.card
          ≤ (X ^ m - X : E[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ m - X : E[X]).natDegree := card_roots' _
        _ = m := natDegree_X_pow_sub_X hm
    have himg_card : (Finset.univ.image (Subtype.val : K → E)).card = m := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
    have heq := Finset.eq_of_subset_of_card_le hsub (hcard_le.trans himg_card.ge)
    have hxmem : x ∈ (X ^ m - X : E[X]).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact hx
    rw [← heq, Finset.mem_image] at hxmem
    obtain ⟨z, -, rfl⟩ := hxmem
    exact z.property

/-- Named-field subfield tower inside a finite field `E` of order `(h ^ c) ^ d` with
`Nat.Coprime c d`, packaging `Kh` (order `h`), intermediate fields `Kq` (order `h ^ c`) and `Khd`
(order `h ^ d`) over `Kh`, and a primitive generator `alpha` of `Eˣ`
[Umans2003, Section 3, pp. 8-9]. -/
structure SubfieldTower (E : Type*) [Field E] [Fintype E] (h c d : ℕ) where
  /-- Base subfield `K_h` of order `h`. -/
  Kh : Subfield E
  /-- Intermediate subfield `K_q` of order `q = h ^ c` over `K_h`. -/
  Kq : IntermediateField Kh E
  /-- Degree-`d` intermediate subfield `K_{h^d}` of order `h ^ d` over `K_h`. -/
  Khd : IntermediateField Kh E
  /-- Coprimality of extension degrees `c = [K_q : K_h]` and `d = [K_{h^d} : K_h]`. -/
  coprime_c_d : Nat.Coprime c d
  /-- Cardinality of the ambient field `E`. -/
  card_E : Fintype.card E = (h ^ c) ^ d
  /-- Cardinality of `K_h`. -/
  card_Kh : Nat.card Kh = h
  /-- Cardinality of `K_q`. -/
  card_Kq : Nat.card Kq = h ^ c
  /-- Cardinality of `K_{h^d}`. -/
  card_Khd : Nat.card Khd = h ^ d
  /-- Primitive generator of the cyclic multiplicative group `Eˣ`. -/
  alpha : E
  /-- Exact multiplicative order `(h ^ c) ^ d - 1` of `alpha`. -/
  orderOf_alpha : orderOf alpha = (h ^ c) ^ d - 1

namespace SubfieldTower

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-- The base subfield size satisfies `1 < h`. -/
theorem one_lt_h (T : SubfieldTower E h c d) : 1 < h := by
  rw [← T.card_Kh]
  exact Finite.one_lt_card

/-- The intermediate extension degree `c` is positive. -/
theorem c_pos (T : SubfieldTower E h c d) : 0 < c := by
  by_contra hc
  have hc0 : c = 0 := by omega
  have h1 : 1 < Nat.card T.Kq := Finite.one_lt_card
  rw [T.card_Kq, hc0, pow_zero] at h1
  omega

/-- The top extension degree `d` is positive. -/
theorem d_pos (T : SubfieldTower E h c d) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  have h1 : 1 < Nat.card T.Khd := Finite.one_lt_card
  rw [T.card_Khd, hd0, pow_zero] at h1
  omega

/-- `1 < h ^ c`. -/
theorem one_lt_q (T : SubfieldTower E h c d) : 1 < h ^ c :=
  Nat.one_lt_pow T.c_pos.ne' T.one_lt_h

/-- `1 < h ^ d`. -/
theorem one_lt_h_pow_d (T : SubfieldTower E h c d) : 1 < h ^ d :=
  Nat.one_lt_pow T.d_pos.ne' T.one_lt_h

/-- `1 < (h ^ c) ^ d`. -/
theorem one_lt_card_E (T : SubfieldTower E h c d) : 1 < (h ^ c) ^ d :=
  Nat.one_lt_pow T.d_pos.ne' T.one_lt_q

scoped grind_pattern one_lt_h => SubfieldTower.Kh T
scoped grind_pattern c_pos => SubfieldTower.Kq T
scoped grind_pattern d_pos => SubfieldTower.Khd T

/-- Frobenius fixed-field characterization of `T.Kh`. -/
@[scoped grind =]
theorem mem_Kh_iff (T : SubfieldTower E h c d) (x : E) : x ∈ T.Kh ↔ x ^ h = x := by
  rw [mem_subfield_iff_pow_card_eq, T.card_Kh]

/-- Frobenius fixed-field characterization of `T.Kq`. -/
@[scoped grind =]
theorem mem_Kq_iff (T : SubfieldTower E h c d) (x : E) : x ∈ T.Kq ↔ x ^ (h ^ c) = x := by
  change x ∈ T.Kq.toSubfield ↔ x ^ (h ^ c) = x
  rw [mem_subfield_iff_pow_card_eq]
  have hcard : Nat.card T.Kq.toSubfield = h ^ c := T.card_Kq
  rw [hcard]

/-- Frobenius fixed-field characterization of `T.Khd`. -/
@[scoped grind =]
theorem mem_Khd_iff (T : SubfieldTower E h c d) (x : E) : x ∈ T.Khd ↔ x ^ (h ^ d) = x := by
  change x ∈ T.Khd.toSubfield ↔ x ^ (h ^ d) = x
  rw [mem_subfield_iff_pow_card_eq]
  have hcard : Nat.card T.Khd.toSubfield = h ^ d := T.card_Khd
  rw [hcard]

/-- `[Kq : Kh] = c`. -/
@[simp]
theorem finrank_Kh_Kq (T : SubfieldTower E h c d) : finrank T.Kh T.Kq = c := by
  have hcard := Module.natCard_eq_pow_finrank (K := T.Kh) (V := T.Kq)
  rw [T.card_Kh, T.card_Kq] at hcard
  exact (Nat.pow_right_injective T.one_lt_h hcard).symm

/-- `[Khd : Kh] = d`. -/
@[simp]
theorem finrank_Kh_Khd (T : SubfieldTower E h c d) : finrank T.Kh T.Khd = d := by
  have hcard := Module.natCard_eq_pow_finrank (K := T.Kh) (V := T.Khd)
  rw [T.card_Kh, T.card_Khd] at hcard
  exact (Nat.pow_right_injective T.one_lt_h hcard).symm

/-- `[E : Kq] = d`. -/
@[simp]
theorem finrank_Kq_E (T : SubfieldTower E h c d) : finrank T.Kq E = d := by
  have hcard := Module.natCard_eq_pow_finrank (K := T.Kq) (V := E)
  rw [T.card_Kq, Nat.card_eq_fintype_card, T.card_E] at hcard
  exact (Nat.pow_right_injective T.one_lt_q hcard).symm

/-- Exponent `r = (q ^ d - 1) / (h ^ d - 1)` mapping `α` to a primitive element of `Khdˣ`. -/
def r (_ : SubfieldTower E h c d) : ℕ := ((h ^ c) ^ d - 1) / (h ^ d - 1)

/-- Defining equation of `SubfieldTower.r`. -/
theorem r_eq (T : SubfieldTower E h c d) : T.r = ((h ^ c) ^ d - 1) / (h ^ d - 1) := by
  rfl

/-- Product identity `r * (h ^ d - 1) = (h ^ c) ^ d - 1`. -/
@[simp, scoped grind =]
theorem r_mul_card_Khd_sub_one (T : SubfieldTower E h c d) :
    T.r * (h ^ d - 1) = (h ^ c) ^ d - 1 := by
  refine Nat.div_mul_cancel ?_
  have heq : (h ^ c) ^ d = (h ^ d) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [heq]
  exact Nat.sub_one_dvd_pow_sub_one (h ^ d) c

/-- `T.r` is strictly positive. -/
theorem r_pos (T : SubfieldTower E h c d) : 0 < T.r := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hm := T.r_mul_card_Khd_sub_one
  rw [h0, zero_mul] at hm
  have := T.one_lt_card_E
  omega

/-- Primitive generator `ω = α ^ r` of `Khdˣ`, simultaneously generating the basis
`{1, ω, ..., ω ^ (d - 1)}` of `Khd / Kh` and `E / Kq`. -/
def omega (T : SubfieldTower E h c d) : E := T.alpha ^ T.r

/-- Defining equation of `SubfieldTower.omega`. -/
theorem omega_eq (T : SubfieldTower E h c d) : T.omega = T.alpha ^ T.r := by
  rfl

/-- `T.alpha ≠ 0`. -/
theorem alpha_ne_zero (T : SubfieldTower E h c d) : T.alpha ≠ 0 := by
  intro h0
  have := T.orderOf_alpha
  rw [h0, orderOf_zero] at this
  have := T.one_lt_card_E
  omega

/-- Exact multiplicative order `h ^ d - 1` of `T.omega`. -/
@[simp, scoped grind =]
theorem orderOf_omega (T : SubfieldTower E h c d) : orderOf T.omega = h ^ d - 1 := by
  rw [omega, orderOf_pow_of_dvd T.r_pos.ne'
      ⟨h ^ d - 1, T.orderOf_alpha.trans T.r_mul_card_Khd_sub_one.symm⟩,
    T.orderOf_alpha, ← T.r_mul_card_Khd_sub_one, Nat.mul_div_cancel_left _ T.r_pos]

/-- `T.omega ≠ 0`. -/
theorem omega_ne_zero (T : SubfieldTower E h c d) : T.omega ≠ 0 :=
  pow_ne_zero T.r T.alpha_ne_zero

/-- `T.omega` belongs to `T.Khd`. -/
@[simp]
theorem omega_mem_Khd (T : SubfieldTower E h c d) : T.omega ∈ T.Khd := by
  rw [T.mem_Khd_iff]
  have h1 : T.omega ^ (h ^ d - 1) = 1 := by
    rw [← T.orderOf_omega]
    exact pow_orderOf_eq_one T.omega
  have hd1 : 1 ≤ h ^ d := T.one_lt_h_pow_d.le
  calc T.omega ^ (h ^ d) = T.omega ^ (h ^ d - 1 + 1) := by rw [Nat.sub_add_cancel hd1]
    _ = T.omega ^ (h ^ d - 1) * T.omega := pow_succ _ _
    _ = T.omega := by rw [h1, one_mul]

/-- `T.omega` viewed as an element of `T.Khd`. -/
def omegaKhd (T : SubfieldTower E h c d) : T.Khd := ⟨T.omega, T.omega_mem_Khd⟩

/-- Coercion of `T.omegaKhd` to `E` is `T.omega`. -/
@[simp, scoped grind =]
theorem coe_omegaKhd (T : SubfieldTower E h c d) : (T.omegaKhd : E) = T.omega := by
  rfl

/-- Natural-number index embedding `i ↦ α ^ (r * i) = ω ^ i` into `E`. -/
def embedNat (T : SubfieldTower E h c d) (i : ℕ) : E := T.alpha ^ (T.r * i)

/-- Defining equation of `SubfieldTower.embedNat`. -/
theorem embedNat_eq (T : SubfieldTower E h c d) (i : ℕ) :
    T.embedNat i = T.alpha ^ (T.r * i) := by
  rfl

/-- `embedNat i = ω ^ i`. -/
@[scoped grind =]
theorem embedNat_eq_omega_pow (T : SubfieldTower E h c d) (i : ℕ) :
    T.embedNat i = T.omega ^ i := by
  rw [embedNat, omega, pow_mul]

/-- Every `embedNat i` lies in `T.Khd`. -/
@[simp]
theorem embedNat_mem_Khd (T : SubfieldTower E h c d) (i : ℕ) : T.embedNat i ∈ T.Khd := by
  rw [T.embedNat_eq_omega_pow]
  exact pow_mem T.omega_mem_Khd i

/-- Injective embedding of indices `Fin (h ^ d - 1)` into `T.Khd` via `i ↦ α ^ (r * i)`. -/
def embedIndex (T : SubfieldTower E h c d) (i : Fin (h ^ d - 1)) : T.Khd :=
  ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩

/-- Coercion of `T.embedIndex i` to `E`. -/
@[simp, scoped grind =]
theorem coe_embedIndex (T : SubfieldTower E h c d) (i : Fin (h ^ d - 1)) :
    (T.embedIndex i : E) = T.alpha ^ (T.r * i.val) := by
  rfl

/-- `i ↦ α ^ (r * i)` is injective on `{0, ..., h ^ d - 2}`. -/
theorem embedNat_injOn (T : SubfieldTower E h c d) :
    Set.InjOn T.embedNat (Set.Iio (h ^ d - 1)) := by
  intro i hi j hj hij
  rw [T.embedNat_eq_omega_pow, T.embedNat_eq_omega_pow] at hij
  have hfin : IsOfFinOrder T.omega := by
    rw [← orderOf_pos_iff, T.orderOf_omega]
    have := T.one_lt_h_pow_d
    omega
  have hmod := hfin.pow_inj_mod.mp hij
  rwa [T.orderOf_omega, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

/-- `T.embedIndex : Fin (h ^ d - 1) → T.Khd` is injective. -/
theorem embedIndex_injective (T : SubfieldTower E h c d) : Function.Injective T.embedIndex := by
  intro i j hij
  exact Fin.ext (T.embedNat_injOn i.isLt j.isLt (congrArg Subtype.val hij))

private theorem natDegree_minpoly_omegaKhd (T : SubfieldTower E h c d) :
    (minpoly T.Kh T.omegaKhd).natDegree = d := by
  let : Fintype T.Kh := Fintype.ofFinite T.Kh
  have hord : orderOf T.omegaKhd = h ^ d - 1 := by
    rw [← T.orderOf_omega]
    exact (orderOf_injective T.Khd.toSubfield.subtype.toMonoidHom
      Subtype.val_injective T.omegaKhd).symm
  have hfin : IsOfFinOrder T.omegaKhd := by
    rw [← orderOf_pos_iff, hord]
    have := T.one_lt_h_pow_d
    omega
  have hcard : Fintype.card T.Kh = h := by
    rw [← Nat.card_eq_fintype_card, T.card_Kh]
  set m := (minpoly T.Kh T.omegaKhd).natDegree
  have hm_pos : 0 < m := minpoly.natDegree_pos (.of_finite T.Kh T.omegaKhd)
  have hdvd_d : m ∣ d :=
    (Cslib.natDegree_minpoly_dvd_iff_orderOf_dvd hfin).mpr (by rw [hord, hcard])
  have hdvd_m : h ^ d - 1 ∣ h ^ m - 1 := by
    simpa only [hord, hcard] using
      (Cslib.natDegree_minpoly_dvd_iff_orderOf_dvd (m := m) hfin).mp dvd_rfl
  have hpos : 0 < h ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm_pos.ne' T.one_lt_h)
  have hpow_le : h ^ d ≤ h ^ m := by
    have := Nat.le_of_dvd hpos hdvd_m
    have := T.one_lt_h_pow_d
    omega
  exact le_antisymm (Nat.le_of_dvd T.d_pos hdvd_d)
    ((Nat.pow_le_pow_iff_right T.one_lt_h).mp hpow_le)

private theorem natDegree_minpoly_omega_Kq (T : SubfieldTower E h c d) :
    (minpoly T.Kq T.omega).natDegree = d := by
  set p : T.Kh[X] := minpoly T.Kh T.omegaKhd
  have hp_irred : Irreducible p := minpoly.irreducible (.of_finite T.Kh T.omegaKhd)
  have hp_monic : p.Monic := minpoly.monic (.of_finite T.Kh T.omegaKhd)
  have hp_deg : p.natDegree = d := T.natDegree_minpoly_omegaKhd
  have hcop : Nat.Coprime p.natDegree (finrank T.Kh T.Kq) := by
    rw [hp_deg, T.finrank_Kh_Kq]
    exact T.coprime_c_d.symm
  have hq_irred : Irreducible (p.map (algebraMap T.Kh T.Kq)) :=
    Cslib.irreducible_map_of_coprime_finrank hp_irred hcop
  have hq_monic : (p.map (algebraMap T.Kh T.Kq)).Monic := hp_monic.map _
  have hq_root : aeval T.omega (p.map (algebraMap T.Kh T.Kq)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (IsScalarTower.toAlgHom T.Kh T.Khd E T.omegaKhd) p = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hmin : minpoly T.Kq T.omega = p.map (algebraMap T.Kh T.Kq) :=
    (minpoly.eq_of_irreducible_of_monic hq_irred hq_root hq_monic).symm
  rw [hmin, natDegree_map_eq_of_injective (algebraMap T.Kh T.Kq).injective, hp_deg]

private theorem linearIndependent_pow_of_natDegree_minpoly {F L : Type*} [Field F] [Field L]
    [Algebra F L] {x : L} {n : ℕ} (hdeg : (minpoly F x).natDegree = n) :
    LinearIndependent F (fun j : Fin n => x ^ j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let g : F[X] := coeffVecToPoly c
  have hg_eval : aeval x g = 0 := by
    simp only [g, coeffVecToPoly, map_sum, aeval_monomial, ← Algebra.smul_def]
    exact hc
  have hdvd : minpoly F x ∣ g := minpoly.dvd F x hg_eval
  have hg0 : g = 0 := by
    by_contra hne
    have hle : (minpoly F x).natDegree ≤ (coeffVecToPoly c).natDegree :=
      natDegree_le_of_dvd hdvd hne
    have hlt := coeffVecToPoly_natDegree_lt c hne
    omega
  have hj := congrArg (fun q : F[X] => q.coeff j.val) hg0
  simpa [g, coeff_coeffVecToPoly, j.isLt] using hj

/-- The power basis `{1, ω, ..., ω ^ (d - 1)}` of `T.Khd` over `T.Kh`. -/
noncomputable def basisKhd (T : SubfieldTower E h c d) : Basis (Fin d) T.Kh T.Khd :=
  haveI : Nonempty (Fin d) := ⟨⟨0, T.d_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_pow_of_natDegree_minpoly T.natDegree_minpoly_omegaKhd)
    (by rw [Fintype.card_fin, T.finrank_Kh_Khd])

/-- Basis vector `j` of `T.basisKhd` is `ω ^ j`. -/
@[simp, scoped grind =]
theorem basisKhd_apply (T : SubfieldTower E h c d) (j : Fin d) :
    T.basisKhd j = T.omegaKhd ^ j.val := by
  simp [basisKhd]

/-- The simultaneous power basis `{1, ω, ..., ω ^ (d - 1)}` of `E` over `T.Kq`. -/
noncomputable def basisE (T : SubfieldTower E h c d) : Basis (Fin d) T.Kq E :=
  haveI : Nonempty (Fin d) := ⟨⟨0, T.d_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_pow_of_natDegree_minpoly T.natDegree_minpoly_omega_Kq)
    (by rw [Fintype.card_fin, T.finrank_Kq_E])

/-- Basis vector `j` of `T.basisE` is `ω ^ j`. -/
@[simp, scoped grind =]
theorem basisE_apply (T : SubfieldTower E h c d) (j : Fin d) :
    T.basisE j = T.omega ^ j.val := by
  simp [basisE]

/-- Coordinate `Kq`-linear equivalence `E ≃ₗ[Kq] (Fin d → Kq)` in `{1, ω, ..., ω ^ (d - 1)}`. -/
noncomputable def coord (T : SubfieldTower E h c d) : E ≃ₗ[T.Kq] (Fin d → T.Kq) :=
  T.basisE.equivFun

/-- Defining equation of `SubfieldTower.coord`. -/
theorem coord_eq (T : SubfieldTower E h c d) : T.coord = T.basisE.equivFun := by
  rfl

/-- Coordinate `Kh`-linear equivalence `Khd ≃ₗ[Kh] (Fin d → Kh)` in `{1, ω, ..., ω ^ (d - 1)}`. -/
noncomputable def khdCoord (T : SubfieldTower E h c d) : T.Khd ≃ₗ[T.Kh] (Fin d → T.Kh) :=
  T.basisKhd.equivFun

/-- Defining equation of `SubfieldTower.khdCoord`. -/
theorem khdCoord_eq (T : SubfieldTower E h c d) : T.khdCoord = T.basisKhd.equivFun := by
  rfl

/-- Reconstructing an element of `E` from its `T.coord` tuple. -/
@[simp, scoped grind =]
theorem coord_symm_apply (T : SubfieldTower E h c d) (v : Fin d → T.Kq) :
    T.coord.symm v = ∑ j : Fin d, (v j : E) * T.omega ^ j.val := by
  simp [coord, Basis.equivFun_symm_apply, Algebra.smul_def]

/-- Reconstructing an element of `T.Khd` from its `T.khdCoord` tuple. -/
@[simp, scoped grind =]
theorem coe_khdCoord_symm_apply (T : SubfieldTower E h c d) (v : Fin d → T.Kh) :
    (T.khdCoord.symm v : E) = ∑ j : Fin d, (v j : E) * T.omega ^ j.val := by
  change T.Khd.val (T.khdCoord.symm v) = _
  rw [khdCoord, Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.basisKhd_apply, Algebra.smul_def, map_mul, map_pow]
  rfl

/-- For every `x ∈ T.Khd`, the `E / Kq` coordinates of `x` are the `Khd / Kh` coordinates embedded
via `algebraMap T.Kh T.Kq`. -/
@[simp, scoped grind =]
theorem coord_coe_Khd (T : SubfieldTower E h c d) (x : T.Khd) (j : Fin d) :
    T.coord (x : E) j = algebraMap T.Kh T.Kq (T.khdCoord x j) := by
  have hx : (x : E) = T.coord.symm (fun k => algebraMap T.Kh T.Kq (T.khdCoord x k)) := by
    rw [T.coord_symm_apply]
    have h1 := congrArg Subtype.val (T.khdCoord.symm_apply_apply x)
    rw [T.coe_khdCoord_symm_apply] at h1
    exact h1.symm
  exact congrFun ((LinearEquiv.eq_symm_apply T.coord).mp hx) j

/-- **Grid theorem `K_{h^d} = K_h^d`** [Umans2003, Section 3, p. 9]: an element `x : E` lies in
`T.Khd` if and only if all `d` of its `Kq`-coordinates in `{1, ω, ..., ω ^ (d - 1)}` lie in
`T.Kh`. -/
theorem mem_Khd_iff_coord_mem_Kh (T : SubfieldTower E h c d) (x : E) :
    x ∈ T.Khd ↔ ∀ j : Fin d, (T.coord x j : E) ∈ T.Kh := by
  constructor
  · intro hx j
    rw [show x = (⟨x, hx⟩ : T.Khd) from rfl, T.coord_coe_Khd]
    exact (T.khdCoord ⟨x, hx⟩ j).property
  · intro hmem
    have hx : x = ∑ j : Fin d, (T.coord x j : E) * T.omega ^ j.val := by
      simpa [T.coord_symm_apply] using (T.coord.symm_apply_apply x).symm
    rw [hx]
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem T.omega_mem_Khd j.val)
    exact T.Khd.algebraMap_mem ⟨(T.coord x j : E), hmem j⟩

/-! ### 4. `q`-Frobenius automorphism and normal-basis intertwining -/

/-- The `q`-Frobenius `Kq`-algebra automorphism `σ(y) = y ^ (h ^ c)` of `E / Kq`. -/
noncomputable def sigma (T : SubfieldTower E h c d) : E ≃ₐ[T.Kq] E :=
  letI : Fintype T.Kq := Fintype.ofFinite T.Kq
  FiniteField.frobeniusAlgEquivOfAlgebraic T.Kq E

/-- Defining equation `T.sigma y = y ^ (h ^ c)`. -/
@[scoped grind =]
theorem sigma_apply (T : SubfieldTower E h c d) (y : E) : T.sigma y = y ^ (h ^ c) := by
  let : Fintype T.Kq := Fintype.ofFinite T.Kq
  change y ^ Fintype.card T.Kq = y ^ (h ^ c)
  rw [← Nat.card_eq_fintype_card, T.card_Kq]

/-- Iterating `T.sigma` raises `y` to the `(h ^ c) ^ k`-th power. -/
@[scoped grind =]
theorem sigma_pow_apply (T : SubfieldTower E h c d) (k : ℕ) (y : E) :
    (T.sigma ^ k) y = y ^ ((h ^ c) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, T.sigma_apply, ih, ← pow_mul, ← pow_succ]

/-- `T.sigma ^ d = 1` on `E`. -/
@[simp, scoped grind =]
theorem sigma_pow_d (T : SubfieldTower E h c d) (y : E) : (T.sigma ^ d) y = y := by
  rw [T.sigma_pow_apply, ← T.card_E, FiniteField.pow_card]

/-- `T.sigma ^ k` depends only on `k % d`. -/
theorem sigma_pow_mod_d (T : SubfieldTower E h c d) (k : ℕ) (y : E) :
    (T.sigma ^ k) y = (T.sigma ^ (k % d)) y := by
  have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
  conv_lhs => rw [hdiv, pow_add, AlgEquiv.mul_apply]
  have hmul : ∀ m : ℕ, (T.sigma ^ (d * m)) ((T.sigma ^ (k % d)) y) = (T.sigma ^ (k % d)) y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, T.sigma_pow_d, ih]
  exact hmul (k / d)

/-- The inverse Frobenius power `σ ^ (-j) = σ ^ ((d - j) % d)` for `j : Fin d`. -/
noncomputable def sigmaInvPow (T : SubfieldTower E h c d) (j : Fin d) : E ≃ₐ[T.Kq] E :=
  T.sigma ^ ((d - j.val) % d)

/-- Defining equation of `SubfieldTower.sigmaInvPow`. -/
@[scoped grind =]
theorem sigmaInvPow_apply (T : SubfieldTower E h c d) (j : Fin d) (y : E) :
    T.sigmaInvPow j y = y ^ ((h ^ c) ^ ((d - j.val) % d)) := by
  rw [sigmaInvPow, T.sigma_pow_apply]

/-- At index `0`, `T.sigmaInvPow` is the identity. -/
@[simp, scoped grind =]
theorem sigmaInvPow_zero (T : SubfieldTower E h c d) (y : E) :
    T.sigmaInvPow ⟨0, T.d_pos⟩ y = y := by
  simp [sigmaInvPow]

/-- Shifting the input of `T.sigmaInvPow` by `T.sigma` shifts the index backward cyclically. -/
theorem sigmaInvPow_sigma (T : SubfieldTower E h c d) (j : Fin d) (y : E) :
    T.sigmaInvPow j (T.sigma y) =
      T.sigmaInvPow ⟨(j.val + d - 1) % d, Nat.mod_lt _ j.pos⟩ y := by
  change (T.sigma ^ ((d - j.val) % d)) (T.sigma y) =
    (T.sigma ^ ((d - (j.val + d - 1) % d) % d)) y
  rw [← AlgEquiv.mul_apply, ← pow_succ, T.sigma_pow_mod_d]
  congr 2
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · rw [hj0]
    simp only [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
      show d - (d - 1) = 1 by omega]
  · have hlt : d - j.val < d := by omega
    rw [Nat.mod_eq_of_lt hlt, show j.val + d - 1 = (j.val - 1) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val - 1 < d), show d - (j.val - 1) = d - j.val + 1 by omega]

/-- Existence of a `Kq`-normal basis element `η : E` via Hensel-Ore enumeration
(`card_normalBasisElems_eq_polyEulerTotient`). -/
theorem exists_normalBasisElem (T : SubfieldTower E h c d) [Fintype T.Kq] :
    ∃ η : E, IsNormalBasisElem T.Kq η := by
  classical
  have hpos := (card_normalBasisElems_eq_polyEulerTotient T.Kq E).2
  rw [← (card_normalBasisElems_eq_polyEulerTotient T.Kq E).1] at hpos
  obtain ⟨η, hη⟩ := Finset.card_pos.mp hpos
  exact ⟨η, (Finset.mem_filter.mp hη).2⟩

/-- The `Kq`-normal basis `{η, σ(η), ..., σ ^ (d - 1)(η)}` of `E / Kq` associated to
`hη : IsNormalBasisElem T.Kq η`. -/
noncomputable def normalBasis (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) : Basis (Fin d) T.Kq E :=
  haveI : Nonempty (Fin d) := ⟨⟨0, T.d_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun j : Fin d => η ^ (Fintype.card T.Kq ^ j.val))
    (hη.1.comp (Fin.cast T.finrank_Kq_E.symm) (Fin.cast_injective _))
    (by rw [Fintype.card_fin, T.finrank_Kq_E])

/-- Basis vector `j` of `T.normalBasis hη` is `(T.sigma ^ j.val) η`. -/
@[simp, scoped grind =]
theorem normalBasis_apply (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) (j : Fin d) :
    T.normalBasis hη j = (T.sigma ^ j.val) η := by
  simp only [normalBasis, coe_basisOfLinearIndependentOfCardEqFinrank, T.sigma_pow_apply]
  rw [← Nat.card_eq_fintype_card, T.card_Kq]

/-- Normal-basis coordinate equivalence `E ≃ₗ[Kq] (Fin d → Kq)`. -/
noncomputable def normalCoord (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) : E ≃ₗ[T.Kq] (Fin d → T.Kq) :=
  (T.normalBasis hη).equivFun

/-- Defining equation of `SubfieldTower.normalCoord`. -/
theorem normalCoord_eq (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) : T.normalCoord hη = (T.normalBasis hη).equivFun := by
  rfl

/-- Reconstructing an element of `E` from its `T.normalCoord hη` coordinates. -/
@[simp, scoped grind =]
theorem normalCoord_symm_apply (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) (v : Fin d → T.Kq) :
    (T.normalCoord hη).symm v = ∑ j : Fin d, v j • (T.sigma ^ j.val) η := by
  simp [normalCoord, Basis.equivFun_symm_apply]

/-- **Frobenius normal-basis intertwining**: applying `T.sigma` to `y : E` cyclically shifts its
normal-basis coordinates. -/
@[simp, scoped grind =]
theorem normalCoord_sigma (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) (y : E) :
    T.normalCoord hη (T.sigma y) = cyclicShift T.Kq d (T.normalCoord hη y) := by
  apply (T.normalCoord hη).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  conv_lhs => rw [← (T.normalCoord hη).symm_apply_apply y]
  rw [T.normalCoord_symm_apply, T.normalCoord_symm_apply, map_sum]
  have hterm : ∀ j : Fin d,
      T.sigma (T.normalCoord hη y j • (T.sigma ^ j.val) η) =
        T.normalCoord hη y j • (T.sigma ^ ((j.val + 1) % d)) η := by
    intro j
    rw [map_smul, ← AlgEquiv.mul_apply, ← pow_succ', T.sigma_pow_mod_d]
  simp_rw [hterm]
  refine Finset.sum_bij (fun j _ => ⟨(j.val + 1) % d, Nat.mod_lt _ j.pos⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ _ j₂ _ h
    have hval : (j₁.val + 1) % d = (j₂.val + 1) % d := congrArg Fin.val h
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    apply Fin.ext
    by_cases ha : j₁.val + 1 < d <;> by_cases hb : j₂.val + 1 < d
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      omega
    · have hb' : j₂.val + 1 = d := by omega
      rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval
      omega
    · have ha' : j₁.val + 1 = d := by omega
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
      omega
    · omega
  · intro k _
    refine ⟨⟨(k.val + d - 1) % d, Nat.mod_lt _ k.pos⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · simp [hk0, Nat.mod_eq_of_lt (by omega : d - 1 < d), show d - 1 + 1 = d by omega]
    · rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < d), show k.val - 1 + 1 = k.val by omega,
        Nat.mod_eq_of_lt hk]
  · intro j _
    congr 2
    symm
    exact congrFun ((cyclicShift T.Kq d).left_inv (T.normalCoord hη y)) j

/-- Inverse-direction intertwining: `σ` on a normal-basis reconstruction equals reconstruction of
`cyclicShift`. -/
theorem sigma_normalCoord_symm (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) (v : Fin d → T.Kq) :
    T.sigma ((T.normalCoord hη).symm v) = (T.normalCoord hη).symm (cyclicShift T.Kq d v) := by
  have h := T.normalCoord_sigma hη ((T.normalCoord hη).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (LinearEquiv.eq_symm_apply (T.normalCoord hη)).mpr h

end SubfieldTower

/-! ### 5. Existence of subfield towers and binary Umans specialization -/

private theorem splits_X_pow_card_pow_sub_X {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {n m : ℕ} (hE : Fintype.card E = Fintype.card F ^ m)
    (hdvd : n ∣ m) :
    ((X ^ Nat.card F ^ n - X : F[X]).map (algebraMap F E)).Splits := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hE_split : (X ^ Fintype.card E - X : E[X]).Splits := by
    rw [Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod]
    exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Polynomial.Splits.zero]
  obtain ⟨k, rfl⟩ := hdvd
  have hdiv : Fintype.card F ^ n - 1 ∣ Fintype.card E - 1 := by
    rw [hE, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (Fintype.card F ^ n) k
  have hpoly_dvd : (X ^ Fintype.card F ^ n - X : E[X]) ∣ (X ^ Fintype.card E - X : E[X]) := by
    have h1 : 1 ≤ Fintype.card F ^ n := (Nat.one_lt_pow hn.ne' hq).le
    have h2 : 1 ≤ Fintype.card E := Fintype.one_lt_card.le
    have hfac : ∀ r : ℕ, 1 ≤ r → (X ^ r - X : E[X]) = X * (X ^ (r - 1) - 1) := fun r hr => by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hr]
    rw [hfac _ h1, hfac _ h2]
    obtain ⟨t, ht⟩ := hdiv
    refine mul_dvd_mul_left X ?_
    rw [ht, pow_mul]
    simpa using sub_dvd_pow_sub_pow (X ^ (Fintype.card F ^ n - 1) : E[X]) 1 t
  have hmap : ((X ^ Nat.card F ^ n - X : F[X]).map (algebraMap F E)) =
      (X ^ Fintype.card F ^ n - X : E[X]) := by
    simp [Nat.card_eq_fintype_card]
  rw [hmap]
  exact hE_split.of_dvd (X_pow_sub_X_ne_zero Fintype.one_lt_card) hpoly_dvd

/-- For any finite field `F` of size `h` and positive coprime degrees `c, d`, there exists a
finite field extension `E / F` admitting a `SubfieldTower E (Fintype.card F) c d`. -/
theorem exists_subfieldTower (F : Type*) [Field F] [Fintype F] {c d : ℕ} (hc : 0 < c)
    (hd : 0 < d) (hcop : Nat.Coprime c d) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Nonempty (SubfieldTower E (Fintype.card F) c d) := by
  obtain ⟨E, hFieldE, hFinE, hAlgFE, hcardE⟩ :=
    Cslib.exists_finField_extension F (Nat.mul_pos hc hd)
  let : Field E := hFieldE
  let : Fintype E := hFinE
  let : Algebra F E := hAlgFE
  have hsplit_c := splits_X_pow_card_pow_sub_X hcardE (dvd_mul_right c d)
  have hsplit_d := splits_X_pow_card_pow_sub_X hcardE (dvd_mul_left d c)
  obtain ⟨KqF, -, hKqF_rank⟩ :=
    Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq (F := F) (L := E) hc.ne' hsplit_c
  obtain ⟨KhdF, -, hKhdF_rank⟩ :=
    Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq (F := F) (L := E) hd.ne' hsplit_d
  let Kh : Subfield E := (algebraMap F E).fieldRange
  have hcard_Kh : Nat.card Kh = Fintype.card F := by
    let e : F ≃ Kh := Equiv.ofBijective (fun a => ⟨algebraMap F E a, ⟨a, rfl⟩⟩)
      ⟨fun a b h => (algebraMap F E).injective (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hle_Kq : Kh ≤ KqF.toSubfield := fun x hx => by
    obtain ⟨a, rfl⟩ := hx
    exact KqF.algebraMap_mem a
  have hle_Khd : Kh ≤ KhdF.toSubfield := fun x hx => by
    obtain ⟨a, rfl⟩ := hx
    exact KhdF.algebraMap_mem a
  let Kq : IntermediateField Kh E :=
    { KqF.toSubfield with algebraMap_mem' := fun a => hle_Kq a.property }
  let Khd : IntermediateField Kh E :=
    { KhdF.toSubfield with algebraMap_mem' := fun a => hle_Khd a.property }
  have hcard_Kq : Nat.card Kq = Fintype.card F ^ c := by
    change Nat.card KqF = _
    rw [Module.natCard_eq_pow_finrank (K := F) (V := KqF), hKqF_rank, Nat.card_eq_fintype_card]
  have hcard_Khd : Nat.card Khd = Fintype.card F ^ d := by
    change Nat.card KhdF = _
    rw [Module.natCard_eq_pow_finrank (K := F) (V := KhdF), hKhdF_rank, Nat.card_eq_fintype_card]
  obtain ⟨α, hα⟩ := Cslib.exists_orderOf_eq_of_dvd_natCard_sub_one (E := E) dvd_rfl
  rw [Nat.card_eq_fintype_card, hcardE, pow_mul] at hα
  exact ⟨E, hFieldE, hFinE, hAlgFE, ⟨{
    Kh := Kh
    Kq := Kq
    Khd := Khd
    coprime_c_d := hcop
    card_E := by rw [hcardE, pow_mul]
    card_Kh := hcard_Kh
    card_Kq := hcard_Kq
    card_Khd := hcard_Khd
    alpha := α
    orderOf_alpha := hα
  }⟩⟩

/-- **Binary Umans specialization**: for every `b > 0` and odd `d` (in particular every odd prime
`d ≥ 3`), there exists a finite field `E` of characteristic `2` admitting a
`SubfieldTower E (2 ^ b) 32 d` (so `h = 2 ^ b`, `q = 2 ^ (32 * b)`, `|E| = 2 ^ (32 * b * d)`). -/
theorem exists_binarySubfieldTower {b d : ℕ} (hb : 0 < b) (hd : Odd d) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E),
      CharP E 2 ∧ Nonempty (SubfieldTower E (2 ^ b) 32 d) := by
  obtain ⟨F, hFieldF, hFinF, hCharF, hcardF⟩ := Cslib.exists_field_card_eq_two_pow hb.ne'
  let : Field F := hFieldF
  let : Fintype F := hFinF
  have : CharP F 2 := hCharF
  have hd_pos : 0 < d := by
    obtain ⟨k, rfl⟩ := hd
    omega
  have hcop : Nat.Coprime 32 d := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact (Nat.coprime_two_left.mpr hd).pow_left 5
  obtain ⟨E, hFieldE, hFinE, hAlgFE, ⟨T⟩⟩ :=
    exists_subfieldTower F (by norm_num : 0 < 32) hd_pos hcop
  let : Field E := hFieldE
  let : Fintype E := hFinE
  let : Algebra F E := hAlgFE
  have hCharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  exact ⟨E, hFieldE, hFinE, hCharE, ⟨hcardF ▸ T⟩⟩

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witnesses

-- Non-vacuity witness for the finite-field Lagrange denominator identity in odd and even char.
private example :
    (∏ u ∈ (Finset.univ : Finset (ZMod 3)).erase 1, ((1 : ZMod 3) - u)) = -1 ∧
    (∏ u ∈ (Finset.univ : Finset (ZMod 2)).erase 0, ((0 : ZMod 2) - u)) = 1 :=
  ⟨prod_sub_erase_eq_neg_one (1 : ZMod 3), by
    rw [prod_sub_erase_eq_neg_one]
    decide⟩

-- Non-vacuity witness for the small binary tower `(h = 2, c = 2, d = 3)` and Umans binary tower
-- `(b = 1, c = 32, d = 3)`.
private example :
    (∃ (E : Type) (_ : Field E) (_ : Fintype E), Nonempty (SubfieldTower E 2 2 3)) ∧
    (∃ (E : Type) (_ : Field E) (_ : Fintype E),
      CharP E 2 ∧ Nonempty (SubfieldTower E 2 32 3)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E, hF, hFin, _, hT⟩ :=
      exists_subfieldTower (ZMod 2) (by norm_num : 0 < 2) (by norm_num : 0 < 3) (by decide)
    exact ⟨E, hF, hFin, by simpa [ZMod.card] using hT⟩
  · simpa using exists_binarySubfieldTower (b := 1) (d := 3) (by norm_num) ⟨1, rfl⟩

end Witnesses

end Cslib.FieldTheory.Finite
