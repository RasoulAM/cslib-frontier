/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/RingTheory/AdjoinRoot.lean`)

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Cardinality and coefficient reduction of `R[X] / (g)`

For a monic modulus, the quotient has one power-basis coordinate per degree.

For a ring homomorphism `φ : R →+* S` and `q ∣ g.map φ`, Mathlib's `AdjoinRoot.map φ g q` sends
`R[X] / (g)` to `S[X] / (q)`. This file computes it on classes of polynomials, shows that it is
surjective when `φ` is, and characterizes its kernel when `g` is monic and `q = g.map φ`: an element
vanishes exactly when the coefficients of its reduced representative do.

These facts are used both for Galois rings (`GaloisRing.residue`, reduction modulo `p`) and for the
`p`-adic valuation of `ℚ[X] / (f)` (`AdjoinRoot.padicValuation`).

## Main results

* `AdjoinRoot.natCard_of_monic`: the cardinality of a monic quotient is a power of the base count.
* `Cslib.ForMathlib.AdjoinRoot.map_mk`: the class of `P` maps to the class of `P.map φ`.
* `AdjoinRoot.map_surjective_of_surjective`: reducing the coefficients is surjective when `φ` is.
* `AdjoinRoot.map_eq_zero_iff`: an element of `R[X] / (g)` vanishes in `S[X] / (g.map φ)` exactly
  when the coefficients of its reduced representative do.
* `Cslib.ForMathlib.AdjoinRoot.adjoin_root_tower_eq_top_of_mem`: the second root generates
  the tower if it already generates the first root.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {g : R[X]}

/-- The quotient by a monic polynomial has one coefficient choice per power-basis coordinate. -/
theorem natCard_of_monic (hg : g.Monic) :
    Nat.card (AdjoinRoot g) = Nat.card R ^ g.natDegree := by
  rw [Nat.card_congr (powerBasisAux' hg).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

end AdjoinRoot

namespace Cslib.ForMathlib.AdjoinRoot

open _root_.AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {g : R[X]}

/-- Reducing the coefficients maps the class of `P` to the class of `P.map φ`. -/
theorem map_mk (q : S[X]) (h : q ∣ g.map φ) (P : R[X]) :
    map φ g q h (mk g P) = mk q (P.map φ) := by
  have : (map φ g q h).comp (mk g) = (mk q).comp (mapRingHom φ) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, mk_C, map_of, coe_mapRingHom, Polynomial.map_C]
    · simp only [RingHom.comp_apply, mk_X, map_root, coe_mapRingHom, Polynomial.map_X]
  exact congrArg (fun F : R[X] →+* AdjoinRoot q => F P) this

end Cslib.ForMathlib.AdjoinRoot

namespace Cslib.ForMathlib.AdjoinRoot

open _root_.AdjoinRoot
open scoped IntermediateField

/-- In a tower of two root extensions, the second root generates the full extension over
the base if the intermediate generator belongs to its simple extension over the base. -/
theorem adjoin_root_tower_eq_top_of_mem {F : Type*} [Field F] {f : F[X]}
    [Fact (Irreducible f)] {g : (AdjoinRoot f)[X]} [Fact (Irreducible g)]
    (h : algebraMap (AdjoinRoot f) (AdjoinRoot g) (root f) ∈ F⟮root g⟯) :
    F⟮root g⟯ = ⊤ := by
  let L := F⟮root g⟯
  have htop : Algebra.adjoin F
      (algebraMap (AdjoinRoot f) (AdjoinRoot g) '' {root f} ∪ {root g}) = ⊤ := by
    rw [← Algebra.adjoin_eq_adjoin_union F {root f} {root g} AdjoinRoot.adjoinRoot_eq_top,
      AdjoinRoot.adjoinRoot_eq_top, Subalgebra.restrictScalars_top]
  have hle : ⊤ ≤ L.toSubalgebra := by
    rw [← htop, Algebra.adjoin_le_iff, Set.image_singleton, Set.union_subset_iff,
      Set.singleton_subset_iff, Set.singleton_subset_iff]
    exact ⟨h, IntermediateField.mem_adjoin_simple_self F (root g)⟩
  exact top_unique fun _ hy => hle hy

end Cslib.ForMathlib.AdjoinRoot

namespace AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {g : R[X]}

/-- Reducing the coefficients is surjective when `φ` is. -/
theorem map_surjective_of_surjective (q : S[X]) (h : q ∣ g.map φ)
    (hφ : Function.Surjective φ) : Function.Surjective (map φ g q h) := by
  intro y
  obtain ⟨Q, rfl⟩ := mk_surjective y
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective φ hφ Q
  exact ⟨mk g P, Cslib.ForMathlib.AdjoinRoot.map_mk φ q h P⟩

/-- **An element vanishes after reducing the coefficients** of a monic `g` exactly when the
coefficients of its representative of degree below `deg g` do: that representative reduces to a
polynomial of degree below `deg (g.map φ)`, which `g.map φ` divides only when it is zero. -/
theorem map_eq_zero_iff [Nontrivial S] (hg : g.Monic) {q : S[X]} (h : q ∣ g.map φ)
    (hq : q = g.map φ) (x : AdjoinRoot g) :
    map φ g q h x = 0 ↔ ∀ i, φ ((modByMonicHom hg x).coeff i) = 0 := by
  subst hq
  have := φ.domain_nontrivial
  obtain ⟨Q, rfl⟩ := mk_surjective x
  rw [modByMonicHom_mk]
  set P := Q %ₘ g
  have hx : mk g P = mk g Q := by simpa [modByMonicHom_mk] using mk_leftInverse hg (mk g Q)
  have hdeg : (P.map φ).degree < (g.map φ).degree := by
    rw [hg.degree_map]
    exact degree_map_le.trans_lt (degree_modByMonic_lt _ hg)
  rw [← hx, Cslib.ForMathlib.AdjoinRoot.map_mk, mk_eq_zero]
  refine Iff.trans ⟨fun hdvd => by_contra fun h0 =>
    (hg.map φ).not_dvd_of_degree_lt h0 hdeg hdvd, fun h0 => h0 ▸ dvd_zero _⟩
    ⟨fun h0 i => by rw [← coeff_map, h0, coeff_zero],
      fun h => by
        ext i
        rw [coeff_map, h, coeff_zero]⟩

end AdjoinRoot
