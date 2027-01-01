/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib.FieldTheory.Finite.Extension)

public import CslibFrontier.Init
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Extension

/-!
# Polynomial representatives of finite field elements

For a monic modulus `f`, Mathlib's linear map `AdjoinRoot.modByMonicHom` takes each
class to its unique remainder. Its linearity handles zero, addition and negation.
We characterize the range and describe one, multiplication and inversion on remainders.

## Main results

* `nonempty_algEquiv_adjoinRoot_iff`: over a finite field, any irreducible polynomial
  of the right degree presents a given extension.
* `range_modByMonicHom`: the representatives are exactly the polynomials of lower degree.
* `modByMonicHom_mul`, `modByMonicHom_inv`: arithmetic by polynomial reduction.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 5.1.7,
  Lemma 5.1.8, Corollary 5.1.10 and Exercise 5.6, pp. 96–97, 103][GuruswamiRudraSudan2025].
  We prove the algebraic representation laws. Bit encodings and polynomial running
  times in Exercise 5.6 remain open.
-/

public section

namespace Cslib.ForMathlib.AdjoinRoot

open Polynomial _root_.AdjoinRoot

variable {F : Type*} [Field F] [Finite F] {f : F[X]}

/-- The quotient by an irreducible polynomial of degree `s` presents precisely the
extensions of cardinality `q ^ s`. The modulus need not be monic. -/
theorem nonempty_algEquiv_adjoinRoot_iff (hf : Irreducible f)
    (K : Type*) [Field K] [Algebra F K] :
    Nonempty (K ≃ₐ[F] AdjoinRoot f) ↔ Nat.card K = Nat.card F ^ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have : NeZero f.natDegree := NeZero.of_pos hf.natDegree_pos
  have hd : Module.finrank F (AdjoinRoot f) = f.natDegree :=
    finrank_quotient_span_eq_natDegree (f := f)
  constructor
  · rintro ⟨e⟩
    have : Module.Finite F (AdjoinRoot f) :=
      Module.finite_of_finrank_pos (hd.symm ▸ hf.natDegree_pos)
    rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := F), hd]
  · intro h
    have : Finite K := Nat.finite_of_card_ne_zero
      (h.symm ▸ (pow_pos Nat.card_pos f.natDegree).ne')
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.pow_right_inj Finite.one_lt_card] at h
    obtain ⟨p, hp⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    exact ⟨(FiniteField.algEquivExtension F p _ K h).trans
      (FiniteField.algEquivExtension F p _ (AdjoinRoot f) hd).symm⟩

section Representatives

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Together with `AdjoinRoot.mk_leftInverse`, this identifies the classes bijectively
with their representatives, including the zero polynomial. -/
theorem range_modByMonicHom (hg : g.Monic) :
    LinearMap.range (AdjoinRoot.modByMonicHom hg) = degreeLT R g.natDegree := by
  nontriviality R
  ext p
  rw [LinearMap.mem_range, mem_degreeLT, ← degree_eq_natDegree hg.ne_zero]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨q, rfl⟩ := mk_surjective x
    rw [modByMonicHom_mk]
    exact degree_modByMonic_lt q hg
  · intro h
    exact ⟨mk g p, by rw [modByMonicHom_mk, (modByMonic_eq_self_iff hg).mpr h]⟩

/-- The unit class is represented by the constant polynomial one in positive degree. -/
theorem modByMonicHom_one (hg : g.Monic) (hd : 0 < g.natDegree) :
    AdjoinRoot.modByMonicHom hg 1 = 1 := by
  nontriviality R
  rw [← map_one (mk g), modByMonicHom_mk, modByMonic_eq_self_iff hg]
  exact degree_lt_degree (by rwa [natDegree_one])

/-- Multiply the polynomial representatives and take the remainder. -/
theorem modByMonicHom_mul (hg : g.Monic) (x y : AdjoinRoot g) :
    AdjoinRoot.modByMonicHom hg (x * y) =
      (AdjoinRoot.modByMonicHom hg x * AdjoinRoot.modByMonicHom hg y) %ₘ g := by
  rw [← modByMonicHom_mk hg, map_mul (mk g), mk_leftInverse hg x, mk_leftInverse hg y]

end Representatives

/-- Inversion on representatives is modular exponentiation with exponent `q ^ s - 2`.
The nonzero hypothesis matters already over the binary field, where this exponent is zero
in degree one. -/
theorem modByMonicHom_inv [Fact (Irreducible f)] (hf : f.Monic) {x : AdjoinRoot f}
    (hx : x ≠ 0) :
    AdjoinRoot.modByMonicHom hf x⁻¹ =
      (AdjoinRoot.modByMonicHom hf x ^ (Nat.card F ^ f.natDegree - 2)) %ₘ f := by
  have := hf.finite_adjoinRoot
  have : Finite (AdjoinRoot f) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot f)
  rw [← modByMonicHom_mk hf, map_pow, mk_leftInverse hf x, ← natCard_of_monic hf,
    Nat.card_eq_fintype_card, FiniteField.pow_card_sub_two_eq_inv x hx]

end Cslib.ForMathlib.AdjoinRoot
