/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgSem
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgArith
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.EncLen

/-!
# The sizes of the data of the checking program

[Fortnow2026, Section 5.3] The data of the checking program have sizes that are polynomial in `h`,
with the free part of `h ^ μ` bits, and the clock of the tableau is `2 ^ (ℓ / 16)`, which is larger
than every fixed power of `h` once `h ^ d ≤ 2 ^ ℓ` with `d` large.
`Cslib.Complexity.TwoQueries.exists_pnum` states this as the facts of
`Cslib.Complexity.TwoQueries.PNum`.

## Main results

* `Cslib.Complexity.TwoQueries.exists_pnum`: the exponent `μ` of the free part and the powers `d₀`
  and numbers `N` beyond which the numeric facts about the data of the checking program hold.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

variable {E A : Set Str}

private theorem length_vOf (e x : List Bool) (h ℓ : ℕ) (ib c : List Bool) :
    (vOf ⟨e, x, h, ℓ, ib, c⟩).length =
      4 * e.length + 4 * x.length + 4 * h + 4 * ℓ + 4 * ib.length + 2 * c.length + 11 := by
  unfold vOf
  rw [pdEnc_apply]
  enc_len

private theorem length_pinEnc (s : List Bool) (d : PDat) (π : List Bool) :
    (pinEnc ⟨s, d, π⟩).length = 2 * s.length + 1 + (vOf d).length + π.length := by
  rw [pinEnc_apply]
  unfold vOf
  enc_len

private theorem length_reqEnc_le (e s v cert : List Bool) (m t s' h' : ℕ) :
    (reqEnc ⟨⟨e, s, v, m, t⟩, cert, s', h'⟩).length ≤
      4 * e.length + 4 * s.length + 4 * v.length + 4 * Nat.size m + 2 * t + 2 * cert.length +
        2 * s' + h' + 12 := by
  have hm : (Cslib.Encoding.encNat m).length = Nat.size m := Nat.size_eq_bits_len m
  simp only [reqEnc_apply, reqEncFields, encProd_apply, tabEnc_apply]
  enc_len

/-- A bound on the sizes that the free part has to hold. -/
private def rhoF (σ cP dP n : ℕ) : ℕ :=
  (2 * n + 1) + certLength (σ + n) (n + 2) +
    cP * (110 * n + 2 * certLength (σ + n) (n + 2) + 100 + 1) ^ dP

variable (I : PIngr E A)

/-- The length of the certificates is at most `certLength` at sizes linear in any `n ≥ h > ℓ`. -/
theorem certLen_le {h ℓ n : ℕ} (hℓ : ℓ < h) (hn : h ≤ n) :
    I.certLen h ℓ ≤ certLength (I.K.S + 5 + n) (n + 2) := by
  have hr : I.rr ℓ ≤ I.K.S + 5 + n := by
    unfold PIngr.rr
    omega
  exact certLength_mono hr (by omega)

/-- **The numeric facts about the data of the checking program** [Fortnow2026, Section 5.3]: the
free part has `h ^ μ` bits for an exponent `μ` that does not depend on `d`, and for `d` large, `h`
large and `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d)`, all sizes of the data are polynomial in `h` and below the
clock `2 ^ (ℓ / 16)`. -/
theorem exists_pnum (P : ProgCode I) :
    ∃ μ d₀ N : ℕ, 1 ≤ μ ∧ ∀ d, d₀ ≤ d → ∃ N', ∀ (x : Str) (h ℓ : ℕ),
      N + N' ≤ h → x.length ≤ h → I.C.width x ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
        PNum I P (h ^ μ) x h ℓ := by
  obtain ⟨Tc, Td, hT⟩ := polynomiallyBounded_iff_le.1 P.T_poly
  obtain ⟨Preq, hPreq⟩ := exists_polynomial_eval_length_le I.req_pt I.pE
  obtain ⟨cP, dP, hP⟩ :=
    polynomiallyBounded_iff_le.1 (Cslib.PolynomiallyBounded.polynomial_eval Preq)
  have hρ : PolynomiallyBounded (rhoF (I.K.S + 5) cP dP) := by
    unfold rhoF certLength
    fun_prop
  obtain ⟨μ, N1, hμ, hfix⟩ := exists_fixed_point hρ
  obtain ⟨d1, N2, hc1⟩ := exists_clock (f := fun h => Tc * (24 * h + 17 + h ^ μ) ^ Td +
    (26 * h + 18 + h ^ μ) + (I.K.C * (((h + 1) ^ I.K.D + 23 * h + 16 + h ^ μ) ^ 4) + I.K.C))
    (by fun_prop)
  refine ⟨μ, max d1 (2 * I.K.S + 10),
    max (max N1 N2) (max (max P.e.length (I.K.S + 5)) 2), hμ, fun d hd => ?_⟩
  obtain ⟨N', hN'⟩ := exists_ell_lt d
  refine ⟨N', fun x h ℓ hN hxl hw hℓ1 hℓ2 => ?_⟩
  have h2 : 2 ≤ h := by omega
  have hℓ : ℓ < h := hN' h (by omega) ℓ hℓ2
  have hdℓ : d ≤ ℓ := by
    have h1 : 2 ^ d ≤ h ^ d := Nat.pow_le_pow_left h2 d
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (le_trans h1 hℓ1)
  have hcl : Tc * (24 * h + 17 + h ^ μ) ^ Td + (26 * h + 18 + h ^ μ) +
      (I.K.C * (((h + 1) ^ I.K.D + 23 * h + 16 + h ^ μ) ^ 4) + I.K.C) ≤ 2 ^ (ℓ / 16) :=
    hc1 d (by omega) h (by omega) ℓ hℓ1
  have hfixh := hfix h (by omega)
  unfold rhoF at hfixh
  have hszn : Nat.size (h ^ μ) ≤ (μ + 1) * h := by
    have := Nat.mul_le_mul_left μ (Nat.size_le_self h)
    nlinarith [Nat.size_pow_le h μ]
  have hmono : 2 ^ (ℓ / 16) ≤ 2 ^ (ℓ / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnh : h ≤ (μ + 1) * h := Nat.le_mul_of_pos_left _ (by omega)
  have hcert := certLen_le I hℓ hnh
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s ib c π hs hib hc hπ
    have hl := length_pinEnc s ⟨P.e, x, h, ℓ, ib, c⟩ π
    rw [length_vOf] at hl
    have hbound : (pinEnc ⟨s, ⟨P.e, x, h, ℓ, ib, c⟩, π⟩).length + 1 ≤ 24 * h + 17 + h ^ μ := by
      omega
    calc P.T _ ≤ Tc * ((pinEnc ⟨s, ⟨P.e, x, h, ℓ, ib, c⟩, π⟩).length + 1) ^ Td := hT _
      _ ≤ Tc * (24 * h + 17 + h ^ μ) ^ Td :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound _)
      _ ≤ 2 ^ (ℓ / 16) := by omega
      _ = 2 ^ s.length := by rw [hs]
  · intro s ib c hs hib hc
    have hv := length_vOf P.e x h ℓ ib c
    have hlt : tabN (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s (h ^ μ)) < 26 * h + 18 + h ^ μ := by
      enc_len [tabN, tabPref, PDat.tabArg, length_delimit]
    have h4 : 0 < 2 ^ (ℓ / 4) := Nat.two_pow_pos _
    change tabN (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s (h ^ μ)) < 2 * 2 ^ (ℓ / 4)
    omega
  · intro s ib c hs hib hc
    have hv := length_vOf P.e x h ℓ ib c
    have hX : (P.e.length + 1) ^ I.K.D + s.length + ((vOf ⟨P.e, x, h, ℓ, ib, c⟩).length +
        h ^ μ) + 1 ≤ (h + 1) ^ I.K.D + 23 * h + 16 + h ^ μ := by
      have : (P.e.length + 1) ^ I.K.D ≤ (h + 1) ^ I.K.D := Nat.pow_le_pow_left (by omega) _
      omega
    have hY : 1 ≤ (2 ^ s.length) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
    change I.K.C * (_ ^ 4 * (2 ^ s.length) ^ 2 + 1) ≤ 2 ^ (ℓ / 4)
    calc I.K.C * (((P.e.length + 1) ^ I.K.D + s.length + ((vOf ⟨P.e, x, h, ℓ, ib, c⟩).length +
            h ^ μ) + 1) ^ 4 * (2 ^ s.length) ^ 2 + 1)
        ≤ I.K.C * (((h + 1) ^ I.K.D + 23 * h + 16 + h ^ μ) ^ 4 * (2 ^ s.length) ^ 2 + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left hX _)) _)
      _ ≤ (I.K.C * ((h + 1) ^ I.K.D + 23 * h + 16 + h ^ μ) ^ 4 + I.K.C) * (2 ^ s.length) ^ 2 := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, ← Nat.mul_assoc]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hY) _
      _ ≤ 2 ^ (ℓ / 16) * (2 ^ s.length) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (3 * (ℓ / 16)) := by rw [hs, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (ℓ / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro s ibp cm cert hs hibp hcm hcert'
    have hv := length_vOf P.e x h ℓ ibp cm
    have hreq : (reqEnc ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert, h + 2, h⟩).length ≤
        110 * ((μ + 1) * h) + 2 * certLength (I.K.S + 5 + (μ + 1) * h) ((μ + 1) * h + 2) + 100 := by
      have h1 : (reqEnc ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert, h + 2, h⟩).length ≤
          4 * P.e.length + 4 * s.length + 4 * (vOf ⟨P.e, x, h, ℓ, ibp, cm⟩).length +
            4 * Nat.size (h ^ μ) + 2 * (ℓ / 4) + 2 * cert.length + 2 * (h + 2) + h + 12 :=
        length_reqEnc_le P.e s (vOf ⟨P.e, x, h, ℓ, ibp, cm⟩) cert (h ^ μ) (ℓ / 4) (h + 2) h
      have h3 : s.length ≤ h := by omega
      omega
    have hP3 : cP * ((reqEnc ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert, h + 2,
        h⟩).length + 1) ^ dP ≤ cP * (110 * ((μ + 1) * h) +
          2 * certLength (I.K.S + 5 + (μ + 1) * h) ((μ + 1) * h + 2) + 100 + 1) ^ dP :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hpE : I.pE.eval (I.req ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert, h + 2,
        h⟩).length ≤ Preq.eval (reqEnc ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert,
          h + 2, h⟩).length := hPreq _
    have hP2 := hP (reqEnc ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s (h ^ μ), cert, h + 2,
      h⟩).length
    omega
  · unfold PIngr.rr
    omega

end Cslib.Complexity.TwoQueries
