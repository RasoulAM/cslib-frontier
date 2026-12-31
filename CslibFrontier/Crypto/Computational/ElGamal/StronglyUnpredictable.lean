/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Strong ciphertext unpredictability of ElGamal encryption

Over a `PrimeOrderGroupFamily`, both multiplicative ElGamal encryption (`elGamalEncryptProb`) and
hybrid Hashed ElGamal encryption (`Encryption.hybridEncrypt (F.hashedElGamalEncapsProb isElem H d)
encryptSym`), when wrapped to surface invalid public keys as error output `none` per
[BonehShoup2023], Section 21.4.1 (p. 872), have strongly unpredictable ciphertexts whenever the
reciprocal group order `(F.order (d n) : ℝ≥0)⁻¹` is negligible along the parameter schedule `d`.

On any malformed or identity public key, the option wrapper returns `pure none`, which contributes
mass `0` to every non-error target `some c`. On any well-formed public key, the ciphertext prefix
`β • g` depends only on the fresh nonzero ephemeral exponent `b ← sampleNonzeroExp n (d n)`, and
the modular sampling error `1 / 2 ^ n` from `sampleNonzeroExp` gives the explicit single-invocation
hit bound `((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n`. Whenever the deterministic group
schedule `fun n => PMF.pure (d n)` satisfies `F.DDH`, `DDH.negligible_expected_inv_order` implies
that `(F.order (d n) : ℝ≥0)⁻¹` (and hence `((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ ≤ 2 * (q)⁻¹`) is
negligible.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.eval_bind_sampleNonzeroExp_apply_le`: shared ciphertext-hit
  bound for any `sampleNonzeroExp`-based computation whose output uniquely determines `b mod q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ciphertextHitBound_elGamalEncryptProb`: single-parameter hit
  bound `((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n` for multiplicative ElGamal.
* `Cslib.Crypto.PrimeOrderGroupFamily.stronglyUnpredictable_elGamalEncryptProb`: strong
  unpredictability of multiplicative ElGamal under negligible reciprocal group order.
* `Cslib.Crypto.PrimeOrderGroupFamily.ciphertextHitBound_hybrid_hashedElGamal`: single-parameter
  hit bound for hybrid Hashed ElGamal with any DEM `encryptSym`.
* `Cslib.Crypto.PrimeOrderGroupFamily.stronglyUnpredictable_hybrid_hashedElGamal`: strong
  unpredictability of hybrid Hashed ElGamal under negligible reciprocal group order.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  21.4.1 (p. 872), Section 11.5 (pp. 445-451; ElGamal construction and Remark 11.1 on pp. 445-446),
  Exercise 11.5 (p. 459), and Exercise 11.9 (pp. 460-461).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- For any prime-order group `d` (`2 ≤ F.order d`), `(F.order d - 1)⁻¹ ≤ 2 * (F.order d)⁻¹`. -/
theorem inv_order_pred_le_two_mul (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤ 2 * (F.order d : ℝ≥0)⁻¹ := by
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hpos1 : (0 : ℝ≥0) < ((F.order d - 1 : ℕ) : ℝ≥0) := Nat.cast_pos.mpr (by omega)
  have hpos2 : (0 : ℝ≥0) < (F.order d : ℝ≥0) := Nat.cast_pos.mpr (by omega)
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
  exact_mod_cast (by omega : 1 * F.order d ≤ 2 * (F.order d - 1))

/-- Shared hit-bound lemma for any computation that binds `b ← F.sampleNonzeroExp n d` and whose
output `x` uniquely determines `(b : ZMod (F.order d))`. -/
theorem eval_bind_sampleNonzeroExp_apply_le (F : PrimeOrderGroupFamily)
    {α : Type} (n : ℕ) (d : F.Desc)
    (body : ℕ → ProbComp α)
    (x : α)
    (hdet : ∀ b₁ b₂ : ℕ,
      ProbComp.eval (body b₁) x ≠ 0 →
      ProbComp.eval (body b₂) x ≠ 0 →
      (b₁ : ZMod (F.order d)) = (b₂ : ZMod (F.order d))) :
    ((ProbComp.eval (do let b ← F.sampleNonzeroExp n d; body b)) x).toNNReal ≤
      ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  by_cases hex : ∃ b₀ : ℕ,
      b₀ ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support ∧ ProbComp.eval (body b₀) x ≠ 0
  · rcases hex with ⟨b₀, hb₀_supp, hb₀⟩
    let β₀ : ZMod (F.order d) := (b₀ : ZMod (F.order d))
    have hβ₀ : β₀ ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb₀_supp
    let u₀ : (ZMod (F.order d))ˣ := Units.mk0 β₀ hβ₀
    let gReal : Game := (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
      PMF.pure (decide ((b : ZMod (F.order d)) = β₀))
    let gIdeal : Game := (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind
      fun u => PMF.pure (decide ((u : ZMod (F.order d)) = β₀))
    have hle_ind :
        (ProbComp.eval (do let b ← F.sampleNonzeroExp n d; body b)) x ≤ gReal true := by
      rw [ProbComp.eval_bind, PMF.bind_apply]
      dsimp only [gReal]
      rw [PMF.bind_apply]
      refine tsum_le_tsum fun b => ?_
      by_cases hb : ProbComp.eval (body b) x = 0
      · simp [hb]
      · have hβ : (b : ZMod (F.order d)) = β₀ := hdet b b₀ hb hb₀
        simp only [hβ, PMF.pure_apply, decide_true, ↓reduceIte, mul_one]
        exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
    have hadv : Game.advantage gReal gIdeal ≤ 1 / 2 ^ n :=
      F.advantage_bind_sampleNonzeroExp_units_le n d (fun β => PMF.pure (decide (β = β₀)))
    have hideal : gIdeal.succProbability = ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
      have hcard : Fintype.card (ZMod (F.order d))ˣ = F.order d - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
      have h1 : gIdeal true = (Fintype.card (ZMod (F.order d))ˣ : ℝ≥0∞)⁻¹ := by
        have hiff : ∀ u : (ZMod (F.order d))ˣ, ((u : ZMod (F.order d)) = β₀) ↔ u₀ = u :=
          fun u => by simp [u₀, Units.ext_iff, eq_comm]
        simpa only [gIdeal, hiff] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true u₀
      rw [Game.succProbability, h1, hcard]
      ennreal_to_nnreal
    have hreal_le : gReal.succProbability ≤ ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, ← hideal]
      have hadv' := Game.coe_advantage gReal gIdeal ▸ NNReal.coe_le_coe.mpr hadv
      linarith [le_abs_self ((gReal.succProbability : ℝ) - gIdeal.succProbability)]
    exact (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle_ind).trans hreal_le
  · push Not at hex
    have hzero : (ProbComp.eval (do let b ← F.sampleNonzeroExp n d; body b)) x = 0 := by
      rw [ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun b => ?_
      by_cases hbs : b ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support
      · simp [hex b hbs]
      · simp only [PMF.mem_support_iff, not_not] at hbs
        simp [hbs]
    rw [hzero]
    simp

/-- At each security parameter `n`, multiplicative ElGamal encryption `elGamalEncryptProb` (with
invalid public keys surfaced as error output `none`) has ciphertext hit bound
`((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n`, uniformly over all public keys and messages. -/
theorem ciphertextHitBound_elGamalEncryptProb (F : PrimeOrderGroupFamily)
    {Msg : Type} (isElem : F.Desc × List Bool → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (n : ℕ) :
    CiphertextHitBound
      (fun pk m =>
        if F.isWellFormedElGamalPublicKey isElem (d n) pk then
          some <$> F.elGamalEncryptProb isElem encodeMsg d n pk m
        else
          pure none)
      (((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  intro pk m c
  by_cases hpk : F.isWellFormedElGamalPublicKey isElem (d n) pk = true
  · simp only [hpk, ↓reduceIte, ProbComp.eval_map,
      Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective _)]
    unfold elGamalEncryptProb
    simp only [hpk, ↓reduceIte]
    refine F.eval_bind_sampleNonzeroExp_apply_le n (d n)
      (fun b => pure (encProd encBits encBits
        (F.encodeElGamalEncrypt (d n, dropDelimited pk, encodeMsg (d n) m, b)))) c ?_
    intro b₁ b₂ h₁ h₂
    simp only [ProbComp.eval_pure, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h₁ h₂
    have hu₁ := (congrArg undelimit h₁).trans (undelimit_encProd_encBits _ _ _)
    have hu₂ := (congrArg undelimit h₂).trans (undelimit_encProd_encBits _ _ _)
    have hsmul : F.smul (d n, b₁, F.encode (d n) (F.generator (d n))) =
        F.smul (d n, b₂, F.encode (d n) (F.generator (d n))) := by
      simpa [encodeElGamalEncrypt] using hu₁.symm.trans hu₂
    simp only [F.smul_encode] at hsmul
    exact F.smul_generator_injective (d n) (F.encode_injective (d n) hsmul)
  · simp [hpk, ProbComp.eval_pure, PMF.pure_apply]

/-- Multiplicative ElGamal encryption `elGamalEncryptProb` (surfacing invalid public keys as error
output `none`) has strongly unpredictable ciphertexts ([BonehShoup2023], Section 21.4.1, p. 872)
whenever `(F.order (d n) : ℝ≥0)⁻¹` is negligible. In particular, `hord` follows from
`F.DDH (fun n => PMF.pure (d n))` via `DDH.negligible_expected_inv_order`. -/
theorem stronglyUnpredictable_elGamalEncryptProb (F : PrimeOrderGroupFamily)
    {Msg : Type} (isElem : F.Desc × List Bool → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc)
    (hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹) :
    StronglyUnpredictable
      (fun n pk m =>
        if F.isWellFormedElGamalPublicKey isElem (d n) pk then
          some <$> F.elGamalEncryptProb isElem encodeMsg d n pk m
        else
          pure none) := by
  refine StronglyUnpredictable.of_bound ?_
    (F.ciphertextHitBound_elGamalEncryptProb isElem encodeMsg d)
  negligible using fun n => add_le_add (F.inv_order_pred_le_two_mul (d n)) le_rfl

/-- At each security parameter `n`, hybrid Hashed ElGamal encryption
`Encryption.hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym` (with invalid public
keys surfaced as error output `none`) has ciphertext hit bound
`((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n`, uniformly over all public keys, messages, and
symmetric encryption components `encryptSym`. -/
theorem ciphertextHitBound_hybrid_hashedElGamal (F : PrimeOrderGroupFamily)
    {Msg : Type} (isElem : F.Desc × List Bool → Bool) (H : F.Desc × List Bool → List Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (d : ℕ → F.Desc) (n : ℕ) :
    CiphertextHitBound
      (fun pk m =>
        if F.isWellFormedElGamalPublicKey isElem (d n) pk then
          some <$> Encryption.hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym n pk m
        else
          pure none)
      (((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  intro pk m c
  by_cases hpk : F.isWellFormedElGamalPublicKey isElem (d n) pk = true
  · simp only [hpk, ↓reduceIte, ProbComp.eval_map,
      Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective _)]
    unfold Encryption.hybridEncrypt hashedElGamalEncapsProb
    simp only [hpk, ↓reduceIte]
    rw [bind_assoc]
    refine F.eval_bind_sampleNonzeroExp_apply_le n (d n)
      (fun b => do
        let ctDem ← encryptSym n (H (d n, F.smul (d n, b, dropDelimited pk))) m
        return encProd encBits encBits
          (F.smul (d n, b, F.encode (d n) (F.generator (d n))), ctDem)) c ?_
    intro b₁ b₂ h₁ h₂
    have extract (b : ℕ)
        (hb : ProbComp.eval (do
          let ctDem ← encryptSym n (H (d n, F.smul (d n, b, dropDelimited pk))) m
          return encProd encBits encBits
            (F.smul (d n, b, F.encode (d n) (F.generator (d n))), ctDem)) c ≠ 0) :
        undelimit c = F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)) := by
      have hc := (PMF.mem_support_iff _ _).mpr hb
      supp_cases hc
      simp [F.smul_encode]
    exact F.smul_generator_injective (d n)
      (F.encode_injective (d n) ((extract b₁ h₁).symm.trans (extract b₂ h₂)))
  · simp [hpk, ProbComp.eval_pure, PMF.pure_apply]

/-- Hybrid Hashed ElGamal encryption (surfacing invalid public keys as error output `none`) has
strongly unpredictable ciphertexts ([BonehShoup2023], Section 21.4.1, p. 872) whenever
`(F.order (d n) : ℝ≥0)⁻¹` is negligible. In particular, `hord` follows from
`F.DDH (fun n => PMF.pure (d n))` via `DDH.negligible_expected_inv_order`. -/
theorem stronglyUnpredictable_hybrid_hashedElGamal (F : PrimeOrderGroupFamily)
    {Msg : Type} (isElem : F.Desc × List Bool → Bool) (H : F.Desc × List Bool → List Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (d : ℕ → F.Desc)
    (hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹) :
    StronglyUnpredictable
      (fun n pk m =>
        if F.isWellFormedElGamalPublicKey isElem (d n) pk then
          some <$> Encryption.hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym n pk m
        else
          pure none) := by
  refine StronglyUnpredictable.of_bound ?_
    (F.ciphertextHitBound_hybrid_hashedElGamal isElem H encryptSym d)
  negligible using fun n => add_le_add (F.inv_order_pred_le_two_mul (d n)) le_rfl

end Cslib.Crypto.PrimeOrderGroupFamily
