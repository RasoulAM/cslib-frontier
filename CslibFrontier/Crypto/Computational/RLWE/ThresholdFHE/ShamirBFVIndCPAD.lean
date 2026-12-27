/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirCKKSIndCPAD
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Single-Honest-Party Statistical Simulation for Shamir Threshold BFV

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
qualified-coalition threshold-necessity separation for 1-round `(k + 1)`-of-`n` Shamir threshold
leveled BFV over `Negacyclic (ZMod q) d` (prime `q`, `k < n < q`, `Nat.Coprime n! t`), reusing
`lagrangeQuot` from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean`,
the `n!`-cleared threshold decryption core of
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`, and the scale-invariant BFV
multiplication/relinearization primitives of `CslibFrontier/Crypto/Computational/RLWE/BFV.lean`.
Background: Shamir secret sharing [Shamir1979], integer Lagrange denominator clearing
[Shoup2000Threshold], threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], exact BFV homomorphic arithmetic
[FanVercauteren2012], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party Shamir BFV flooding** (`bfvShamirDecPMF`, `bfvShamirIdealDecPMF`,
   `bfvShamirDecPMF_exact`, `closeTo_bfvShamirDec_ideal`): pairs the combined `(n!) ^ 2`-scaled
   noisy BFV phase with the corrupt participants' smudging coins `(e_sm i)_{i ∈ C ∩ S}`. For any
   honest participant `h ∈ S` with `h ∉ C`, shifting only `e_sm h` by `lagrangeQuot n S h • e`
   absorbs `(n!) ^ 2 • e` exactly, yielding `CloseTo` distance
   `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` (with zero wrap-around requirement for the
   statistical step), while exact `shamirBfvDecrypt` recovers `m` with probability `1` under the
   Shamir BFV no-wrap budget.
2. **Leveled Shamir BFV `IND-CPA^D` scheme and bounds** (`ShamirBFVParams`, `ShamirBFVPublicKey`,
   `ShamirBFVOp`, `ShamirBFVMsg`, `shamirBFVAdmissible`, `shamirBFVRawStep`, `shamirBFVStep`,
   `shamirBFVEvalPlain`, `shamirBFVEvalCt`, `bfvShamirScheme`, `bfvShamirIdealDec`,
   `ValidShamirBFVKeys`, `ValidShamirBFVPair`, `validShamirBFVPair_eval`,
   `bfvShamirScheme_dec_exact_and_closeTo_ideal`, `indCPADAdvantage_bfvShamirScheme_le`,
   `indCPADAdvantage_bfvShamirScheme_le_factorial_sq`): supports `add`, `neg` (tracking BFV
   `q % t` wrap noise), and relinearized `BFV.mul` (reusing `BFV.mulNoise` and
   `BFV.mul_phaseRel_le`).
3. **Qualified-coalition threshold-necessity bound** (`bfvShamirQualifiedDistinguisher`,
   `decQueryBounded_bfvShamirQualifiedDistinguisher`,
   `indCPADAdvantage_bfvShamir_qualified_eq_one`): when `k + 1 ≤ C.card`, the exposed corrupt
   shares reconstruct `n! • s` and recover the exact plaintext of any fresh challenge ciphertext
   `Enc(x₀, x₁)` with `x₀.msg ≠ x₁.msg`, giving exact `IND-CPA^D` advantage `1` with `0`
   decryption queries.

## Scope

* `indCPADAdvantage_bfvShamirScheme_le` and `indCPADAdvantage_bfvShamirScheme_le_factorial_sq`
  are concrete statistical-simulation steps `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean`), not end-to-end
  computational `IND-CPA^D` theorems. `enc` exposes `x.errBd` and the `Option` tag in the clear;
  an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to equal
  public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on the
  relinearization key and fresh ciphertexts under the dealer secret given corrupt shares.
* Each decryption query returns `(comb, corrupt smudging coins on C ∩ P.S)` rather than individual
  honest partial decryptions. For transcript-level simulation including honest partials, see
  `multiShamir_closeTo` in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`.
* `shamirBFVAdmissible` uses the coalition-independent `P.S.card * n! ^ 2 * P.smudgeBd` bound so
  exact recovery calls `shamirBfvDecrypt_correct` directly. `closeTo_bfvShamirDec_ideal` holds
  without a wrap-around guard because `bfvShamirDecPMF` outputs modulo `q`.
* Encryption is symmetric-key under the dealer secret `s`; key generation samples `s ← secretLaw`,
  uniform degree-`≤ k` Shamir randomness, and `rlk` for `s ^ 2 → s`. Static semi-honest
  corruptions only; distributed key generation, active security, and adaptive corruptions are out
  of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirIdealDecPMF`: real and plaintext-only flooded Shamir
  threshold BFV decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBFVParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBFVPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBFVOp`, `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBFVMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVEvalCt`: parameters, key view, leveled BFV operations,
  and admissibility-gated evaluation.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirBFVKeys`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirBFVPair`: Shamir threshold BFV `ApproxHEScheme`,
  ideal simulator, and tracked invariants.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirQualifiedDistinguisher`: `0`-decryption-query
  distinguisher witnessing threshold necessity when `k + 1 ≤ C.card`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bfvShamirDec_ideal`: exact `shamirBfvDecrypt` recovery
  and single-honest-party statistical simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.validShamirBFVPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvShamirScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvShamirScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvShamirScheme_le_factorial_sq`: invariant
  preservation, paired exact decryption and flooding simulation, and adaptive `IND-CPA^D`
  statistical-simulation bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bfvShamirQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvShamir_qualified_eq_one`: exact
  qualified-coalition `IND-CPA^D` advantage `1` with `0` decryption queries.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Single-Honest-Party Shamir BFV Flooding -/

/-- Real flooded `(k + 1)`-of-`n` Shamir threshold BFV decryption: draws independent uniform
smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`, combines `S` via
`shamirCombine` of `shamirPartial n 1`, and outputs the combined noisy phase modulo `q` paired
with the corrupt participants' coins `(e_sm i)_{i ∈ C ∩ S}`. -/
@[expose] noncomputable def bfvShamirDecPMF {d q n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (shamirCombine S ct fun i => shamirPartial n 1 ct (shares i) (e_sm i), fun i => e_sm i.val)

/-- Ideal plaintext-only flooded Shamir threshold BFV decryption: outputs
`castPoly ((n!) ^ 2 • (BFV.delta q t • BFV.plainLift m) - ∑ i ∈ S, lagrangeInt n S i • e_sm i)`
paired with `(e_sm i)_{i ∈ C ∩ S}`, independent of the shares and ciphertext error. -/
@[expose] noncomputable def bfvShamirIdealDecPMF (t q : ℕ) {d n : ℕ} (S C : Finset (Fin n))
    (B_sm : ℕ) (m : Negacyclic (ZMod t) d) :
    PMF (Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (castPoly (((Nat.factorial n ^ 2 : ℕ) : ℤ) • ((BFV.delta q t : ℤ) • BFV.plainLift m) -
        ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i),
      fun i => e_sm i.val)

/-- Exact threshold BFV plaintext recovery for every output supported by `bfvShamirDecPMF`:
applying `((n!) ^ 2)⁻¹ • BFV.decrypt t 0 ⟨0, comb⟩` recovers `m` with probability `1` under the
Shamir BFV no-wrap budget. -/
theorem bfvShamirDecPMF_exact {d t q k n B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q)
    {comb : Negacyclic (ZMod q) d} {coins : (i : ↥(C ∩ S)) → Negacyclic ℤ d}
    (hy : (comb, coins) ∈ (bfvShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct).support) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BFV.decrypt t 0 ⟨0, comb⟩ = m := by
  supp_cases hy [bfvShamirDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  rw [← hcomb]
  exact shamirBfvDecrypt_correct hkn hnq hcop r s S hS ct m e e_sm hphase he
    (fun i _ l => (mem_support_polyUniformPMF d B_sm (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i) l) hq

/-- Single-honest-party Shamir BFV flooding: for any honest participant `h ∈ S` with `h ∉ C`,
shifting only `e_sm h` by `lagrangeQuot n S h • e` absorbs `(n!) ^ 2 • e` exactly while leaving
all other coins (including corrupt coins on `C ∩ S`) unchanged, yielding `CloseTo` distance
`d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` with no wrap-around guard. -/
theorem closeTo_bfvShamirDec_ideal {d t q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (h : Fin n) (hhS : h ∈ S) (hhC : h ∉ C)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)) :
    CloseTo (bfvShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct)
      (bfvShamirIdealDecPMF t q S C B_sm m)
      ((((d * (lagrangeQuot n S h).natAbs * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  set X : Negacyclic ℤ d := lagrangeQuot n S h • e
  have hX : ∀ l, |X.coeffs l| ≤ (((lagrangeQuot n S h).natAbs * B_e : ℕ) : ℤ) := fun l => by
    simpa only [X, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs,
      Nat.cast_mul] using mul_le_mul_of_nonneg_left (he l) (Nat.cast_nonneg _)
  let I : (Fin n → Negacyclic ℤ d) → Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d) :=
    fun e_sm => (castPoly (((Nat.factorial n ^ 2 : ℕ) : ℤ) •
        ((BFV.delta q t : ℤ) • BFV.plainLift m) -
        ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i), fun i => e_sm i.val)
  have hreal : bfvShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        I (Function.update e_sm h (e_sm h - X)) := by
    refine PMF.map_congr_on_support _ _ _ fun e_sm _ => Prod.ext ?_ (funext fun i => ?_)
    · rw [shamirCombine_scaled_eq 1 hkn hnq r s S hS ct e_sm, hphase, one_smul,
        ← BGV.castPoly_smul_nat, ← map_sub]
      refine congrArg castPoly ?_
      rw [← Finset.add_sum_erase S _ hhS, ← Finset.add_sum_erase S _ hhS]
      have herase : ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x •
          Function.update e_sm h (e_sm h - X) x =
          ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x • e_sm x :=
        Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
      dsimp only [X]
      rw [Function.update_self, smul_sub, smul_smul (ThresholdRSA.lagrangeInt n S h),
        lagrangeInt_mul_lagrangeQuot, herase, smul_add, smul_smul]
      push_cast
      abel_nf
    · have hne : i.val ≠ h := fun heq => hhC (heq ▸ (Finset.mem_inter.mp i.property).1)
      change e_sm i.val = Function.update e_sm h (e_sm h - X) i.val
      rw [Function.update_of_ne hne]
  rw [hreal, bfvShamirIdealDecPMF]
  simpa only [_root_.PMF.map_comp, Function.comp_def, mul_assoc] using
    (piFintype_polyUniformPMF_update_sub_closeTo h X hX).map I

/-! ### 2. Leveled Shamir Threshold BFV Scheme -/

/-- Public parameters of the leveled `(k + 1)`-of-`n` Shamir threshold BFV scheme over
`Negacyclic (ZMod q) d` with plaintext modulus `t`. -/
structure ShamirBFVParams (d t q k n : ℕ) where
  /-- Positivity of the plaintext modulus `t`. -/
  ht : 0 < t
  /-- Threshold below the number of parties. -/
  hkn : k < n
  /-- Evaluation points `1, …, n` are nonzero modulo `q`. -/
  hnq : n < q
  /-- Coprimality `Nat.Coprime n! t` for inverting `(n!) ^ 2` modulo `t`. -/
  hcop : Nat.Coprime (Nat.factorial n) t
  /-- Base exponent `b` of the `2 ^ b` relinearization gadget. -/
  b : ℕ
  /-- Number of gadget digits for the relinearization key. -/
  ksLen : ℕ
  /-- Gadget completeness `q ≤ 2 ^ (ksLen * b)`. -/
  q_le_gadget : q ≤ 2 ^ (ksLen * b)
  /-- Qualified participating decryption set. -/
  S : Finset (Fin n)
  /-- The participating set is qualified. -/
  hS : k + 1 ≤ S.card
  /-- Coefficientwise `ℓ_∞` bound on the integer dealer secret `s`. -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius. -/
  smudgeBd : ℕ

/-- Public key view exposed to corrupt coalition `C`: corrupt Shamir shares and the
relinearization key for `s ^ 2 → s`. -/
structure ShamirBFVPublicKey (d q ksLen : ℕ) {n : ℕ} (C : Finset (Fin n)) where
  /-- Secret shares of the corrupt coalition `C`. -/
  corruptShares : (i : C) → Negacyclic (ZMod q) d
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen

/-- Homomorphic operations supported by `bfvShamirScheme`. -/
inductive ShamirBFVOp : Type
  /-- Homomorphic addition of two BFV ciphertexts. -/
  | add
  /-- Homomorphic negation of a BFV ciphertext. -/
  | neg
  /-- Relinearized BFV multiplication (`BFV.mul`). -/
  | mul

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the Shamir BFV
combined no-wrap guard required by `shamirBfvDecrypt_correct`. -/
@[expose] def shamirBFVAdmissible {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (Nat.factorial n ^ 2 * errBd + P.S.card * Nat.factorial n ^ 2 * P.smudgeBd) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q)

/-- BFV plaintext message tagged with an admissible tracked `ℓ_∞` error budget. -/
structure ShamirBFVMsg {d t q k n : ℕ} (P : ShamirBFVParams d t q k n) where
  /-- Public tracked `ℓ_∞` ciphertext error budget. -/
  errBd : ℕ
  /-- Underlying BFV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and combined Shamir BFV no-wrap admissibility guard. -/
  admissible : shamirBFVAdmissible P errBd = true

instance {d t q k n : ℕ} {P : ShamirBFVParams d t q k n} : DecidableEq (ShamirBFVMsg P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨ea, ma, _⟩ := a
    obtain ⟨eb, mb, _⟩ := b
    simp only [ShamirBFVMsg.mk.injEq]

/-- Raw error-budget transition before admissibility gating (`q % t` wrap noise on `add` and
`neg`, and `BFV.mulNoise` on `mul`). -/
@[expose] def shamirBFVRawStep {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (op : ShamirBFVOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .neg, [b₁] => some (b₁ + q % t)
  | .mul, [b₁, b₂] => some (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd b₁ b₂)
  | _, _ => none

/-- Admissibility-gated error-budget transition for `ShamirBFVOp`. -/
@[expose] def shamirBFVStep {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (op : ShamirBFVOp) (inputs : List ℕ) : Option ℕ :=
  (shamirBFVRawStep P op inputs).filter (shamirBFVAdmissible P)

/-- Plaintext semantics of `ShamirBFVOp` on `Option`-wrapped admissible messages. -/
@[expose] def shamirBFVEvalPlain {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (op : ShamirBFVOp) (inputs : List (Option (ShamirBFVMsg P))) : Option (ShamirBFVMsg P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : shamirBFVStep P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : shamirBFVStep P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : shamirBFVStep P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the same `shamirBFVStep` gate as
`shamirBFVEvalPlain`. -/
@[expose] def shamirBFVEvalCt {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBFVParams d t q k n) (pk : ShamirBFVPublicKey d q P.ksLen C)
    (op : ShamirBFVOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (shamirBFVStep P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .neg, [some (b₁, c₁)] =>
      (shamirBFVStep P .neg [b₁]).map fun b => (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (shamirBFVStep P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (BFV.mul t P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Budget-gated `(k + 1)`-of-`n` Shamir threshold BFV `ApproxHEScheme` for corrupt coalition `C`.
-/
@[expose] noncomputable def bfvShamirScheme {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ShamirBFVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBFVPublicKey d q P.ksLen C)
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
      ShamirBFVOp (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) where
  keyGen := secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).bind fun r =>
      (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA =>
        (PMF.iid errorIntLaw P.ksLen).map fun e_rlk =>
          ⟨⟨fun i => shamirShare P.hkn P.hnq r (castPoly s) i.val,
            kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA e_rlk⟩, (s, r)⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some x => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorIntLaw.map fun e => some (x.errBd, BFV.encrypt t (castPoly sk.1) a e x.msg)
  evalPlain := shamirBFVEvalPlain P
  evalCt := shamirBFVEvalCt P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (bfvShamirDecPMF P.S C P.smudgeBd (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1)) lct).map
          some

/-- Plaintext-only ideal decryption simulator for `bfvShamirScheme`. -/
@[expose] noncomputable def bfvShamirIdealDec {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (C : Finset (Fin n)) (_pk : ShamirBFVPublicKey d q P.ksLen C) (msg : Option (ShamirBFVMsg P)) :
    PMF (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (bfvShamirIdealDecPMF t q P.S C P.smudgeBd x.msg).map some

/-- Well-formedness and `ℓ_∞` error-bound invariant for dealer secret `s` and `pk.rlk`. -/
@[expose] def ValidShamirBFVKeys {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBFVParams d t q k n) (pk : ShamirBFVPublicKey d q P.ksLen C) (s : Negacyclic ℤ d) :
    Prop :=
  (∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ)) ∧
  ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
    IsKSK P.b (castPoly s) (castPoly s ^ 2) pk.rlk e_rlk ∧
    ∀ j l, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)

/-- Tracked phase-error invariant pairing an optional admissible BFV message with an optional
budget-tagged ciphertext under the dealer secret `s`. -/
@[expose] def ValidShamirBFVPair {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (s : Negacyclic ℤ d) (msg : Option (ShamirBFVMsg P)) (ct : Option (ℕ × Ciphertext d q)) :
    Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ v : Negacyclic ℤ d,
        BFV.PhaseRel t (castPoly s) lct (BFV.plainLift x.msg) v ∧
        ∀ l : Fin d, |v.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem bfvNeg_phase_and_noise_le {d t q B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t s ct (BFV.plainLift m) v) (hv : ∀ l, |v.coeffs l| ≤ (B : ℤ)) :
    ∃ v_neg : Negacyclic ℤ d,
      BFV.PhaseRel t s ((-1 : ZMod q) • ct) (BFV.plainLift (-m)) v_neg ∧
      ∀ l, |v_neg.coeffs l| ≤ (B + q % t : ℕ) := by
  have hlift := BFV.plainLift_add_eq m (-m)
  rw [add_neg_cancel, BFV.plainLift_zero, zero_add] at hlift
  refine ⟨-v + ((q % t : ℕ) : ℤ) • BFV.addWrap m (-m), ?_, fun l => ?_⟩
  · have hcast := congrArg (castPoly (q := q) ∘ ((BFV.delta q t : ℤ) • ·)) hlift
    simp only [Function.comp_def, smul_add, BFV.castPoly_delta_mul_t, map_add] at hcast
    change ((-1 : ZMod q) • ct).phase s = _
    rw [Ciphertext.phase_smul, hph, neg_one_smul]
    simp only [map_add, map_neg]
    linear_combination -hcast
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    have h1 := abs_add_le (-v.coeffs l) (((q % t : ℕ) : ℤ) * (BFV.addWrap m (-m)).coeffs l)
    rw [abs_neg, abs_mul, Int.abs_natCast] at h1
    nlinarith [hv l, BFV.abs_addWrap_le_one m (-m) l, Int.natCast_nonneg (q % t)]

/-! ### 3. Preservation, Exact Decryption, Simulation, and Threshold Sharpness -/

/-- Preservation of `ValidShamirBFVPair` across all operations in `ShamirBFVOp`. -/
theorem validShamirBFVPair_eval {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBFVParams d t q k n) {pk : ShamirBFVPublicKey d q P.ksLen C} {s : Negacyclic ℤ d}
    (hpk : ValidShamirBFVKeys P pk s) (op : ShamirBFVOp)
    (ms : List (Option (ShamirBFVMsg P))) (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidShamirBFVPair P s) ms cts) :
    ValidShamirBFVPair P s (shamirBFVEvalPlain P op ms) (shamirBFVEvalCt P pk op cts) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) (lt_trans P.hkn P.hnq))⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x bc
    rcases bc with ⟨b₁, c₁⟩
    rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
    cases op <;> dsimp only [shamirBFVEvalPlain, shamirBFVEvalCt] <;> try trivial
    split
    next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simpa only [hs, Option.map_some, ValidShamirBFVPair, RLWE.materializeCiphertext_eq,
        true_and] using bfvNeg_phase_and_noise_le (castPoly s) c₁ x.msg v₁ hp₁ hv₁
    next hs => simp only [hs, Option.map_none, ValidShamirBFVPair]
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ bc₁ bc₂
    rcases bc₁ with ⟨b₁, c₁⟩
    rcases bc₂ with ⟨b₂, c₂⟩
    rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
    rcases h2 with ⟨rfl, v₂, hp₂, hv₂⟩
    cases op <;> dsimp only [shamirBFVEvalPlain, shamirBFVEvalCt] <;> first | trivial | split
    · next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simpa only [hs, Option.map_some, ValidShamirBFVPair, RLWE.materializeCiphertext_eq,
        true_and] using
        ⟨_, BFV.phase_add_noise_le (castPoly s) c₁ c₂ x₁.msg x₂.msg v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidShamirBFVPair]
    · next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      obtain ⟨hs_bd, e_rlk, hrlk, herlk⟩ := hpk
      simpa only [hs, Option.map_some, ValidShamirBFVPair, RLWE.materializeCiphertext_eq,
        true_and] using
        BFV.mul_phaseRel_le P.b P.ksLen P.kskBd P.secretBd x₁.errBd x₂.errBd P.q_le_gadget s
          hs_bd pk.rlk e_rlk hrlk herlk ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidShamirBFVPair]
  · cases op <;> simp only [shamirBFVEvalPlain, shamirBFVEvalCt, ValidShamirBFVPair]

/-- Paired exact decryption and single-honest-party statistical simulation for
`bfvShamirScheme.dec`: every supported output `(comb, coins)` recovers `x.msg` exactly via
`((n!) ^ 2)⁻¹ • BFV.decrypt t 0 ⟨0, comb⟩`, and for any honest participant `h ∈ P.S \ C`, real and
ideal decryption distributions are `CloseTo` within
`d * |lagrangeQuot n P.S h| * x.errBd / (2 * P.smudgeBd + 1)`. -/
theorem bfvShamirScheme_dec_exact_and_closeTo_ideal {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : ShamirBFVPublicKey d q P.ksLen C)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (x : ShamirBFVMsg P) (b : ℕ) (lct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly sk.1) lct (BFV.plainLift x.msg) v)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (x.errBd : ℤ)) :
    (∀ out ∈ ((bfvShamirScheme P C secretLaw errorIntLaw).dec sk (some (b, lct))).support,
      ∃ comb coins, out = some (comb, coins) ∧
        (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (P.hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
          BFV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (∀ h ∈ P.S, h ∉ C →
      CloseTo ((bfvShamirScheme P C secretLaw errorIntLaw).dec sk (some (b, lct)))
        (bfvShamirIdealDec P C pk (some x))
        ((((d * (lagrangeQuot n P.S h).natAbs * x.errBd : ℕ) : ℝ≥0) /
          (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine ⟨fun out hout => ?_, fun h hhS hhC => ?_⟩
  · dsimp only [bfvShamirScheme] at hout
    supp_cases hout with ⟨⟨comb, coins⟩, hy, rfl⟩
    exact ⟨comb, coins, rfl, bfvShamirDecPMF_exact P.hkn P.hnq P.hcop sk.2 (castPoly sk.1) P.S C
      P.hS lct x.msg v hph hv (of_decide_eq_true x.admissible).2.2 hy⟩
  · exact (closeTo_bfvShamirDec_ideal P.hkn P.hnq sk.2 (castPoly sk.1) P.S C P.hS h hhS hhC
      lct x.msg v hph hv).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `bfvShamirScheme` with honest
participant `h ∈ P.S \ C`: for any `q_D`-decryption-query adversary `A`, `indCPADAdvantage` is
bounded by `indCPADSimAdvantage` plus
`2 * q_D * (d * |lagrangeQuot n P.S h| * P.maxErrBd / (2 * P.smudgeBd + 1))`. This is a
statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_bfvShamirScheme_le {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S) (hhC : h ∉ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirBFVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBFVPublicKey d q P.ksLen C) ShamirBFVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bfvShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (bfvShamirScheme P C secretLaw errorIntLaw) (bfvShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * (lagrangeQuot n P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let Inv : ShamirBFVPublicKey d q P.ksLen C →
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))) →
      Bool → INDCPADState (Option (ShamirBFVMsg P)) (Option (ℕ × Ciphertext d q)) → Prop :=
    fun pk sk b st => ValidShamirBFVKeys P pk sk.1 ∧
      ∀ entry ∈ st.entries,
        ValidShamirBFVPair P sk.1 (if b then entry.msg1 else entry.msg0) entry.ct
  refine indCPADAdvantage_le_sim_add_two_mul _ (bfvShamirIdealDec P C) Inv _ ?_ A hq
  refine ⟨fun _ kp hkp => ?_, fun b kp _ st m₀ m₁ ct hst hct => ?_,
    fun b kp _ st op idxs es hst hmap => ?_, fun b kp _ st idx entry hst hidx heq => ?_⟩
  · dsimp only [bfvShamirScheme] at hkp
    supp_cases hkp with ⟨s, hs_mem, r, crsA, e_rlk, he_mem, rfl⟩
    exact ⟨⟨hs s hs_mem, e_rlk, isKSK_kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA e_rlk,
      fun j => hksk _ ((PMF.mem_support_iid_iff _ _).mp he_mem j)⟩, fun _ hm => by simp at hm⟩
  · refine ⟨hst.1, fun entry hmem => (List.mem_append.mp hmem).elim (hst.2 entry) fun hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    match h0 : (if b then m₁ else m₀) with
    | none =>
      rw [h0] at hct
      exact (PMF.mem_support_pure_iff _ _).mp hct ▸ trivial
    | some x =>
      rw [h0] at hct
      dsimp only [bfvShamirScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      exact ⟨rfl, e, BFV.phase_encrypt t _ a e x.msg, fun l =>
        (hfresh e he l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
  · refine ⟨hst.1, fun entry hmem => (List.mem_append.mp hmem).elim (hst.2 entry) fun hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    dsimp only [bfvShamirScheme]
    rw [show (if b then shamirBFVEvalPlain P op (es.map INDCPADEntry.msg1)
        else shamirBFVEvalPlain P op (es.map INDCPADEntry.msg0)) =
        shamirBFVEvalPlain P op (es.map fun e => if b then e.msg1 else e.msg0) by
          cases b <;> rfl]
    exact validShamirBFVPair_eval P hst.1 op _ _ (List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he => by
        obtain ⟨_, _, hgi⟩ := (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem he
        exact hst.2 e (List.mem_of_getElem? hgi))))
  · have hvp := hst.2 entry (List.mem_of_getElem? hidx)
    rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]] at hvp
    match hm : entry.msg0, hc : entry.ct with
    | none, none => exact (CloseTo.refl _).mono zero_le
    | some _, none | none, some _ => exact (hm ▸ hc ▸ hvp).elim
    | some x, some (eb, lct) =>
      obtain ⟨_, v, hph, hv⟩ := hm ▸ hc ▸ hvp
      refine ((bfvShamirScheme_dec_exact_and_closeTo_ideal P C secretLaw errorIntLaw kp.pk kp.sk
        x eb lct v hph hv).2 h hhS hhC).mono (ENNReal.coe_le_coe.mpr
          (div_le_div_of_nonneg_right ?_ zero_le))
      exact_mod_cast Nat.mul_le_mul_left _ (of_decide_eq_true x.admissible).2.1

/-- Pivot-free `(n!) ^ 2` corollary of `indCPADAdvantage_bfvShamirScheme_le` whenever `¬ P.S ⊆ C`.
-/
theorem indCPADAdvantage_bfvShamirScheme_le_factorial_sq {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n)) (hSC : ¬ P.S ⊆ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirBFVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBFVPublicKey d q P.ksLen C) ShamirBFVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bfvShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (bfvShamirScheme P C secretLaw errorIntLaw) (bfvShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * Nat.factorial n ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  refine (indCPADAdvantage_bfvShamirScheme_le P C h hhS hhC secretLaw errorIntLaw hs hfresh hksk
    A hq).trans (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right ?_ zero_le) _) _)
  have hq_le : (lagrangeQuot n P.S h).natAbs ≤ Nat.factorial n ^ 2 := by
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact_mod_cast abs_lagrangeQuot_le n P.S h
  exact_mod_cast Nat.mul_le_mul_right P.maxErrBd (Nat.mul_le_mul_left d hq_le)

/-! ### 4. Qualified-Coalition Threshold-Necessity Bound -/

/-- `0`-decryption-query distinguisher for a qualified corrupt coalition `C`: reconstructs `n! • s`
from the exposed shares, queries `Enc(x₀, x₁)`, computes `((n!)⁻¹ : ZMod t) • BFV.decrypt t 0`
on the `n!`-scaled phase, and checks equality with `x₁.msg`. -/
@[expose] def bfvShamirQualifiedDistinguisher {d t q k n : ℕ} (P : ShamirBFVParams d t q k n)
    (C : Finset (Fin n)) (x₀ x₁ : ShamirBFVMsg P) :
    INDCPADAdversary (Option (ShamirBFVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBFVPublicKey d q P.ksLen C) ShamirBFVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  fun pk => do
    let ct ← ProbOracleComp.query (INDCPADQuery.enc (some x₀) (some x₁))
    return match ct with
      | some (_, c) =>
          let ph := (Nat.factorial n : ZMod q) • c.body - c.mask *
            ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) • pk.corruptShares i
          let m := (((ZMod.unitOfCoprime (Nat.factorial n) P.hcop)⁻¹ : (ZMod t)ˣ) : ZMod t) •
            BFV.decrypt t 0 ⟨0, ph⟩
          decide (m = x₁.msg)
      | none => false

/-- `bfvShamirQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bfvShamirQualifiedDistinguisher {d t q k n : ℕ}
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n)) (x₀ x₁ : ShamirBFVMsg P) :
    DecQueryBounded (bfvShamirQualifiedDistinguisher P C x₀ x₁) 0 := fun _ => by
  unfold bfvShamirQualifiedDistinguisher
  simpa only [decQueryCost_enc, add_zero] using
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Qualified-coalition threshold-necessity bound: when `k + 1 ≤ C.card` and `x₀.msg ≠ x₁.msg`,
the `0`-decryption-query distinguisher `bfvShamirQualifiedDistinguisher` wins `IND-CPA^D` against
`bfvShamirScheme` with exact advantage `1`, for arbitrary `secretLaw` and uniform masks. -/
theorem indCPADAdvantage_bfvShamir_qualified_eq_one {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBFVParams d t q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : ShamirBFVMsg P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bfvShamirScheme P C secretLaw errorIntLaw)
      (bfvShamirQualifiedDistinguisher P C x₀ x₁) = 1 := by
  have : NeZero t := ⟨P.ht.ne'⟩
  have hreal (b : Bool) :
      indCPADRealGame (bfvShamirScheme P C secretLaw errorIntLaw) b
        (bfvShamirQualifiedDistinguisher P C x₀ x₁) = PMF.pure b := by
    let x := if b then x₁ else x₀
    have hsome : (if b then some x₁ else some x₀) = some x := by cases b <;> rfl
    unfold indCPADRealGame bfvShamirQualifiedDistinguisher
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, bfvShamirScheme, hsome, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun e he => congrArg PMF.pure ?_).trans
      (PMF.bind_const _ _)
    have hrec : ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) •
        shamirShare P.hkn P.hnq r (castPoly s) i.val = (Nat.factorial n : ZMod q) • castPoly s :=
      (Finset.sum_coe_sort C fun i => (ThresholdRSA.lagrangeInt n C i : ZMod q) •
        shamirShare P.hkn P.hnq r (castPoly s) i).trans
        (sum_lagrangeInt_smul_shamirShare P.hkn P.hnq r (castPoly s) C hC)
    have hfac : Nat.factorial n ≤ Nat.factorial n ^ 2 := Nat.le_self_pow two_ne_zero _
    have hdec : BFV.decrypt t 0 ⟨0, (Nat.factorial n : ZMod q) •
        (BFV.encrypt t (castPoly s) a e x.msg).body -
        (BFV.encrypt t (castPoly s) a e x.msg).mask *
          ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) •
            shamirShare P.hkn P.hnq r (castPoly s) i.val⟩ =
        castPoly (q := t) ((Nat.factorial n : ℤ) • BFV.plainLift x.msg) := by
      refine BFV.decrypt_correct_int 0 _ ((Nat.factorial n : ℤ) • BFV.plainLift x.msg)
        ((Nat.factorial n : ℤ) • e) ?_ fun l => ?_
      · rw [Ciphertext.phase, mul_zero, sub_zero, hrec, mul_smul_comm, ← smul_sub,
          ← Ciphertext.phase, BFV.phase_encrypt, ← BGV.castPoly_smul_nat, smul_add]
        dsimp only
        rw [smul_comm (Nat.factorial n : ℤ) (BFV.delta q t : ℤ)]
      · have hsm (p : Negacyclic ℤ d) (B : ℕ) (hp : ∀ l, |p.coeffs l| ≤ B) :
            |((Nat.factorial n : ℤ) • p).coeffs l| ≤ (Nat.factorial n : ℤ) * B := by
          rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast]
          exact mul_le_mul_of_nonneg_left (hp l) (Int.natCast_nonneg _)
        have hm_l := hsm _ _ (BFV.abs_plainLift_le x.msg)
        have hv_l := hsm _ _ (hfresh e he)
        have hx := of_decide_eq_true x.admissible
        have h1 := Nat.mul_le_mul_left t ((Nat.mul_le_mul hfac hx.1).trans
          (Nat.le_add_right _ (P.S.card * Nat.factorial n ^ 2 * P.smudgeBd)))
        have h2 := Nat.mul_le_mul_left (q % t) (Nat.mul_le_mul_right (t - 1) hfac)
        have hq' : (2 : ℤ) * ((t : ℤ) * ((Nat.factorial n : ℤ) * P.freshErrBd) +
            ((q % t : ℕ) : ℤ) * ((Nat.factorial n : ℤ) * (t - 1 : ℕ))) < (q : ℤ) := by
          exact_mod_cast Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)) hx.2.2
        nlinarith [Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
    rw [hdec, map_zsmul, BFV.castPoly_plainLift, ← Int.cast_smul_eq_zsmul (ZMod t),
      Int.cast_natCast, smul_smul]
    change decide (((ZMod.unitOfCoprime (Nat.factorial n) P.hcop)⁻¹ *
      ZMod.unitOfCoprime (Nat.factorial n) P.hcop : (ZMod t)ˣ).val • x.msg = x₁.msg) = b
    rw [inv_mul_cancel, Units.val_one, one_smul]
    cases b <;> simp [x, hne]
  rw [indCPADAdvantage, hreal false, hreal true]
  simp [Game.advantage, Game.succProbability]

/-! ### 5. Concrete Non-Degenerate Witnesses -/

private theorem witShamirBFVPrime : Nat.Prime 2013265921 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩,
      ⟨2013265921, 31, 3 :: 5 :: List.replicate 27 2⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

private instance : Fact (Nat.Prime 2013265921) := ⟨witShamirBFVPrime⟩

private def witShamirBFVParams : ShamirBFVParams 2 5 2013265921 1 3 where
  ht := by norm_num
  hkn := by norm_num
  hnq := by norm_num
  hcop := by norm_num [Nat.factorial]
  b := 8
  ksLen := 4
  q_le_gadget := by norm_num
  S := {0, 1}
  hS := by decide
  secretBd := 1
  kskBd := 1
  freshErrBd := 1
  maxErrBd := 2500
  smudgeBd := 1000000

private def witShamirBFVMsg1 : ShamirBFVMsg witShamirBFVParams :=
  ⟨1, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [shamirBFVAdmissible, witShamirBFVParams, Nat.factorial]⟩
private def witShamirBFVMsg2 : ShamirBFVMsg witShamirBFVParams :=
  ⟨1, Negacyclic.ofCoeffs ![2, 1],
    by norm_num [shamirBFVAdmissible, witShamirBFVParams, Nat.factorial]⟩

-- Two-of-three Shamir threshold BFV (`k = 1, n = 3, d = 2, t = 5, q = 15 * 2 ^ 27 + 1, S = {0, 1}`,
-- `C = {0}`, `b = 8, ksLen = 4, maxErrBd = 2500, smudgeBd = 1000000`): verifies `mul` (`2147`),
-- `neg` (`2`), exact `shamirBfvDecrypt` recovery on `mul`, pivot-free `1`-query slack `< 1 / 5`,
-- rejection above `maxErrBd`, and exact `Adv = 1` for qualified coalition `C = {0, 1}`.
private example (secretLaw : PMF (Negacyclic ℤ 2))
    (A : INDCPADAdversary (Option (ShamirBFVMsg witShamirBFVParams))
      (Option (ℕ × Ciphertext 2 2013265921)) (ShamirBFVPublicKey 2 2013265921 4 {0}) ShamirBFVOp
      (Option (Negacyclic (ZMod 2013265921) 2 ×
        ((i : ↥(({0} : Finset (Fin 3)) ∩ witShamirBFVParams.S)) → Negacyclic ℤ 2))))
    (hA : DecQueryBounded A 1) :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let r : Fin 2 → Shamir.Randomness
        (Shamir.zmodShamirParams witShamirBFVParams.hkn witShamirBFVParams.hnq) := fun _ _ => 7
    let a : Negacyclic (ZMod 2013265921) 2 := Negacyclic.ofCoeffs ![3, 5]
    let crsA : Fin 4 → Negacyclic (ZMod 2013265921) 2 :=
      fun j => Negacyclic.ofCoeffs ![j.val + 1, 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let pk : ShamirBFVPublicKey 2 2013265921 4 {0} :=
      ⟨fun i => shamirShare witShamirBFVParams.hkn witShamirBFVParams.hnq r (castPoly s) i.val,
        kskEncrypt 8 (castPoly s) (castPoly s ^ 2) crsA fun _ => e⟩
    let c₁ := BFV.encrypt 5 (castPoly s) a e witShamirBFVMsg1.msg
    let c₂ := BFV.encrypt 5 (castPoly s) a e witShamirBFVMsg2.msg
    let law := polyUniformPMF 2 1
    shamirBFVStep witShamirBFVParams .mul [1, 1] = some 2147 ∧
    shamirBFVStep witShamirBFVParams .neg [1] = some 2 ∧
    shamirBFVStep witShamirBFVParams .add [2000, 2000] = none ∧
    (∃ xm bm ctm,
      shamirBFVEvalPlain witShamirBFVParams .mul [some witShamirBFVMsg1, some witShamirBFVMsg2] =
        some xm ∧
      shamirBFVEvalCt witShamirBFVParams pk .mul [some (1, c₁), some (1, c₂)] = some (bm, ctm) ∧
      ∀ out ∈ ((bfvShamirScheme witShamirBFVParams {0} secretLaw law).dec (s, r)
          (some (bm, ctm))).support,
        ∃ comb coins, out = some (comb, coins) ∧
          (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (witShamirBFVParams.hcop.pow_left 2))⁻¹ :
            (ZMod 5)ˣ) : ZMod 5) • BFV.decrypt 5 0 ⟨0, comb⟩ =
            witShamirBFVMsg1.msg * witShamirBFVMsg2.msg) ∧
    indCPADAdvantage (bfvShamirScheme witShamirBFVParams {0} law law) A ≤
      indCPADSimAdvantage (bfvShamirScheme witShamirBFVParams {0} law law)
        (bfvShamirIdealDec witShamirBFVParams {0}) A +
      2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirBFVParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * witShamirBFVParams.smudgeBd + 1 : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirBFVParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * witShamirBFVParams.smudgeBd + 1 : ℝ≥0)) < 1 / 5 ∧
    indCPADAdvantage (bfvShamirScheme witShamirBFVParams {0, 1} secretLaw law)
      (bfvShamirQualifiedDistinguisher witShamirBFVParams {0, 1}
        witShamirBFVMsg1 witShamirBFVMsg2) = 1 := by
  intro s r a crsA e pk c₁ c₂ law
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hpk : ValidShamirBFVKeys witShamirBFVParams pk s :=
    ⟨fun l => by fin_cases l <;> decide,
     fun _ => e, isKSK_kskEncrypt 8 (castPoly s) (castPoly s ^ 2) crsA _, fun _ => he⟩
  have h1 : ∃ v, BFV.PhaseRel 5 (castPoly s) c₁ (BFV.plainLift witShamirBFVMsg1.msg) v ∧
      ∀ i, |v.coeffs i| ≤ (1 : ℤ) := ⟨e, BFV.phase_encrypt 5 _ a e _, he⟩
  have h2 : ∃ v, BFV.PhaseRel 5 (castPoly s) c₂ (BFV.plainLift witShamirBFVMsg2.msg) v ∧
      ∀ i, |v.coeffs i| ≤ (1 : ℤ) := ⟨e, BFV.phase_encrypt 5 _ a e _, he⟩
  clear_value s r a crsA e pk c₁ c₂
  have hmul : shamirBFVStep witShamirBFVParams .mul [1, 1] = some 2147 := by
    rw [shamirBFVStep, shamirBFVRawStep, Option.filter_eq_some_iff]
    refine ⟨congrArg some ?_, by norm_num [shamirBFVAdmissible, witShamirBFVParams, Nat.factorial]⟩
    dsimp only [BFV.mulNoise, BFV.tensorNoiseBound, BFV.scaledProdNoiseBound, witShamirBFVParams]
    norm_num [Nat.factorial]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hneg : shamirBFVStep witShamirBFVParams .neg [1] = some 2 := by
    norm_num [shamirBFVStep, shamirBFVRawStep, shamirBFVAdmissible, witShamirBFVParams,
      Nat.factorial]
  have hrej : shamirBFVStep witShamirBFVParams .add [2000, 2000] = none := by
    norm_num [shamirBFVStep, shamirBFVRawStep, shamirBFVAdmissible, witShamirBFVParams,
      Nat.factorial]
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hms : shamirBFVEvalPlain witShamirBFVParams .mul
      [some witShamirBFVMsg1, some witShamirBFVMsg2] =
      some ⟨2147, witShamirBFVMsg1.msg * witShamirBFVMsg2.msg,
        (Option.filter_eq_some_iff.mp hmul).2⟩ := by
    dsimp only [shamirBFVEvalPlain]
    split
    · next b hs =>
      cases Option.some.inj (hmul.symm.trans hs)
      rfl
    · next hs => exact absurd (hmul.symm.trans hs) (Option.some_ne_none _)
  have hct : shamirBFVEvalCt witShamirBFVParams pk .mul [some (1, c₁), some (1, c₂)] =
      some (2147, RLWE.materializeCiphertext (BFV.mul 5 8 4 pk.rlk c₁ c₂)) := by
    dsimp only [shamirBFVEvalCt]
    rw [hmul]
    rfl
  have hnb : BFV.mulNoise 2 5 2013265921 8 4 1 1 1 1 = 2147 :=
    Option.some.inj (Option.filter_eq_some_iff.mp hmul).1
  obtain ⟨e_rlk, hrlk, he_rlk⟩ := hpk.2
  obtain ⟨v, hph, hv⟩ := BFV.mul_phaseRel_le 8 4 1 1 1 1 witShamirBFVParams.q_le_gadget s hpk.1
    pk.rlk e_rlk hrlk he_rlk h1 h2
  rw [hnb] at hv
  refine ⟨hmul, hneg, hrej, ⟨_, 2147, _, hms, hct,
      (bfvShamirScheme_dec_exact_and_closeTo_ideal witShamirBFVParams {0} secretLaw law pk (s, r)
        ⟨2147, witShamirBFVMsg1.msg * witShamirBFVMsg2.msg,
          (Option.filter_eq_some_iff.mp hmul).2⟩
        2147 _ v (by simpa only [RLWE.materializeCiphertext_eq] using hph) hv).1⟩,
    by simpa only [Nat.cast_one] using
      indCPADAdvantage_bfvShamirScheme_le_factorial_sq witShamirBFVParams {0} (by decide)
        law law hlaw hlaw hlaw A hA,
    by norm_num [witShamirBFVParams, Nat.factorial],
    indCPADAdvantage_bfvShamir_qualified_eq_one witShamirBFVParams {0, 1} (by decide)
      secretLaw law hlaw witShamirBFVMsg1 witShamirBFVMsg2 (by decide)⟩

-- Degenerate boundary: `C = ∅`, `q_D = 0`.
private example :
    let law := polyUniformPMF 2 1
    let A : INDCPADAdversary (Option (ShamirBFVMsg witShamirBFVParams))
        (Option (ℕ × Ciphertext 2 2013265921)) (ShamirBFVPublicKey 2 2013265921 4 ∅) ShamirBFVOp
        (Option (Negacyclic (ZMod 2013265921) 2 ×
          ((i : ↥((∅ : Finset (Fin 3)) ∩ witShamirBFVParams.S)) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (bfvShamirScheme witShamirBFVParams ∅ law law) A ≤
      indCPADSimAdvantage (bfvShamirScheme witShamirBFVParams ∅ law law)
        (bfvShamirIdealDec witShamirBFVParams ∅) A + 0 := by
  intro law A
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_bfvShamirScheme_le_factorial_sq witShamirBFVParams ∅ (by decide)
      law law hlaw hlaw hlaw A hq

end Cslib.Crypto.RLWE.ThresholdFHE
