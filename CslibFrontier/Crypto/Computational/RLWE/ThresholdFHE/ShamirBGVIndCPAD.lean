/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Honest-Party Statistical Simulation for Shamir Threshold BGV

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
qualified-coalition threshold-necessity separation for 1-round `(k + 1)`-of-`n` Shamir threshold
leveled BGV over `Negacyclic (ZMod q) d` (prime `q`, `k < n < q`, `Nat.Coprime n! t`), reusing
`lagrangeQuot` and the `n!`-cleared threshold decryption core of
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`, and the LSB BGV encryption,
decryption, and `t`-scaled relinearization primitives of
`CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean`. Background: Shamir secret sharing
[Shamir1979], integer Lagrange denominator clearing [Shoup2000Threshold], threshold FHE decryption
via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012], leveled BGV homomorphic
arithmetic [BrakerskiGentryVaikuntanathan2014], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party `t`-scaled Shamir BGV flooding** (`bgvShamirDecPMF`,
   `bgvShamirIdealDecPMF`, `bgvShamirDecPMF_exact`, `closeTo_bgvShamirDec_ideal`): pairs the
   combined `(n!) ^ 2`-scaled noisy BGV phase with `t`-scaled smudging (`t • e_sm i`) and the
   corrupt participants' smudging coins `(e_sm i)_{i ∈ C ∩ S}`. For any honest participant
   `h ∈ S` with `h ∉ C`, shifting only `e_sm h` by `lagrangeQuot n S h • e` absorbs
   `(n!) ^ 2 • (t • e)` exactly, yielding `CloseTo` distance
   `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` (with zero wrap-around requirement for the
   statistical step), while exact `shamirBgvDecrypt` recovers `m` with probability `1` under the
   Shamir BGV no-wrap budget.
2. **Leveled Shamir BGV `IND-CPA^D` scheme and bounds** (`ShamirBGVParams`, `ShamirBGVPublicKey`,
   `ShamirBGVOp`, `ShamirBGVMsg`, `shamirBGVAdmissible`, `shamirBGVRawStep`, `shamirBGVStep`,
   `shamirBGVEvalPlain`, `shamirBGVEvalCt`, `bgvShamirScheme`, `bgvShamirIdealDec`,
   `ValidShamirBGVKeys`, `ValidShamirBGVPair`, `validShamirBGVPair_eval`,
   `bgvShamirScheme_dec_exact_and_closeTo_ideal`, `indCPADAdvantage_bgvShamirScheme_le`,
   `indCPADAdvantage_bgvShamirScheme_le_factorial_sq`): tracks the `t`-scaled integer error `e` in
   `centerLiftPoly m + t • e` across `add`, `neg`, and relinearized `mulRelin` (with no `q % t`
   wrap term and no `secretBd` requirement).
3. **Qualified-coalition threshold-necessity bound** (`bgvShamirQualifiedDistinguisher`,
   `decQueryBounded_bgvShamirQualifiedDistinguisher`,
   `indCPADAdvantage_bgvShamir_qualified_eq_one`): when `k + 1 ≤ C.card`, the exposed corrupt
   shares reconstruct `n! • s` and recover the exact plaintext of any fresh challenge ciphertext
   `Enc(x₀, x₁)` with `x₀.msg ≠ x₁.msg`, giving exact `IND-CPA^D` advantage `1` with `0`
   decryption queries.

## Scope

* `indCPADAdvantage_bgvShamirScheme_le` and `indCPADAdvantage_bgvShamirScheme_le_factorial_sq`
  are concrete statistical-simulation steps `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBFVIndCPAD.lean`), not end-to-end
  computational `IND-CPA^D` theorems. `enc` exposes `x.errBd` and the `Option` tag in the clear;
  an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to equal
  public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on the
  relinearization key and fresh ciphertexts under the dealer secret given corrupt shares.
* Each decryption query returns `(comb, corrupt smudging coins on C ∩ P.S)` rather than individual
  honest partial decryptions. For transcript-level simulation including honest partials, see
  `multiShamir_closeTo` in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`.
* `shamirBGVAdmissible` uses the coalition-independent
  `P.S.card * n! ^ 2 * t * P.smudgeBd` bound so exact recovery calls `shamirBgvDecrypt_correct`
  directly. `closeTo_bgvShamirDec_ideal` holds without a wrap-around guard because
  `bgvShamirDecPMF` outputs modulo `q`.
* Encryption is symmetric-key under the dealer secret `s`; key generation samples `s ← secretLaw`
  (no `ℓ_∞` bound on `s` is needed without modulus switching), uniform degree-`≤ k` Shamir
  randomness, and a `t`-scaled relinearization key for `s ^ 2 → s`. Static semi-honest
  corruptions only; modulus switching, distributed key generation, active security, and adaptive
  corruptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirIdealDecPMF`: real and plaintext-only flooded Shamir
  threshold BGV decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBGVParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBGVPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBGVOp`, `Cslib.Crypto.RLWE.ThresholdFHE.ShamirBGVMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVEvalCt`: parameters, key view, leveled BGV operations,
  and admissibility-gated evaluation.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirBGVKeys`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirBGVPair`: Shamir threshold BGV `ApproxHEScheme`,
  ideal simulator, and tracked invariants.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirQualifiedDistinguisher`: `0`-decryption-query
  distinguisher witnessing threshold necessity when `k + 1 ≤ C.card`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bgvShamirDec_ideal`: exact `shamirBgvDecrypt` recovery
  and single-honest-party `t`-scaled statistical simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.validShamirBGVPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvShamirScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvShamirScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvShamirScheme_le_factorial_sq`: invariant
  preservation, paired exact decryption and flooding simulation, and adaptive `IND-CPA^D`
  statistical-simulation bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bgvShamirQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvShamir_qualified_eq_one`: exact
  qualified-coalition `IND-CPA^D` advantage `1` with `0` decryption queries.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Single-Honest-Party `t`-Scaled Shamir BGV Flooding -/

/-- Real flooded `(k + 1)`-of-`n` Shamir threshold BGV decryption: draws independent uniform
smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`, combines `S` via
`shamirCombine` of `shamirPartial n (t : ℤ)`, and outputs the combined noisy phase modulo `q`
paired with the corrupt participants' coins `(e_sm i)_{i ∈ C ∩ S}`. -/
@[expose] noncomputable def bgvShamirDecPMF (t : ℕ) {d q n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (shamirCombine S ct fun i => shamirPartial n (t : ℤ) ct (shares i) (e_sm i),
      fun i => e_sm i.val)

/-- Ideal plaintext-only flooded Shamir threshold BGV decryption: outputs
`castPoly ((n!) ^ 2 • centerLiftPoly m - t • ∑ i ∈ S, lagrangeInt n S i • e_sm i)` paired with
`(e_sm i)_{i ∈ C ∩ S}`, independent of the shares and ciphertext error. -/
@[expose] noncomputable def bgvShamirIdealDecPMF (t q : ℕ) {d n : ℕ} (S C : Finset (Fin n))
    (B_sm : ℕ) (m : Negacyclic (ZMod t) d) :
    PMF (Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (castPoly (((Nat.factorial n ^ 2 : ℕ) : ℤ) • centerLiftPoly m -
        (t : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i),
      fun i => e_sm i.val)

/-- Exact threshold BGV plaintext recovery for every output supported by `bgvShamirDecPMF`:
applying `((n!) ^ 2)⁻¹ • BGV.decrypt t 0 ⟨0, comb⟩` recovers `m` with probability `1` under the
Shamir BGV no-wrap budget. -/
theorem bgvShamirDecPMF_exact {d t q k n B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    {comb : Negacyclic (ZMod q) d} {coins : (i : ↥(C ∩ S)) → Negacyclic ℤ d}
    (hy : (comb, coins) ∈ (bgvShamirDecPMF t S C B_sm (shamirShare hkn hnq r s) ct).support) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BGV.decrypt t 0 ⟨0, comb⟩ = m := by
  supp_cases hy [bgvShamirDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  rw [← hcomb]
  exact shamirBgvDecrypt_correct hkn hnq hcop r s S hS ct (centerLiftPoly m + (t : ℤ) • e) m e_sm
    hphase (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m he)
    (fun i _ l => (mem_support_polyUniformPMF d B_sm (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i) l) hq

/-- Single-honest-party `t`-scaled Shamir BGV flooding: for any honest participant `h ∈ S` with
`h ∉ C`, shifting only `e_sm h` by `lagrangeQuot n S h • e` absorbs `(n!) ^ 2 • (t • e)` exactly
while leaving all other coins (including corrupt coins on `C ∩ S`) unchanged, yielding `CloseTo`
distance `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` with no wrap-around guard. -/
theorem closeTo_bgvShamirDec_ideal {d t q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (h : Fin n) (hhS : h ∈ S) (hhC : h ∉ C)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)) :
    CloseTo (bgvShamirDecPMF t S C B_sm (shamirShare hkn hnq r s) ct)
      (bgvShamirIdealDecPMF t q S C B_sm m)
      ((((d * (lagrangeQuot n S h).natAbs * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) :=
  closeTo_shamirFlood_of_eq S C h hhS hhC (t : ℤ) (centerLiftPoly m) e he
    (fun e_sm => shamirCombine S ct fun i => shamirPartial n (t : ℤ) ct
      (shamirShare hkn hnq r s i) (e_sm i))
    castPoly fun e_sm _ => by
      rw [shamirCombine_scaled_eq (t : ℤ) hkn hnq r s S hS ct e_sm, hphase,
        ← BGV.castPoly_smul_nat, ← map_sub]

/-! ### 2. Leveled Shamir Threshold BGV Scheme -/

/-- Public parameters of the leveled `(k + 1)`-of-`n` Shamir threshold BGV scheme over
`Negacyclic (ZMod q) d` with plaintext modulus `t`. -/
structure ShamirBGVParams (d t q k n : ℕ) where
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
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius. -/
  smudgeBd : ℕ

/-- Public key view exposed to corrupt coalition `C`: corrupt Shamir shares and the `t`-scaled
relinearization key for `s ^ 2 → s`. -/
structure ShamirBGVPublicKey (d q ksLen : ℕ) {n : ℕ} (C : Finset (Fin n)) where
  /-- Secret shares of the corrupt coalition `C`. -/
  corruptShares : (i : C) → Negacyclic (ZMod q) d
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen

/-- Homomorphic operations supported by `bgvShamirScheme`. -/
inductive ShamirBGVOp : Type
  /-- Homomorphic addition of two BGV ciphertexts. -/
  | add
  /-- Homomorphic negation of a BGV ciphertext. -/
  | neg
  /-- Relinearized BGV multiplication (`mulRelin`). -/
  | mul

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the Shamir BGV
combined no-wrap guard required by `shamirBgvDecrypt_correct`. -/
@[expose] def shamirBGVAdmissible {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (Nat.factorial n ^ 2 * (t / 2 + t * errBd) +
      P.S.card * Nat.factorial n ^ 2 * t * P.smudgeBd) < q)

/-- BGV plaintext message tagged with an admissible tracked `ℓ_∞` error budget on `e` in
`centerLiftPoly m + t • e`. -/
structure ShamirBGVMsg {d t q k n : ℕ} (P : ShamirBGVParams d t q k n) where
  /-- Public tracked `ℓ_∞` error budget on the `t`-scaled error polynomial `e`. -/
  errBd : ℕ
  /-- Underlying BGV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and combined Shamir BGV no-wrap admissibility guard. -/
  admissible : shamirBGVAdmissible P errBd = true

instance {d t q k n : ℕ} {P : ShamirBGVParams d t q k n} : DecidableEq (ShamirBGVMsg P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨ea, ma, _⟩ := a
    obtain ⟨eb, mb, _⟩ := b
    simp only [ShamirBGVMsg.mk.injEq]

/-- Raw `t`-scaled error-budget transition before admissibility gating (`+ 1` carry on `add` and
`neg`, and centered-product quotient plus cross and relinearization terms on `mul`). -/
@[expose] def shamirBGVRawStep {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (op : ShamirBGVOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + 1)
  | .neg, [b₁] => some (b₁ + 1)
  | .mul, [b₁, b₂] =>
      some ((d * (t / 2) + 1) / 2 + d * (t / 2) * (b₁ + b₂) + t * d * b₁ * b₂ +
        P.ksLen * d * (2 ^ P.b - 1) * P.kskBd)
  | _, _ => none

/-- Admissibility-gated error-budget transition for `ShamirBGVOp`. -/
@[expose] def shamirBGVStep {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (op : ShamirBGVOp) (inputs : List ℕ) : Option ℕ :=
  (shamirBGVRawStep P op inputs).filter (shamirBGVAdmissible P)

/-- Plaintext semantics of `ShamirBGVOp` on `Option`-wrapped admissible messages. -/
@[expose] def shamirBGVEvalPlain {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (op : ShamirBGVOp) (inputs : List (Option (ShamirBGVMsg P))) : Option (ShamirBGVMsg P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : shamirBGVStep P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : shamirBGVStep P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : shamirBGVStep P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the same `shamirBGVStep` gate as
`shamirBGVEvalPlain` and materializing every output ciphertext. -/
@[expose] def shamirBGVEvalCt {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBGVParams d t q k n) (pk : ShamirBGVPublicKey d q P.ksLen C)
    (op : ShamirBGVOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (shamirBGVStep P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .neg, [some (b₁, c₁)] =>
      (shamirBGVStep P .neg [b₁]).map fun b => (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (shamirBGVStep P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (mulRelin P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Budget-gated `(k + 1)`-of-`n` Shamir threshold BGV `ApproxHEScheme` for corrupt coalition `C`.
-/
@[expose] noncomputable def bgvShamirScheme {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ShamirBGVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBGVPublicKey d q P.ksLen C)
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
      ShamirBGVOp (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) where
  keyGen := secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).bind fun r =>
      (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA =>
        (PMF.iid errorIntLaw P.ksLen).map fun e_rlk =>
          ⟨⟨fun i => shamirShare P.hkn P.hnq r (castPoly s) i.val,
            kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA fun j => (t : ℤ) • e_rlk j⟩, (s, r)⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some x => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorIntLaw.map fun e => some (x.errBd, BGV.encrypt t (castPoly sk.1) a e x.msg)
  evalPlain := shamirBGVEvalPlain P
  evalCt := shamirBGVEvalCt P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (bgvShamirDecPMF t P.S C P.smudgeBd
          (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1)) lct).map some

/-- Plaintext-only ideal decryption simulator for `bgvShamirScheme`. -/
@[expose] noncomputable def bgvShamirIdealDec {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (C : Finset (Fin n)) (_pk : ShamirBGVPublicKey d q P.ksLen C) (msg : Option (ShamirBGVMsg P)) :
    PMF (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (bgvShamirIdealDecPMF t q P.S C P.smudgeBd x.msg).map some

/-- Well-formedness and `ℓ_∞` error-bound invariant for `pk.rlk` (no bound on `s` required). -/
@[expose] def ValidShamirBGVKeys {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBGVParams d t q k n) (pk : ShamirBGVPublicKey d q P.ksLen C) (s : Negacyclic ℤ d) :
    Prop :=
  ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
    IsKSK P.b (castPoly s) (castPoly s ^ 2) pk.rlk (fun j => (t : ℤ) • e_rlk j) ∧
    ∀ j l, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)

/-- Tracked `t`-scaled phase-error invariant pairing an optional admissible BGV message with an
optional budget-tagged ciphertext under the dealer secret `s`. -/
@[expose] def ValidShamirBGVPair {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (s : Negacyclic ℤ d) (msg : Option (ShamirBGVMsg P)) (ct : Option (ℕ × Ciphertext d q)) :
    Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ e : Negacyclic ℤ d,
        lct.phase (castPoly s) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem bgvNeg_err_le {d t q B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d) (hph : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ l, |e.coeffs l| ≤ (B : ℤ)) :
    ∃ e' : Negacyclic ℤ d,
      ((-1 : ZMod q) • ct).phase s = castPoly (centerLiftPoly (-m) + (t : ℤ) • e') ∧
      ∀ l, |e'.coeffs l| ≤ (B + 1 : ℕ) := by
  obtain ⟨w, hw, hwb⟩ := bgv_exists_scaled_err (-centerLiftPoly m) (-m)
    (by rw [map_neg, castPoly_centerLiftPoly]) (B_out := t / 2)
    (fun l => by simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using
      abs_centerLiftPoly_le m l)
  refine ⟨-e + w, by
    rw [Ciphertext.phase_smul, hph, neg_one_smul, ← map_neg, neg_add, hw, smul_add, ← smul_neg]
    exact congrArg castPoly (by abel), fun l => ?_⟩
  have hw1 : |w.coeffs l| ≤ 1 := (hwb l).trans
    (by exact_mod_cast Nat.div_le_of_le_mul (by omega : t / 2 + t / 2 ≤ t * 1))
  simpa only [Negacyclic.coeffs_add, Negacyclic.coeffs_neg, Pi.add_apply, Pi.neg_apply,
    Nat.cast_add, Nat.cast_one] using
    (abs_add_le _ _).trans (add_le_add (by simpa only [abs_neg] using he l) hw1)

private theorem bgvAdd_err_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (c₁ c₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d)
    (e₁ e₂ : Negacyclic ℤ d)
    (hp₁ : c₁.phase s = castPoly (centerLiftPoly m₁ + (t : ℤ) • e₁))
    (hp₂ : c₂.phase s = castPoly (centerLiftPoly m₂ + (t : ℤ) • e₂))
    (he₁ : ∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) (he₂ : ∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) :
    ∃ e' : Negacyclic ℤ d,
      (c₁ + c₂).phase s = castPoly (centerLiftPoly (m₁ + m₂) + (t : ℤ) • e') ∧
      ∀ l, |e'.coeffs l| ≤ (B₁ + B₂ + 1 : ℕ) := by
  obtain ⟨w, hw, hwb⟩ := bgv_exists_scaled_err (centerLiftPoly m₁ + centerLiftPoly m₂) (m₁ + m₂)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_centerLiftPoly]) (B_out := 2 * (t / 2))
    fun l => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat, two_mul,
        Nat.cast_add] using (abs_add_le _ _).trans
          (add_le_add (abs_centerLiftPoly_le m₁ l) (abs_centerLiftPoly_le m₂ l))
  refine ⟨e₁ + e₂ + w, by
    rw [Ciphertext.phase_add, hp₁, hp₂, ← map_add, smul_add, smul_add, show centerLiftPoly m₁ +
      (t : ℤ) • e₁ + (centerLiftPoly m₂ + (t : ℤ) • e₂) =
      (centerLiftPoly m₁ + centerLiftPoly m₂) + ((t : ℤ) • e₁ + (t : ℤ) • e₂) by abel, hw]
    exact congrArg castPoly (by abel), fun l => ?_⟩
  have hw1 : |w.coeffs l| ≤ 1 := (hwb l).trans (by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (show 2 * (t / 2) + t / 2 < t * 2 by
      have := NeZero.pos t
      omega)))
  simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_one] using
    (abs_add_le ((e₁ + e₂).coeffs l) (w.coeffs l)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (he₁ l) (he₂ l))) hw1)

private theorem bgvMul_err_le {d t q b ℓ B_ksk B₁ B₂ : ℕ} [NeZero q] [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (herlk : ∀ j l, |(e_rlk j).coeffs l| ≤ (B_ksk : ℤ))
    (c₁ c₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (e₁ e₂ : Negacyclic ℤ d)
    (hp₁ : c₁.phase s = castPoly (centerLiftPoly m₁ + (t : ℤ) • e₁))
    (hp₂ : c₂.phase s = castPoly (centerLiftPoly m₂ + (t : ℤ) • e₂))
    (he₁ : ∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) (he₂ : ∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) :
    ∃ e' : Negacyclic ℤ d,
      (mulRelin b ℓ rlk c₁ c₂).phase s = castPoly (centerLiftPoly (m₁ * m₂) + (t : ℤ) • e') ∧
      ∀ l, |e'.coeffs l| ≤ ((d * (t / 2) + 1) / 2 + d * (t / 2) * (B₁ + B₂) +
        t * d * B₁ * B₂ + ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hph, _, _⟩ := BGV.mulRelin_phase_and_ksNoise_le b ℓ B_ksk hq s rlk e_rlk hrlk herlk
    c₁ c₂ (centerLiftPoly m₁ + (t : ℤ) • e₁) (centerLiftPoly m₂ + (t : ℤ) • e₂) m₁ m₂ hp₁ hp₂
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
  obtain ⟨w, hw, hwb⟩ := bgv_exists_scaled_err (centerLiftPoly m₁ * centerLiftPoly m₂) (m₁ * m₂)
    (by rw [map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly])
    (B_out := d * (t / 2) * (t / 2)) fun l => by
      simpa only [Nat.cast_mul, mul_assoc] using
        Negacyclic.abs_mul_coeffs_le (abs_centerLiftPoly_le m₁) (abs_centerLiftPoly_le m₂) l
  refine ⟨w + centerLiftPoly m₁ * e₂ + centerLiftPoly m₂ * e₁ + (t : ℤ) • (e₁ * e₂) +
      polyDecomp b ℓ (c₁.mask * c₂.mask) ⬝ᵥ e_rlk, by
    rw [hph]
    refine congrArg castPoly ?_
    simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hw,
      mul_comm e₁ (centerLiftPoly m₂)]
    abel_nf, fun l => ?_⟩
  have hq_nat : (d * (t / 2) * (t / 2) + t / 2) / t ≤ (d * (t / 2) + 1) / 2 := by
    refine Nat.le_div_iff_mul_le (by decide) |>.mpr (Nat.le_of_mul_le_mul_left ?_ (NeZero.pos t))
    have hmul := Nat.mul_le_mul_left (d * (t / 2) + 1) (show 2 * (t / 2) ≤ t by omega)
    nlinarith [Nat.div_mul_le_self (d * (t / 2) * (t / 2) + t / 2) t]
  have hw_bd := (hwb l).trans (Nat.cast_le.mpr hq_nat)
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hw_bd
      (Negacyclic.abs_mul_coeffs_le (abs_centerLiftPoly_le m₁) he₂ l)))
      (Negacyclic.abs_mul_coeffs_le (abs_centerLiftPoly_le m₂) he₁ l)))
    (BGV.abs_natSmul_coeffs_le (t := t) (Negacyclic.abs_mul_coeffs_le he₁ he₂) l)))
    (abs_dotProduct_le (abs_polyDecomp_le b ℓ (c₁.mask * c₂.mask)) herlk l))
  simp only [Negacyclic.coeffs_add, Pi.add_apply] at hsum ⊢
  exact hsum.trans_eq (by push_cast; ring)

/-! ### 3. Preservation, Exact Decryption, Simulation, and Threshold Sharpness -/

/-- Preservation of `ValidShamirBGVPair` across all operations in `ShamirBGVOp`. -/
theorem validShamirBGVPair_eval {d t q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirBGVParams d t q k n) {pk : ShamirBGVPublicKey d q P.ksLen C} {s : Negacyclic ℤ d}
    (hpk : ValidShamirBGVKeys P pk s) (op : ShamirBGVOp)
    (ms : List (Option (ShamirBGVMsg P))) (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidShamirBGVPair P s) ms cts) :
    ValidShamirBGVPair P s (shamirBGVEvalPlain P op ms) (shamirBGVEvalCt P pk op cts) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) (lt_trans P.hkn P.hnq))⟩
  have hstep : ∀ {b₀ m c op' bs}, shamirBGVRawStep P op' bs = some b₀ →
      (∃ e, c.phase (castPoly s) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
        ∀ l, |e.coeffs l| ≤ (b₀ : ℤ)) →
      ValidShamirBGVPair P s (match h : shamirBGVStep P op' bs with
        | some b => some ⟨b, m, (Option.filter_eq_some_iff.mp h).2⟩ | none => none)
        ((shamirBGVStep P op' bs).map fun b => (b, RLWE.materializeCiphertext c)) := by
    intro b₀ m c op' bs hraw he
    split
    next b hf =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp (by rwa [shamirBGVStep, hraw] at hf)).1
      simpa only [hf, Option.map_some, ValidShamirBGVPair, RLWE.materializeCiphertext_eq,
        true_and] using he
    next hf => simp only [hf, Option.map_none, ValidShamirBGVPair]
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    match a, b, h1 with
    | some x, some (_, c₁), ⟨rfl, e₁, hp₁, he₁⟩ =>
      cases op <;> first | trivial | exact hstep rfl (bgvNeg_err_le _ c₁ x.msg e₁ hp₁ he₁)
    | none, none, _ => cases op <;> trivial
    | some _, none, h1 | none, some _, h1 => exact h1.elim
  · rename_i a₁ b₁ a₂ b₂
    match a₁, b₁, a₂, b₂, h1, h2 with
    | some x₁, some (_, c₁), some x₂, some (_, c₂), ⟨rfl, e₁, hp₁, he₁⟩, ⟨rfl, e₂, hp₂, he₂⟩ =>
      cases op <;> try trivial
      · exact hstep rfl (bgvAdd_err_le _ c₁ c₂ x₁.msg x₂.msg e₁ e₂ hp₁ hp₂ he₁ he₂)
      · obtain ⟨e_rlk, hrlk, herlk⟩ := hpk
        exact hstep rfl (bgvMul_err_le P.q_le_gadget _ pk.rlk e_rlk hrlk herlk
          c₁ c₂ x₁.msg x₂.msg e₁ e₂ hp₁ hp₂ he₁ he₂)
    | none, none, _, _, _, _ | some _, some _, none, none, _, _ => cases op <;> trivial
    | some _, none, _, _, h1, _ | none, some _, _, _, h1, _ => exact h1.elim
    | _, _, some _, none, _, h2 | _, _, none, some _, _, h2 => exact h2.elim
  · cases op <;> simp only [shamirBGVEvalPlain, shamirBGVEvalCt, ValidShamirBGVPair]

/-- Paired exact decryption and single-honest-party `t`-scaled statistical simulation for
`bgvShamirScheme.dec`: every supported output `(comb, coins)` recovers `x.msg` exactly via
`((n!) ^ 2)⁻¹ • BGV.decrypt t 0 ⟨0, comb⟩`, and for any honest participant `h ∈ P.S \ C`, real and
ideal decryption distributions are `CloseTo` within
`d * |lagrangeQuot n P.S h| * x.errBd / (2 * P.smudgeBd + 1)`. -/
theorem bgvShamirScheme_dec_exact_and_closeTo_ideal {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : ShamirBGVPublicKey d q P.ksLen C)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (x : ShamirBGVMsg P) (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : lct.phase (castPoly sk.1) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    (∀ out ∈ ((bgvShamirScheme P C secretLaw errorIntLaw).dec sk (some (b, lct))).support,
      ∃ comb coins, out = some (comb, coins) ∧
        (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (P.hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
          BGV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (∀ h ∈ P.S, h ∉ C →
      CloseTo ((bgvShamirScheme P C secretLaw errorIntLaw).dec sk (some (b, lct)))
        (bgvShamirIdealDec P C pk (some x))
        ((((d * (lagrangeQuot n P.S h).natAbs * x.errBd : ℕ) : ℝ≥0) /
          (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine ⟨fun out hout => ?_, fun h hhS hhC => ?_⟩
  · exact let ⟨⟨comb, coins⟩, heq, hdec⟩ := (option_map_some_exact_and_closeTo _ _
      (fun y => (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (P.hcop.pow_left 2))⁻¹ :
        (ZMod t)ˣ) : ZMod t) • BGV.decrypt t 0 ⟨0, y.1⟩ = x.msg) 0
      (fun _ hy => bgvShamirDecPMF_exact P.hkn P.hnq P.hcop sk.2 (castPoly sk.1) P.S C P.hS
        lct x.msg e hph he (of_decide_eq_true x.admissible).2.2 hy)
      (CloseTo.refl _)).1 out hout
      ⟨comb, coins, heq, hdec⟩
  · exact (closeTo_bgvShamirDec_ideal P.hkn P.hnq sk.2 (castPoly sk.1) P.S C P.hS h hhS hhC
      lct x.msg e hph he).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `bgvShamirScheme` with honest
participant `h ∈ P.S \ C` (for any `secretLaw`, with no `ℓ_∞` bound on `s`): for any
`q_D`-decryption-query adversary `A`, `indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * (d * |lagrangeQuot n P.S h| * P.maxErrBd / (2 * P.smudgeBd + 1))`. This is a
statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_bgvShamirScheme_le {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S) (hhC : h ∉ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirBGVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBGVPublicKey d q P.ksLen C) ShamirBGVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bgvShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (bgvShamirScheme P C secretLaw errorIntLaw) (bgvShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * (lagrangeQuot n P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_optionPair_le (bgvShamirScheme P C secretLaw errorIntLaw) (bgvShamirIdealDec P C)
    (fun pk sk => ValidShamirBGVKeys P pk sk.1) (fun sk => ValidShamirBGVPair P sk.1)
    ShamirBGVMsg.errBd (d * (lagrangeQuot n P.S h).natAbs) P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun kp hkp => by
      dsimp only [bgvShamirScheme] at hkp
      supp_cases hkp with ⟨s, _, r, crsA, e_rlk, he_mem, rfl⟩
      exact ⟨e_rlk, isKSK_kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA _,
        fun j => hksk _ ((PMF.mem_support_iid_iff _ _).mp he_mem j)⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ _ hct => by
      dsimp only [bgvShamirScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      exact ⟨rfl, e, BGV.phase_encrypt t _ a e x.msg, fun l =>
        (hfresh e he l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h => validShamirBGVPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x eb lct _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      simpa only [mul_assoc] using (bgvShamirScheme_dec_exact_and_closeTo_ideal P C secretLaw
        errorIntLaw pk sk x eb lct e hph he).2 h hhS hhC)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-- Pivot-free `(n!) ^ 2` corollary of `indCPADAdvantage_bgvShamirScheme_le` whenever `¬ P.S ⊆ C`.
-/
theorem indCPADAdvantage_bgvShamirScheme_le_factorial_sq {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n)) (hSC : ¬ P.S ⊆ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirBGVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBGVPublicKey d q P.ksLen C) ShamirBGVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bgvShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (bgvShamirScheme P C secretLaw errorIntLaw) (bgvShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * Nat.factorial n ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  exact (indCPADAdvantage_bgvShamirScheme_le P C h hhS hhC secretLaw errorIntLaw hfresh hksk
    A hq).trans (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (lagrangeQuot_coeff_bound_le P.S h)) zero_le) _) _)

/-! ### 4. Qualified-Coalition Threshold-Necessity Bound -/

/-- `0`-decryption-query distinguisher for a qualified corrupt coalition `C`: reconstructs `n! • s`
from the exposed shares, queries `Enc(x₀, x₁)`, computes `((n!)⁻¹ : ZMod t) • BGV.decrypt t 0`
on the `n!`-scaled phase, and checks equality with `x₁.msg`. -/
@[expose] def bgvShamirQualifiedDistinguisher {d t q k n : ℕ} (P : ShamirBGVParams d t q k n)
    (C : Finset (Fin n)) (x₀ x₁ : ShamirBGVMsg P) :
    INDCPADAdversary (Option (ShamirBGVMsg P)) (Option (ℕ × Ciphertext d q))
      (ShamirBGVPublicKey d q P.ksLen C) ShamirBGVOp
      (Option (Negacyclic (ZMod q) d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  shamirCoalitionDistinguisher C ShamirBGVPublicKey.corruptShares
    (fun ph => (((ZMod.unitOfCoprime (Nat.factorial n) P.hcop)⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BGV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `bgvShamirQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bgvShamirQualifiedDistinguisher {d t q k n : ℕ}
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n)) (x₀ x₁ : ShamirBGVMsg P) :
    DecQueryBounded (bgvShamirQualifiedDistinguisher P C x₀ x₁) 0 :=
  decQueryBounded_shamirCoalitionDistinguisher C ShamirBGVPublicKey.corruptShares _ x₀ x₁ x₁.msg

/-- Qualified-coalition threshold-necessity bound: when `k + 1 ≤ C.card` and `x₀.msg ≠ x₁.msg`,
the `0`-decryption-query distinguisher `bgvShamirQualifiedDistinguisher` wins `IND-CPA^D` against
`bgvShamirScheme` with exact advantage `1`, for arbitrary `secretLaw` and uniform masks. -/
theorem indCPADAdvantage_bgvShamir_qualified_eq_one {d t q k n : ℕ} [Fact q.Prime]
    (P : ShamirBGVParams d t q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : ShamirBGVMsg P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bgvShamirScheme P C secretLaw errorIntLaw)
      (bgvShamirQualifiedDistinguisher P C x₀ x₁) = 1 := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine indCPADAdvantage_shamirCoalition_eq_one P.hkn P.hnq C hC
    (bgvShamirScheme P C secretLaw errorIntLaw) ShamirBGVPublicKey.corruptShares _
    ShamirBGVMsg.msg x₀ x₁ hne ?_ ?_
  · intro kp hkp
    dsimp only [bgvShamirScheme] at hkp
    supp_cases hkp with ⟨_, _, _, _, _, _, rfl⟩
    rfl
  · intro kp hkp x _ ct hct
    dsimp only [bgvShamirScheme] at hct
    supp_cases hct with ⟨a, e, he, rfl⟩
    refine ⟨x.errBd, BGV.encrypt t (castPoly kp.sk.1) a e x.msg, rfl, ?_⟩
    have hdec : BGV.decrypt t 0 ⟨0, (Nat.factorial n : ZMod q) •
        (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).body -
        (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).mask *
          ((Nat.factorial n : ZMod q) • castPoly kp.sk.1)⟩ =
        (Nat.factorial n : ZMod t) • x.msg := by
      refine BGV.decrypt_of_phase 0 _ ((Nat.factorial n : ℤ) • (centerLiftPoly x.msg + (t : ℤ) • e))
        _ ?_ ?_ fun l => ?_
      · rw [Ciphertext.phase, mul_zero, sub_zero, mul_smul_comm, ← smul_sub,
          ← Ciphertext.phase, BGV.phase_encrypt, ← BGV.castPoly_smul_nat]
      · rw [map_zsmul, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero,
          ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast]
      · have hx := of_decide_eq_true x.admissible
        have h1 : Nat.factorial n * (t / 2 + t * P.freshErrBd) ≤
            Nat.factorial n ^ 2 * (t / 2 + t * x.errBd) :=
          Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _)
            (Nat.add_le_add_left (Nat.mul_le_mul_left t hx.1) _)
        have h2 : 2 * (Nat.factorial n * (t / 2 + t * P.freshErrBd)) < q :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2
            (h1.trans (Nat.le_add_right _ (P.S.card * Nat.factorial n ^ 2 * t * P.smudgeBd))))
            hx.2.2
        have hsc : |((Nat.factorial n : ℤ) • (centerLiftPoly x.msg + (t : ℤ) • e)).coeffs l| ≤
            ((Nat.factorial n * (t / 2 + t * P.freshErrBd) : ℕ) : ℤ) := by
          simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
            Int.abs_natCast, Nat.cast_mul] using
            mul_le_mul_of_nonneg_left (BGV.abs_encrypt_phase_le x.msg (hfresh e he) l)
              (Int.natCast_nonneg _)
        omega
    rw [hdec, smul_smul]
    change (((ZMod.unitOfCoprime (Nat.factorial n) P.hcop)⁻¹ *
      ZMod.unitOfCoprime (Nat.factorial n) P.hcop : (ZMod t)ˣ).val • x.msg) = x.msg
    rw [inv_mul_cancel, Units.val_one, one_smul]

/-! ### 5. Closed Non-Vacuous and Boundary Witnesses -/

private theorem shamirBGVWitPrime : Nat.Prime 998244353 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨7, 3, [2, 3]⟩, ⟨17, 3, [2, 2, 2, 2]⟩,
      ⟨998244353, 3, 7 :: 17 :: List.replicate 23 2⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

private def shamirBGVWitParams : ShamirBGVParams 2 5 998244353 1 3 where
  ht := by norm_num
  hkn := by norm_num
  hnq := by norm_num
  hcop := by norm_num [Nat.factorial]
  b := 8
  ksLen := 4
  q_le_gadget := by norm_num
  S := {0, 1}
  hS := by decide
  kskBd := 1
  freshErrBd := 1
  maxErrBd := 2500
  smudgeBd := 1000000

private def shamirBGVWitZeroParams : ShamirBGVParams 2 5 998244353 1 3 :=
  { shamirBGVWitParams with kskBd := 0, freshErrBd := 0, maxErrBd := 0, smudgeBd := 0 }

private def shamirBGVWitMsg1 : ShamirBGVMsg shamirBGVWitParams :=
  ⟨1, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [shamirBGVAdmissible, shamirBGVWitParams, Nat.factorial]⟩

private def shamirBGVWitMsg2 : ShamirBGVMsg shamirBGVWitParams :=
  ⟨1, Negacyclic.ofCoeffs ![2, 1],
    by norm_num [shamirBGVAdmissible, shamirBGVWitParams, Nat.factorial]⟩

-- Witness 1a: Closed `(2, 3)` Shamir threshold BGV (`k = 1, n = 3, d = 2, t = 5, q = 998244353`,
-- `S = {0, 1}, C = {0}, b = 8, ksLen = 4, maxErrBd = 2500, smudgeBd = 1000000`): verifies `mul`
-- (`2060`), `neg` (`2`), rejection above `maxErrBd`, exact `((3!)^2)⁻¹ • BGV.decrypt 5 0 ⟨0, comb⟩`
-- recovery on `mul`, and `1`-decryption-query `indCPADAdvantage_bgvShamirScheme_le_factorial_sq`
-- with strict slack `< 1 / 5`.
private example :
    let _hprime : Fact (Nat.Prime 998244353) := ⟨shamirBGVWitPrime⟩
    let law := polyUniformPMF 2 1
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let r : Fin 2 → Shamir.Randomness
        (Shamir.zmodShamirParams shamirBGVWitParams.hkn shamirBGVWitParams.hnq) := fun _ _ => 7
    let a : Negacyclic (ZMod 998244353) 2 := Negacyclic.ofCoeffs ![3, 5]
    let crsA : Fin 4 → Negacyclic (ZMod 998244353) 2 :=
      fun j => Negacyclic.ofCoeffs ![j.val + 1, 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let pk : ShamirBGVPublicKey 2 998244353 4 {0} :=
      ⟨fun i => shamirShare shamirBGVWitParams.hkn shamirBGVWitParams.hnq r (castPoly s) i.val,
        kskEncrypt 8 (castPoly s) (castPoly s ^ 2) crsA fun _ => (5 : ℤ) • e⟩
    let c₁ := BGV.encrypt 5 (castPoly s) a e shamirBGVWitMsg1.msg
    let c₂ := BGV.encrypt 5 (castPoly s) a e shamirBGVWitMsg2.msg
    let A : INDCPADAdversary (Option (ShamirBGVMsg shamirBGVWitParams))
        (Option (ℕ × Ciphertext 2 998244353)) (ShamirBGVPublicKey 2 998244353 4 {0}) ShamirBGVOp
        (Option (Negacyclic (ZMod 998244353) 2 ×
          ((i : ↥(({0} : Finset (Fin 3)) ∩ shamirBGVWitParams.S)) → Negacyclic ℤ 2))) :=
      fun _ => ProbOracleComp.query (INDCPADQuery.dec 0) >>= fun _ => pure true
    shamirBGVStep shamirBGVWitParams .mul [1, 1] = some 2060 ∧
    shamirBGVStep shamirBGVWitParams .neg [1] = some 2 ∧
    shamirBGVStep shamirBGVWitParams .add [2000, 2000] = none ∧
    (∃ xm bm ctm,
      shamirBGVEvalPlain shamirBGVWitParams .mul [some shamirBGVWitMsg1, some shamirBGVWitMsg2] =
        some xm ∧
      shamirBGVEvalCt shamirBGVWitParams pk .mul [some (1, c₁), some (1, c₂)] = some (bm, ctm) ∧
      ∀ out ∈ ((bgvShamirScheme shamirBGVWitParams {0} law law).dec (s, r)
          (some (bm, ctm))).support,
        ∃ comb coins, out = some (comb, coins) ∧
          (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (shamirBGVWitParams.hcop.pow_left 2))⁻¹ :
            (ZMod 5)ˣ) : ZMod 5) • BGV.decrypt 5 0 ⟨0, comb⟩ =
            shamirBGVWitMsg1.msg * shamirBGVWitMsg2.msg) ∧
    indCPADAdvantage (bgvShamirScheme shamirBGVWitParams {0} law law) A ≤
      indCPADSimAdvantage (bgvShamirScheme shamirBGVWitParams {0} law law)
        (bgvShamirIdealDec shamirBGVWitParams {0}) A +
      2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * shamirBGVWitParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * shamirBGVWitParams.smudgeBd + 1 : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * shamirBGVWitParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * shamirBGVWitParams.smudgeBd + 1 : ℝ≥0)) < 1 / 5 := by
  intro _hprime law s r a crsA e pk c₁ c₂ A
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hpk : ValidShamirBGVKeys shamirBGVWitParams pk s :=
    ⟨fun _ => e, isKSK_kskEncrypt 8 (castPoly s) (castPoly s ^ 2) crsA _, fun _ => he⟩
  have h1 : ∃ e₁,
      c₁.phase (castPoly s) = castPoly (centerLiftPoly shamirBGVWitMsg1.msg + (5 : ℤ) • e₁) ∧
      ∀ l, |e₁.coeffs l| ≤ (1 : ℤ) := ⟨e, BGV.phase_encrypt 5 _ a e _, he⟩
  have h2 : ∃ e₂,
      c₂.phase (castPoly s) = castPoly (centerLiftPoly shamirBGVWitMsg2.msg + (5 : ℤ) • e₂) ∧
      ∀ l, |e₂.coeffs l| ≤ (1 : ℤ) := ⟨e, BGV.phase_encrypt 5 _ a e _, he⟩
  clear_value s r a crsA e pk c₁ c₂
  have hmul : shamirBGVStep shamirBGVWitParams .mul [1, 1] = some 2060 := by
    norm_num [shamirBGVStep, shamirBGVRawStep, shamirBGVAdmissible, shamirBGVWitParams,
      Nat.factorial]
  have hneg : shamirBGVStep shamirBGVWitParams .neg [1] = some 2 := by
    norm_num [shamirBGVStep, shamirBGVRawStep, shamirBGVAdmissible, shamirBGVWitParams,
      Nat.factorial]
  have hrej : shamirBGVStep shamirBGVWitParams .add [2000, 2000] = none := by
    norm_num [shamirBGVStep, shamirBGVRawStep, shamirBGVAdmissible, shamirBGVWitParams,
      Nat.factorial]
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hA : DecQueryBounded A 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hms : shamirBGVEvalPlain shamirBGVWitParams .mul
      [some shamirBGVWitMsg1, some shamirBGVWitMsg2] =
      some ⟨2060, shamirBGVWitMsg1.msg * shamirBGVWitMsg2.msg,
        (Option.filter_eq_some_iff.mp hmul).2⟩ := by
    dsimp only [shamirBGVEvalPlain]
    split
    · next b hs =>
      cases Option.some.inj (hmul.symm.trans hs)
      rfl
    · next hs => exact absurd (hmul.symm.trans hs) (Option.some_ne_none _)
  have hct : shamirBGVEvalCt shamirBGVWitParams pk .mul [some (1, c₁), some (1, c₂)] =
      some (2060, RLWE.materializeCiphertext (mulRelin 8 4 pk.rlk c₁ c₂)) := by
    dsimp only [shamirBGVEvalCt]
    rw [hmul]
    rfl
  have hvp : ValidShamirBGVPair shamirBGVWitParams s
      (shamirBGVEvalPlain shamirBGVWitParams .mul [some shamirBGVWitMsg1, some shamirBGVWitMsg2])
      (shamirBGVEvalCt shamirBGVWitParams pk .mul [some (1, c₁), some (1, c₂)]) :=
    validShamirBGVPair_eval shamirBGVWitParams hpk .mul _ _
      (List.Forall₂.cons ⟨rfl, h1⟩ (List.Forall₂.cons ⟨rfl, h2⟩ List.Forall₂.nil))
  rw [hms, hct] at hvp
  obtain ⟨_, e_mul, hph, he_mul⟩ := hvp
  refine ⟨hmul, hneg, hrej, ⟨_, 2060, _, hms, hct,
      (bgvShamirScheme_dec_exact_and_closeTo_ideal shamirBGVWitParams {0} law law pk (s, r)
        ⟨2060, shamirBGVWitMsg1.msg * shamirBGVWitMsg2.msg,
          (Option.filter_eq_some_iff.mp hmul).2⟩ 2060 _ e_mul hph he_mul).1⟩,
    by simpa only [Nat.cast_one] using
      indCPADAdvantage_bgvShamirScheme_le_factorial_sq shamirBGVWitParams {0} (by decide)
        law law hlaw hlaw A hA,
    by norm_num [shamirBGVWitParams, Nat.factorial]⟩

-- Witness 1b: Closed qualified-coalition (`C = {0, 1}`, `C.card = 2 ≥ k + 1`) threshold-necessity
-- witness proving exact `indCPADAdvantage = 1` in `0` decryption queries.
private example :
    let _hprime : Fact (Nat.Prime 998244353) := ⟨shamirBGVWitPrime⟩
    let law := polyUniformPMF 2 1
    let A := bgvShamirQualifiedDistinguisher shamirBGVWitParams {0, 1}
      shamirBGVWitMsg1 shamirBGVWitMsg2
    DecQueryBounded A 0 ∧
    indCPADAdvantage (bgvShamirScheme shamirBGVWitParams {0, 1} law law) A = 1 := by
  intro _hprime law A
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  exact ⟨decQueryBounded_bgvShamirQualifiedDistinguisher _ _ _ _,
    indCPADAdvantage_bgvShamir_qualified_eq_one shamirBGVWitParams {0, 1} (by decide)
      law law hlaw shamirBGVWitMsg1 shamirBGVWitMsg2 (by decide)⟩

-- Witness 2: Closed zero-binder boundary witness (`q_D = 0`, `maxErrBd = 0`, `C = ∅`).
private example :
    let _hprime : Fact (Nat.Prime 998244353) := ⟨shamirBGVWitPrime⟩
    let law := polyUniformPMF 2 0
    let A : INDCPADAdversary (Option (ShamirBGVMsg shamirBGVWitZeroParams))
        (Option (ℕ × Ciphertext 2 998244353)) (ShamirBGVPublicKey 2 998244353 4 ∅) ShamirBGVOp
        (Option (Negacyclic (ZMod 998244353) 2 ×
          ((i : ↥((∅ : Finset (Fin 3)) ∩ shamirBGVWitZeroParams.S)) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (bgvShamirScheme shamirBGVWitZeroParams ∅ law law) A ≤
      indCPADSimAdvantage (bgvShamirScheme shamirBGVWitZeroParams ∅ law law)
        (bgvShamirIdealDec shamirBGVWitZeroParams ∅) A + 0 := by
  intro _hprime law A
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (0 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 0 p).mp hp
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_bgvShamirScheme_le_factorial_sq shamirBGVWitZeroParams ∅ (by decide)
      law law hlaw hlaw A hq

end Cslib.Crypto.RLWE.ThresholdFHE
