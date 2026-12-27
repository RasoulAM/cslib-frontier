/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BFV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Init

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Simulation Bound and Attack for Multi-Key BFV

Bridges `n`-party Multi-Key BFV homomorphic evaluation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFV.lean`) with multi-query proper-coalition
combined-decryption smudging simulation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`) inside the `IND-CPA^D`
framework (`CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`). Background:
threshold and multi-key FHE decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018], multi-key relinearization
[ChenChillottiSong2019], exact BFV homomorphic arithmetic [FanVercauteren2012], and `IND-CPA^D`
security [LiMicciancio2021].

1. **Parameters, keys, operations, and budget gating** (`MKBFVFloodParams`, `MKBFVPublicKey`,
   `MKBFVOp`, `MKBFVMsg`, `mkBFVAdmissibleMeta`, `mkBFVRawStepBudget`, `mkBFVStepBudget`,
   `mkBFVEvalPlain`, `mkBFVEvalCt`): single-modulus `n`-party BFV supporting `add`, `neg`
   (accounting for BFV `q % t` negation wrap noise), and `mul` (reusing `mkBFVMul` and
   `mkBFVMulNoiseBound`), gating admissibility against `P.maxErrBd` and the combined exact
   smudging no-wrap bound `2 * (t * (errBd + n * P.smudgeBd) + (q % t) * (t - 1)) < q`.
2. **Scheme, ideal simulator, and invariants** (`mkBFVScheme`, `mkBFVIdealDec`, `ValidMKBFVKeys`,
   `ValidMKBFVPair`): exposes corrupt coalition `C`'s secret keys and auxiliary randomness alongside
   the shared CRS vectors and per-party `MKRelinKey`s in `PK`, decrypts via `mkMultiCombineReal`
   at `Q = 1, η = 1`, and simulates via `mkMultiCombineSim` at `Q = 1, η = 1`.
3. **Exact decryption, statistical simulation, and unchecked-attack separation**
   (`validMKBFVPair_eval`, `mkBFVScheme_dec_exact_and_closeTo_ideal`,
   `indCPADAdvantage_mkBFVScheme_le`, `mkBFVUncheckedScheme`, `mkBFVAddWrapAttackAdv`,
   `decQueryBounded_mkBFVAddWrapAttackAdv`, `indCPADAdvantage_mkBFVUnchecked_eq_one`):
   for any proper coalition `C ≠ Finset.univ` and `q_D`-decryption-query adversary `A`, every
   supported decryption output recovers the exact BFV plaintext while remaining `CloseTo`
   `mkBFVIdealDec` within `(d * x.errBd) / (2 * P.smudgeBd + 1)` (independent of `n`), yielding
   `indCPADAdvantage ≤ indCPADSimAdvantage + 2 * q_D * ((d * P.maxErrBd) / (2 * P.smudgeBd + 1))`.
   Removing the budget gate breaks `IND-CPA^D` with exact advantage `1` in `1` legal decryption
   query (`Enc(0, 1)`, `Eval(.add, [0, 0])`, `Dec(1)`).

## Scope

* Unlike single-key `CslibFrontier/Crypto/Computational/RLWE/BFV/LeveledINDCPAD.lean` (zero
  statistical slack because only the final exact plaintext is revealed) and approximate
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean` (multi-level rescaled
  approximate CKKS), multi-key BFV exposes the combined noisy phase `ct.phase s - castPoly
  (∑ i, e_sm i)` paired with `C`'s semi-honest smudging coins; smudging noise hides the
  circuit-dependent error while keeping `BFV.decrypt t 0 ⟨0, comb⟩` exact.
* This module proves a concrete statistical-simulation step `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`,
  not an end-to-end computational `IND-CPA^D` theorem:
  1. `enc` exposes `x.errBd` and the `Option` tag in the clear, so turning the inequality into a
     computational bound requires restricting `Enc(m₀, m₁)` queries to equal public metadata.
  2. `INDCPADAdversary` is unbounded; bounding `indCPADSimAdvantage` requires an `IsOraclePPT`
     witness plus RLWE / circular-security assumptions on the CRS, `MKRelinKey`s, and fresh
     ciphertexts under honest parties' keys outside `C`.
* `enc` encrypts under the full secret vector `s` directly (joint symmetric-key model matching
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean`). `dec` exposes the
  combined output `mkCombine` paired with `C`'s semi-honest smudging coins rather than individual
  honest partial shares (which depend on honest secret keys `s i`, `i ∉ C`). Active/malicious
  corruptions and `C = Finset.univ` are outside scope (full corruption breaks flooding with
  advantage `1`, shown in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`).
* `mkBFVScheme_dec_exact_and_closeTo_ideal` pairs exact BFV decryption (for any `C`) with
  statistical simulation (`C ≠ Finset.univ`). `mkBFVUncheckedScheme` omits only the admissibility
  gate and admits a `1`-decryption-query `k`-fold self-addition (`1 ≤ k`) exact advantage-`1`
  attack for any coalition `C`, including under active smudging and non-degenerate random error
  laws whenever `he` holds (Witness 1b: `q = 127, k = 7, smudgeBd = 5, law = polyUniformPMF 2 1`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKBFVFloodParams`, `Cslib.Crypto.RLWE.MultiKey.MKBFVPublicKey`,
  `Cslib.Crypto.RLWE.MultiKey.MKBFVOp`, `Cslib.Crypto.RLWE.MultiKey.MKBFVMsg`: single-modulus
  `n`-party BFV parameters, public/corrupt key material, operations, and budget-tracked messages.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVAdmissibleMeta`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRawStepBudget`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVStepBudget`, `Cslib.Crypto.RLWE.MultiKey.mkBFVEvalPlain`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVEvalCt`: computable budget gating and homomorphic evaluation.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVScheme`, `Cslib.Crypto.RLWE.MultiKey.mkBFVIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.ValidMKBFVKeys`, `Cslib.Crypto.RLWE.MultiKey.ValidMKBFVPair`:
  budget-gated multi-key BFV `ApproxHEScheme`, ideal simulator, and invariants.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVUncheckedScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVAddWrapAttackAdv`: unchecked multi-key BFV scheme and
  `1`-query add-wrap distinguishing adversary.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.validMKBFVPair_eval`: preservation of `ValidMKBFVPair` under `add`,
  `neg`, and `mul`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVScheme_dec_exact_and_closeTo_ideal`: exact BFV plaintext
  recovery paired with `CloseTo` simulation against `mkBFVIdealDec` for any `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBFVScheme_le`: concrete `n`-independent
  multi-party `IND-CPA^D` statistical-simulation bound for any proper coalition `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkBFVAddWrapAttackAdv`: `1`-decryption-query bound
  for `mkBFVAddWrapAttackAdv`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBFVUnchecked_eq_one`: exact advantage-`1` attack
  on `mkBFVUncheckedScheme` in `1` legal decryption query.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], ASIACRYPT 2019, Part II, LNCS 11922, pp. 446–472, Springer, 2019.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Parameters, Keys, Operations, and Budget Gating -/

/-- Parameters for a single-modulus `n`-party noise-flooded Multi-Key BFV scheme over
`Negacyclic (ZMod q) d` with plaintext modulus `t`. -/
structure MKBFVFloodParams (n d t q : ℕ) where
  /-- Positivity of the ciphertext modulus `q`. -/
  hq : 0 < q
  /-- Positivity of the plaintext modulus `t`. -/
  ht : 0 < t
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits used for relinearization keys. -/
  ksLen : ℕ
  /-- Gadget completeness `q ≤ 2 ^ (ksLen * b)`. -/
  q_le_gadget : q ≤ 2 ^ (ksLen * b)
  /-- Coefficientwise `ℓ_∞` bound on each party's integer secret key `s i`. -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on each party's relinearization randomness `r i`. -/
  auxBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption error polynomials. -/
  freshErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound before evaluation rejects with `none`. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius applied during combined decryption. -/
  smudgeBd : ℕ

/-- Public key view of the multi-key BFV scheme for corrupt coalition `C`: exposes `C`'s secret
keys and auxiliary randomness alongside the shared CRS vectors and per-party `MKRelinKey`s. -/
structure MKBFVPublicKey (n d q ksLen : ℕ) (C : Finset (Fin n)) where
  /-- Secret keys of the corrupt coalition `C`. -/
  corruptKeys : (i : C) → Negacyclic ℤ d
  /-- Relinearization auxiliary randomness of the corrupt coalition `C`. -/
  corruptAux : (i : C) → Negacyclic ℤ d
  /-- First shared CRS vector. -/
  crsA : Fin ksLen → Negacyclic (ZMod q) d
  /-- Second shared CRS vector. -/
  crsA' : Fin ksLen → Negacyclic (ZMod q) d
  /-- Per-party non-interactive relinearization keys. -/
  rks : Fin n → MKRelinKey d q ksLen

/-- Homomorphic operations supported by `mkBFVScheme`. -/
inductive MKBFVOp : Type
  /-- Homomorphic addition of two multi-key BFV ciphertexts. -/
  | add
  /-- Homomorphic negation of a multi-key BFV ciphertext. -/
  | neg
  /-- Relinearized multi-key BFV multiplication (`mkBFVMul`). -/
  | mul

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and combined exact BFV
smudging no-wrap `2 * (t * (errBd + n * P.smudgeBd) + (q % t) * (t - 1)) < q`. -/
@[expose] def mkBFVAdmissibleMeta {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (errBd + n * P.smudgeBd) + (q % t) * (t - 1)) < q)

/-- Plaintext message tagged with an admissible tracked BFV `ℓ_∞` error budget. -/
structure MKBFVMsg {n d t q : ℕ} (P : MKBFVFloodParams n d t q) where
  /-- Public tracked `ℓ_∞` ciphertext error budget. -/
  errBd : ℕ
  /-- Underlying BFV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and combined smudging no-wrap admissibility guard. -/
  admissible : mkBFVAdmissibleMeta P errBd = true

instance {n d t q : ℕ} {P : MKBFVFloodParams n d t q} : DecidableEq (MKBFVMsg P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg)
    ⟨fun ⟨he, hm⟩ => by
        cases a
        cases b
        cases he
        cases hm
        rfl,
     fun h => ⟨congrArg MKBFVMsg.errBd h, congrArg MKBFVMsg.msg h⟩⟩

/-- Budget transition before admissibility gating (`q % t` wrap noise on `add` and `neg`, and
`mkBFVMulNoiseBound` on `mul`). -/
@[expose] def mkBFVRawStepBudget {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (op : MKBFVOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .neg, [b₁] => some (b₁ + q % t)
  | .mul, [b₁, b₂] =>
      some (mkBFVMulNoiseBound n d t q P.b P.ksLen P.secretBd P.auxBd P.kskBd P.kskBd P.kskBd b₁ b₂)
  | _, _ => none

/-- Admissibility-gated error-budget transition for `MKBFVOp`. -/
@[expose] def mkBFVStepBudget {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (op : MKBFVOp) (inputs : List ℕ) : Option ℕ :=
  (mkBFVRawStepBudget P op inputs).filter (mkBFVAdmissibleMeta P)

/-- Semantic characterization of `mkBFVStepBudget P op bs = some b`. -/
@[simp] theorem mkBFVStepBudget_some_iff {n d t q : ℕ} {P : MKBFVFloodParams n d t q}
    {op : MKBFVOp} {bs : List ℕ} {b : ℕ} :
    mkBFVStepBudget P op bs = some b ↔
      mkBFVRawStepBudget P op bs = some b ∧ mkBFVAdmissibleMeta P b = true :=
  Option.filter_eq_some_iff

/-- Plaintext semantics of `MKBFVOp` on `Option`-wrapped admissible messages. -/
@[expose] def mkBFVEvalPlain {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (op : MKBFVOp) (inputs : List (Option (MKBFVMsg P))) : Option (MKBFVMsg P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : mkBFVStepBudget P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, (mkBFVStepBudget_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : mkBFVStepBudget P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, (mkBFVStepBudget_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : mkBFVStepBudget P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, (mkBFVStepBudget_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the exact same `mkBFVStepBudget` gate
as `mkBFVEvalPlain`. -/
@[expose] def mkBFVEvalCt {n d t q : ℕ} {C : Finset (Fin n)} (P : MKBFVFloodParams n d t q)
    (pk : MKBFVPublicKey n d q P.ksLen C)
    (op : MKBFVOp) (inputs : List (Option (ℕ × MKCiphertext n d q))) :
    Option (ℕ × MKCiphertext n d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (mkBFVStepBudget P .add [b₁, b₂]).map fun b => (b, c₁.add c₂)
  | .neg, [some (b₁, c₁)] =>
      (mkBFVStepBudget P .neg [b₁]).map fun b => (b, MKCiphertext.mulConst (-1) c₁)
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (mkBFVStepBudget P .mul [b₁, b₂]).map fun b => (b, mkBFVMul t P.b pk.crsA' pk.rks c₁ c₂)
  | _, _ => none

/-! ### 2. Scheme Definition, Ideal Simulator, and Invariants -/

/-- Budget-gated `n`-party noise-flooded Multi-Key BFV `ApproxHEScheme` over
`Option (MKBFVMsg P)`. `PK` exposes the corrupt coalition `C`'s secret keys and auxiliary
randomness alongside the CRS and `MKRelinKey`s; `Out` pairs the combined noisy phase `mkCombine`
with `C`'s semi-honest smudging coins. -/
@[expose] noncomputable def mkBFVScheme {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (MKBFVMsg P)) (Option (ℕ × MKCiphertext n d q))
      (MKBFVPublicKey n d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      MKBFVOp (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) where
  keyGen :=
    letI : NeZero q := ⟨P.hq.ne'⟩
    let errMat := PMF.iid (PMF.iid errorIntLaw P.ksLen) n
    (PMF.piFin fun _ : Fin n => secretLaw).bind fun s =>
      (PMF.piFin fun _ : Fin n => auxLaw).bind fun r =>
        (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA =>
          (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA' =>
            (mkRelinKeysLaw 1 P.b crsA crsA' s r errMat errMat errMat).map fun rks =>
              ⟨⟨fun i : C => s i.val, fun i : C => r i.val, crsA, crsA', rks⟩, s⟩
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        let _ : NeZero q := ⟨P.hq.ne'⟩
        (PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
          errorIntLaw.map fun e =>
            some (x.errBd, ⟨a, ∑ i : Fin n, a i * castPoly (s i) +
              castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg + e)⟩)
  evalPlain := mkBFVEvalPlain P
  evalCt := mkBFVEvalCt P
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (mkMultiCombineReal 1 P.smudgeBd (fun _ : Fin 1 => lct)
          (fun i => castPoly (s i)) C).map fun view => some (view 0)

/-- Plaintext-only ideal decryption simulator for `mkBFVScheme`, reusing `mkMultiCombineSim` at
`Q = 1, η = 1`. -/
@[expose] noncomputable def mkBFVIdealDec {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (C : Finset (Fin n)) (_pk : MKBFVPublicKey n d q P.ksLen C) (msg : Option (MKBFVMsg P)) :
    PMF (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkMultiCombineSim (n := n) (Q := 1) 1 P.smudgeBd
        (fun _ => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)) C).map
        fun view => some (view 0)

/-- Well-formedness and `ℓ_∞` error-bound invariant for secret vector `s` and public key `pk`. -/
@[expose] def ValidMKBFVKeys {n d t q : ℕ} {C : Finset (Fin n)} (P : MKBFVFloodParams n d t q)
    (pk : MKBFVPublicKey n d q P.ksLen C) (s : Fin n → Negacyclic ℤ d) : Prop :=
  (∀ i p, |(s i).coeffs p| ≤ (P.secretBd : ℤ)) ∧
  ∃ r : Fin n → Negacyclic ℤ d,
    (∀ i p, |(r i).coeffs p| ≤ (P.auxBd : ℤ)) ∧
    ∀ i, ∃ eb ed ef : Fin P.ksLen → Negacyclic ℤ d,
      IsMKRelinKey 1 P.b pk.crsA pk.crsA' (castPoly (s i)) (castPoly (r i))
        (pk.rks i) eb ed ef ∧
      (∀ k p, |(eb k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ed k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ef k).coeffs p| ≤ (P.kskBd : ℤ))

/-- Phase-error tracking invariant pairing an optional admissible BFV message with an optional
budget-tagged multi-key ciphertext under secret vector `s`. -/
@[expose] def ValidMKBFVPair {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (MKBFVMsg P))
    (ct : Option (ℕ × MKCiphertext n d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧
      ∃ v : Negacyclic ℤ d,
        lct.phase (fun i => castPoly (s i)) =
          castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg + v) ∧
        ∀ p : Fin d, |v.coeffs p| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem validMKBFVKeys_of_mem_support {n d t q : ℕ} {C : Finset (Fin n)}
    (P : MKBFVFloodParams n d t q)
    {secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (MKBFVPublicKey n d q P.ksLen C) (Fin n → Negacyclic ℤ d)}
    (hkp : kp ∈ (mkBFVScheme P C secretLaw auxLaw errorIntLaw).keyGen.support) :
    ValidMKBFVKeys P kp.pk kp.sk := by
  dsimp only [mkBFVScheme] at hkp
  supp_cases hkp with ⟨s, hs_mem, r, hr_mem, crsA, crsA', rks, hrks, rfl⟩
  dsimp only [mkRelinKeysLaw] at hrks
  supp_cases hrks with ⟨eb, heb, ed, hed, ef, hef, rfl⟩
  rw [PMF.mem_support_piFin_iff] at hs_mem hr_mem
  refine ⟨fun i => hs (s i) (hs_mem i), r, fun i => hr (r i) (hr_mem i), fun i => ?_⟩
  have hbd {M : Fin n → Fin P.ksLen → Negacyclic ℤ d}
      (hM : M ∈ (PMF.iid (PMF.iid errorIntLaw P.ksLen) n).support) (k : Fin P.ksLen) :
      ∀ p, |(M i k).coeffs p| ≤ (P.kskBd : ℤ) :=
    hksk _ ((PMF.mem_support_iid_iff _ _).mp ((PMF.mem_support_iid_iff _ _).mp hM i) k)
  exact ⟨eb i, ed i, ef i,
    isMKRelinKey_of_kskEncrypt 1 P.b crsA crsA' (castPoly (s i)) (castPoly (r i))
      (eb i) (ed i) (ef i),
    hbd heb, hbd hed, hbd hef⟩

private theorem mkBFVNeg_phase_and_noise_le {n d t q B : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + v))
    (hv : ∀ l, |v.coeffs l| ≤ (B : ℤ)) :
    ∃ v_neg : Negacyclic ℤ d,
      (MKCiphertext.mulConst (-1) ct).phase s =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (-m) + v_neg) ∧
      ∀ l, |v_neg.coeffs l| ≤ (B + q % t : ℕ) := by
  have hlift := BFV.plainLift_add_eq m (-m)
  rw [add_neg_cancel, BFV.plainLift_zero, zero_add] at hlift
  refine ⟨-v + ((q % t : ℕ) : ℤ) • BFV.addWrap m (-m), ?_, fun l => ?_⟩
  · have hcast := congrArg (castPoly (q := q) ∘ ((BFV.delta q t : ℤ) • ·)) hlift
    simp only [Function.comp_def, smul_add, BFV.castPoly_delta_mul_t, map_add] at hcast
    rw [MKCiphertext.phase_mulConst, hph, neg_one_mul]
    simp only [map_add, map_neg]
    linear_combination -hcast
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    have h1 := abs_add_le (-v.coeffs l) (((q % t : ℕ) : ℤ) * (BFV.addWrap m (-m)).coeffs l)
    rw [abs_neg, abs_mul, Int.abs_natCast] at h1
    nlinarith [hv l, BFV.abs_addWrap_le_one m (-m) l, Int.natCast_nonneg (q % t)]

/-! ### 3. Preservation, Exact Decryption, Simulation, and Attack Separation -/

/-- Preservation of `ValidMKBFVPair` across all operations in `MKBFVOp`. -/
theorem validMKBFVPair_eval {n d t q : ℕ} {C : Finset (Fin n)} (P : MKBFVFloodParams n d t q)
    {pk : MKBFVPublicKey n d q P.ksLen C} {s : Fin n → Negacyclic ℤ d}
    (hpk : ValidMKBFVKeys P pk s) (op : MKBFVOp)
    (ms : List (Option (MKBFVMsg P))) (cts : List (Option (ℕ × MKCiphertext n d q)))
    (h : List.Forall₂ (ValidMKBFVPair P s) ms cts) :
    ValidMKBFVPair P s (mkBFVEvalPlain P op ms) (mkBFVEvalCt P pk op cts) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x bc
    rcases bc with ⟨b₁, c₁⟩
    rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
    cases op <;> dsimp only [mkBFVEvalPlain, mkBFVEvalCt] <;> try trivial
    split
    next b hs =>
      cases Option.some.inj (mkBFVStepBudget_some_iff.mp hs).1
      simpa only [hs, Option.map_some, ValidMKBFVPair, true_and] using
        mkBFVNeg_phase_and_noise_le (fun i => castPoly (s i)) _ _ v₁ hp₁ hv₁
    next hs => simp only [hs, Option.map_none, ValidMKBFVPair]
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ bc₁ bc₂
    rcases bc₁ with ⟨b₁, c₁⟩
    rcases bc₂ with ⟨b₂, c₂⟩
    rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
    rcases h2 with ⟨rfl, v₂, hp₂, hv₂⟩
    cases op <;> dsimp only [mkBFVEvalPlain, mkBFVEvalCt] <;> first | trivial | split
    · next b hs =>
        cases Option.some.inj (mkBFVStepBudget_some_iff.mp hs).1
        simpa only [hs, Option.map_some, ValidMKBFVPair, true_and] using
          ⟨_, mkBFVAdd_phase_and_noise_le (fun i => castPoly (s i)) _ _ _ _ v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidMKBFVPair]
    · next b hs =>
        obtain ⟨hr, hadm⟩ := mkBFVStepBudget_some_iff.mp hs
        cases Option.some.inj hr
        simp only [hs, Option.map_some, ValidMKBFVPair, true_and]
        obtain ⟨hs_bd, r, hr_bd, hrks⟩ := hpk
        choose eb ed ef hrel heb hed hef using hrks
        cases d with
        | zero => exact ⟨0, Negacyclic.ext (funext fun l => l.elim0), fun l => l.elim0⟩
        | succ d' =>
          have hbud := (of_decide_eq_true hadm).2.2
          have hfac : 1 ≤ (d' + 1) * (t * ((n * (d' + 1) * P.secretBd + 3) / 2) + (t - 1)) :=
            Nat.mul_pos (Nat.succ_pos d') (Nat.add_pos_left (Nat.mul_pos P.ht (by omega)) _)
          have hbd12 : x₁.errBd + x₂.errBd ≤ mkBFVMulNoiseBound n (d' + 1) t q P.b P.ksLen
              P.secretBd P.auxBd P.kskBd P.kskBd P.kskBd x₁.errBd x₂.errBd := by
            refine (Nat.le_mul_of_pos_left _ hfac).trans ?_
            simp only [mkBFVMulNoiseBound, mkBFVTensorNoiseBound, add_assoc]
            exact Nat.le_add_right _ _
          have h2 : 2 * (x₁.errBd + x₂.errBd) < q :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((hbd12.trans (Nat.le_add_right _ _)).trans
              ((Nat.le_mul_of_pos_left _ P.ht).trans (Nat.le_add_right _ _)))) hbud
          exact mkBFVMul_phase_and_noise_le P.q_le_gadget pk.crsA pk.crsA' s r pk.rks eb ed ef
            hrel hs_bd hr_bd heb hed hef _ _ _ _ v₁ v₂ hp₁ hp₂ hv₁ hv₂ (by omega) (by omega)
    · next hs => simp only [hs, Option.map_none, ValidMKBFVPair]
  · cases op <;> simp only [mkBFVEvalPlain, mkBFVEvalCt, ValidMKBFVPair]

/-- Combined exact BFV decryption and proper-coalition statistical-simulation theorem for
`mkBFVScheme.dec`: every supported output `(comb, coins)` decrypts via `BFV.decrypt t 0 ⟨0, comb⟩`
to the exact plaintext `x.msg`, and for any proper coalition `C ≠ Finset.univ`, real and ideal
decryption distributions are `CloseTo` within `(d * x.errBd) / (2 * P.smudgeBd + 1)`
(independent of `n`). -/
theorem mkBFVScheme_dec_exact_and_closeTo_ideal {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKBFVPublicKey n d q P.ksLen C) (s : Fin n → Negacyclic ℤ d)
    (x : MKBFVMsg P) (b : ℕ) (lct : MKCiphertext n d q) (v : Negacyclic ℤ d)
    (hph : lct.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg + v))
    (hv : ∀ p : Fin d, |v.coeffs p| ≤ (x.errBd : ℤ)) :
    (∀ y ∈ ((mkBFVScheme P C secretLaw auxLaw errorIntLaw).dec s (some (b, lct))).support,
      ∃ comb coins, y = some (comb, coins) ∧ BFV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (C ≠ Finset.univ →
      CloseTo ((mkBFVScheme P C secretLaw auxLaw errorIntLaw).dec s (some (b, lct)))
        (mkBFVIdealDec P C pk (some x))
        ((((d * x.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine ⟨fun y hy => ?_, fun hC => ?_⟩
  · dsimp only [mkBFVScheme, mkMultiCombineReal, PMF.piFin] at hy
    supp_cases hy with ⟨view, hview, rfl⟩
    obtain ⟨_, ⟨e_sm, hsm, rfl⟩, rfl⟩ := hview
    have hsm_i (i : Fin n) (p : Fin d) : |(e_sm i).coeffs p| ≤ (P.smudgeBd : ℤ) :=
      (mem_support_polyUniformPMF _ _ _).mp ((mem_support_piFintype_iff _ _).mp hsm i) p
    exact ⟨_, _, rfl, bfvDecrypt_correct (fun i => castPoly (s i)) lct x.msg v e_sm hph hv hsm_i
      (of_decide_eq_true x.admissible).2.2⟩
  · have hclose := (mkMultiCombine_closeTo_of_ne_univ (n := n) (Q := 1)
      (B_sm := P.smudgeBd) 1 (fun _ => lct) (fun i => castPoly (s i))
      (fun _ => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg))
      (fun _ => v) (fun _ => x.errBd)
      (fun _ => by simpa only [Nat.cast_one, one_smul, map_add] using hph)
      (fun _ => hv) C hC).map fun view => some (view 0)
    simpa only [mkBFVScheme, mkBFVIdealDec, _root_.PMF.map_comp,
      Function.comp_def, Fin.sum_univ_one] using hclose

/-- Concrete multi-party `IND-CPA^D` statistical-simulation bound for budget-gated Multi-Key BFV:
for any proper corrupt coalition `C ≠ Finset.univ` and any `q_D`-decryption-query adversary `A`,
`indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * ((d * P.maxErrBd) / (2 * P.smudgeBd + 1))` (with per-query flooding distance
independent of `n`). This is a statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_mkBFVScheme_le {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKBFVMsg P)) (Option (ℕ × MKCiphertext n d q))
      (MKBFVPublicKey n d q P.ksLen C) MKBFVOp
      (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkBFVScheme P C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkBFVScheme P C secretLaw auxLaw errorIntLaw)
        (mkBFVIdealDec P C) A +
      2 * (q_D : ℝ≥0) * (((d : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let δ : ℝ≥0 := ((d : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)
  exact indCPADAdvantage_le_sim_add_two_mul
    (mkBFVScheme P C secretLaw auxLaw errorIntLaw) (mkBFVIdealDec P C)
    (fun pk s b st => ValidMKBFVKeys P pk s ∧
      ∀ entry ∈ st.entries, ValidMKBFVPair P s (if b then entry.msg1 else entry.msg0) entry.ct) δ
    ⟨fun _ kp hkp => ⟨validMKBFVKeys_of_mem_support P hs hr hksk hkp, fun _ hm => by simp at hm⟩,
     fun b kp _ st m₀ m₁ ct hst hct => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         match hm : (if b then m₁ else m₀) with
         | none =>
           rw [hm] at hct
           exact (PMF.mem_support_pure_iff _ _).mp hct ▸ trivial
         | some x =>
           rw [hm] at hct
           dsimp only [mkBFVScheme] at hct
           supp_cases hct with ⟨a, e, he, rfl⟩
           exact ⟨rfl, e, by simp [MKCiphertext.phase], fun p =>
             (hfresh e he p).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩⟩,
     fun b kp _ st op idxs es hst hmap => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         dsimp only [mkBFVScheme]
         rw [show (if b then mkBFVEvalPlain P op (es.map INDCPADEntry.msg1)
             else mkBFVEvalPlain P op (es.map INDCPADEntry.msg0)) =
             mkBFVEvalPlain P op (es.map fun e => if b then e.msg1 else e.msg0) by
               cases b <;> rfl]
         exact validMKBFVPair_eval P hst.1 op _ _ (List.forall₂_map_left_iff.mpr
           (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
             hst.2 e (mem_of_mapM_getElem? hmap e he))))⟩,
     fun b kp _ st idx entry hst hidx heq => by
       have hvp := hst.2 entry (List.mem_of_getElem? hidx)
       rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]]
         at hvp
       match hm : entry.msg0, hc : entry.ct with
       | none, none => exact (CloseTo.refl _).mono zero_le
       | some _, none | none, some _ => exact (hm ▸ hc ▸ hvp).elim
       | some x, some (eb, lct) =>
         obtain ⟨_, v, hph, hv⟩ := hm ▸ hc ▸ hvp
         exact ((mkBFVScheme_dec_exact_and_closeTo_ideal P C secretLaw auxLaw errorIntLaw
           kp.pk kp.sk x eb lct v hph hv).2 hC).mono <| ENNReal.coe_le_coe.mpr <| by
           simpa only [δ, Nat.cast_mul] using
             div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ≥0).mpr
               (Nat.mul_le_mul_left d (of_decide_eq_true x.admissible).2.1)) zero_le⟩ A hq

/-! ### 4. Sharpness: Exact `Adv = 1` Unchecked Multi-Key BFV Attack -/

/-- Unchecked `n`-party Multi-Key BFV `ApproxHEScheme`: shares `keyGen` with `mkBFVScheme`, uses
uniform-mask BFV encryption, raw `add`/`neg`/`mul` evaluation without the admissibility gate
(returning `0` / `⟨0, 0⟩` on invalid arity), and `mkMultiCombineReal` decryption at `Q = 1, η = 1`.
-/
@[expose] noncomputable def mkBFVUncheckedScheme {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod t) d) (MKCiphertext n d q)
      (MKBFVPublicKey n d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      MKBFVOp (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) where
  keyGen := (mkBFVScheme P C secretLaw auxLaw errorIntLaw).keyGen
  enc _ s msg :=
    let _ : NeZero q := ⟨P.hq.ne'⟩
    (PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
      errorIntLaw.map fun e =>
        ⟨a, ∑ i : Fin n, a i * castPoly (s i) +
          castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg + e)⟩
  evalPlain op xs :=
    match op, xs with
    | .add, [m₁, m₂] => m₁ + m₂
    | .neg, [m] => -m
    | .mul, [m₁, m₂] => m₁ * m₂
    | _, _ => 0
  evalCt pk op cs :=
    match op, cs with
    | .add, [c₁, c₂] => c₁.add c₂
    | .neg, [c] => MKCiphertext.mulConst (-1) c
    | .mul, [c₁, c₂] => mkBFVMul t P.b pk.crsA' pk.rks c₁ c₂
    | _, _ => ⟨0, 0⟩
  dec s ct :=
    (mkMultiCombineReal 1 P.smudgeBd (fun _ : Fin 1 => ct)
      (fun i => castPoly (s i)) C).map fun view => view 0

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)`,
performs `k` sequential self-additions (`ct_{j+1} = ct_j + ct_j`, so `msg0 = msg1 = 0` for every
`j ≥ 1`), queries `Dec(k)`, and switches coefficient `0` of the combined phase modulo `2`. -/
@[expose] def mkBFVAddWrapAttackAdv {n d q ksLen : ℕ} {C : Finset (Fin n)} (hd : 0 < d) (k : ℕ) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (MKCiphertext n d q)
      (MKBFVPublicKey n d q ksLen C) MKBFVOp
      (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← Nat.rec (motive := fun _ => ProbOracleComp (indCPADSpec (Negacyclic (ZMod 2) d)
        (MKCiphertext n d q) MKBFVOp (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) Unit)
      (pure ()) (fun i acc => acc.bind fun _ =>
        (ProbOracleComp.query (INDCPADQuery.eval MKBFVOp.add [i, i])).bind fun _ =>
          pure ()) k
    let y ← ProbOracleComp.query (INDCPADQuery.dec k)
    return match y with
      | some (comb, _) => decide (ZMod.modulusSwitch 2 (comb.coeffs ⟨0, hd⟩) ≠ 0)
      | none => false

/-- `mkBFVAddWrapAttackAdv` makes at most `1` decryption query for any `k`. -/
theorem decQueryBounded_mkBFVAddWrapAttackAdv {n d q ksLen : ℕ} {C : Finset (Fin n)}
    (hd : 0 < d) (k : ℕ) :
    DecQueryBounded
      (mkBFVAddWrapAttackAdv (n := n) (q := q) (ksLen := ksLen) (C := C) hd k) 1 := fun _ => by
  unfold mkBFVAddWrapAttackAdv
  have hloop (j : ℕ) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (Nat.rec (motive := fun _ => ProbOracleComp (indCPADSpec (Negacyclic (ZMod 2) d)
          (MKCiphertext n d q) MKBFVOp (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) Unit)
        (pure ()) (fun i acc => acc.bind fun _ =>
          (ProbOracleComp.query (INDCPADQuery.eval MKBFVOp.add [i, i])).bind fun _ =>
            pure ()) j) 0 := by
    induction j with
    | zero => exact OracleComp.IsCostBounded.pure () 0
    | succ j ih =>
      exact ih.bind fun _ =>
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)).bind fun _ =>
          OracleComp.IsCostBounded.pure () 0
  simpa only [decQueryCost_enc, decQueryCost_dec, add_zero, zero_add] using
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)).bind fun _ =>
    (hloop k).bind fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private def mkDoubleCt {n d q : ℕ} (ct : MKCiphertext n d q) : ℕ → MKCiphertext n d q
  | 0 => ct
  | j + 1 => (mkDoubleCt ct j).add (mkDoubleCt ct j)

private theorem phase_mkDoubleCt {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (ct : MKCiphertext n d q) : ∀ j : ℕ, (mkDoubleCt ct j).phase s = (2 ^ j : ℕ) • ct.phase s
  | 0 => by simp [mkDoubleCt]
  | j + 1 => by
    rw [mkDoubleCt, MKCiphertext.phase_add, phase_mkDoubleCt s ct j, pow_succ, mul_two, add_smul]

private theorem run_mkDoubleLoop {n d q : ℕ} (P : MKBFVFloodParams n d 2 q) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKBFVPublicKey n d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d) (b : Bool)
    (ct0 : MKCiphertext n d q) : ∀ j : ℕ,
    ∃ st : INDCPADState (Negacyclic (ZMod 2) d) (MKCiphertext n d q),
      st.entries.length = j + 1 ∧
      (∀ i ≤ j, st.entries[i]? =
        some ⟨0, if i = 0 then 1 else 0, mkDoubleCt ct0 i⟩) ∧
      ProbOracleComp.runWith (indCPADOracle (mkBFVUncheckedScheme P C secretLaw auxLaw errorIntLaw)
          pk sk b)
        (Nat.rec (motive := fun _ => ProbOracleComp (indCPADSpec (Negacyclic (ZMod 2) d)
            (MKCiphertext n d q) MKBFVOp
            (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) Unit)
          (pure ()) (fun i acc => acc.bind fun _ =>
            (ProbOracleComp.query (INDCPADQuery.eval MKBFVOp.add [i, i])).bind fun _ =>
              pure ()) j)
        ⟨[⟨0, 1, ct0⟩]⟩ = PMF.pure ((), st)
  | 0 => ⟨⟨[⟨0, 1, ct0⟩]⟩, rfl, fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl, ProbOracleComp.runWith_pure _ _ _⟩
  | j + 1 => by
    obtain ⟨st, hlen, hget, hrun⟩ :=
      run_mkDoubleLoop P C secretLaw auxLaw errorIntLaw pk sk b ct0 j
    have hj := hget j le_rfl
    have hm1 : (if j = 0 then (1 : Negacyclic (ZMod 2) d) else 0) +
        (if j = 0 then 1 else 0) = 0 := by
      cases j with
      | zero =>
        ext i
        simp only [↓reduceIte, Negacyclic.coeffs_add, Negacyclic.coeffs_one,
          Negacyclic.coeffs_zero, Pi.add_apply, Pi.zero_apply]
        split_ifs <;> decide
      | succ _ => simp
    refine ⟨⟨st.entries ++ [⟨0, 0, mkDoubleCt ct0 (j + 1)⟩]⟩, by simp [hlen], fun i hi => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · simp [hlen]
      · rw [List.getElem?_append_left (by omega : i < st.entries.length)]
        exact hget i (Nat.lt_succ_iff.mp hlt)
    · change ProbOracleComp.runWith _ (Bind.bind _ fun _ =>
          Bind.bind (ProbOracleComp.query _) fun _ => pure ()) _ = _
      rw [ProbOracleComp.runWith_bind, hrun]
      simp only [PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, indCPADOracle, mkBFVUncheckedScheme, List.mapM_cons,
        List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hj,
        List.map_cons, List.map_nil, add_zero, hm1, mkDoubleCt]

private theorem indCPADRealGame_mkBFVUnchecked_attack {n d q : ℕ} (hd : 0 < d) (k : ℕ)
    (hk : 1 ≤ k) (P : MKBFVFloodParams n d 2 q) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errorIntLaw.support, ∀ s_sm : ℤ, |s_sm| ≤ (n * P.smudgeBd : ℕ) →
      ZMod.modulusSwitch 2 ((((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - s_sm : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((((2 ^ k : ℕ) : ℤ) * (BFV.delta q 2 : ℤ) +
        ((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - s_sm : ℤ) : ZMod q) = 1)
    (b : Bool) :
    indCPADRealGame (mkBFVUncheckedScheme P C secretLaw auxLaw errorIntLaw) b
      (mkBFVAddWrapAttackAdv hd k) = PMF.pure b := by
  have hsw (s : Fin n → Negacyclic ℤ d) (a : Fin n → Negacyclic (ZMod q) d)
      (e : Negacyclic ℤ d) (hm : e ∈ errorIntLaw.support)
      (e_sm : Fin n → Negacyclic ℤ d) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ (P.smudgeBd : ℤ)) :
      let mb : Negacyclic (ZMod 2) d := if b then 1 else 0
      let ct0 : MKCiphertext n d q := ⟨a, ∑ i : Fin n, a i * castPoly (s i) +
        castPoly ((BFV.delta q 2 : ℤ) • BFV.plainLift mb + e)⟩
      let comb := mkCombine (mkDoubleCt ct0 k)
        fun i => mkPartial 1 (mkDoubleCt ct0 k) i (castPoly (s i)) (e_sm i)
      decide (ZMod.modulusSwitch 2 (comb.coeffs ⟨0, hd⟩) ≠ 0) = b := by
    intro mb ct0 comb
    have hsum : |(∑ i : Fin n, e_sm i).coeffs ⟨0, hd⟩| ≤ (n * P.smudgeBd : ℕ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e_sm ⟨0, hd⟩ fun i _ => hsm i ⟨0, hd⟩
    have hph : comb = castPoly (((2 ^ k : ℕ) : ℤ) • ((BFV.delta q 2 : ℤ) • BFV.plainLift mb + e) -
        ∑ i : Fin n, e_sm i) := by
      dsimp only [comb]
      rw [mkCombine_eq, phase_mkDoubleCt,
        show ct0.phase (fun i => castPoly (s i)) =
          castPoly ((BFV.delta q 2 : ℤ) • BFV.plainLift mb + e) by simp [ct0, MKCiphertext.phase],
        ← map_nsmul, Nat.cast_one, one_smul, map_sub]
      simp only [natCast_zsmul]
    have hcoeff : comb.coeffs ⟨0, hd⟩ =
        if b then ((((2 ^ k : ℕ) : ℤ) * (BFV.delta q 2 : ℤ) +
          ((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - (∑ i : Fin n, e_sm i).coeffs ⟨0, hd⟩ : ℤ) :
          ZMod q)
        else ((((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - (∑ i : Fin n, e_sm i).coeffs ⟨0, hd⟩ : ℤ) :
          ZMod q) := by
      rw [hph]
      cases b <;>
        simp only [mb, ↓reduceIte, Bool.false_eq_true, BFV.plainLift_zero,
          BFV.plainLift_one (by decide : 1 < 2), smul_zero, zero_add, castPoly,
          Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
          Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
          Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hcoeff]
    have hpair := he e hm _ hsum
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, hpair.1, hpair.2,
      not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true]
  unfold indCPADRealGame mkBFVAddWrapAttackAdv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, mkBFVUncheckedScheme, List.nil_append, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun e hm => ?_).trans (PMF.bind_const _ _)
  obtain ⟨st, _, hget, hrun⟩ := run_mkDoubleLoop P C secretLaw auxLaw errorIntLaw kp.pk kp.sk b _ k
  have hk_get := hget k le_rfl
  rw [ite_eq_right (by omega : k ≠ 0)] at hk_get
  change (ProbOracleComp.runWith (indCPADOracle (mkBFVUncheckedScheme P C secretLaw auxLaw
      errorIntLaw) kp.pk kp.sk b) _ _).bind _ = _
  rw [hrun, PMF.pure_bind]
  simp only [hk_get, ↓reduceIte, mkMultiCombineReal, PMF.piFin, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def, Fin.cons_zero]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun e_sm hsm => ?_).trans
    (PMF.bind_const _ _)
  exact congrArg PMF.pure (hsw kp.sk a e hm e_sm fun i p =>
    (mem_support_polyUniformPMF _ _ _).mp ((mem_support_piFintype_iff _ _).mp hsm i) p)

/-- Sharpness: removing the budget gate breaks `IND-CPA^D` on `mkBFVUncheckedScheme` with exact
advantage `1` in `1` legal decryption query (`Enc(0, 1)`, `k` self-additions with `1 ≤ k`,
`Dec(k)`), under full uniform masks and arbitrary `C`, `secretLaw`, and `auxLaw`, including active
smudging when `he` holds. -/
theorem indCPADAdvantage_mkBFVUnchecked_eq_one {n d q : ℕ} (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k)
    (P : MKBFVFloodParams n d 2 q) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errorIntLaw.support, ∀ s_sm : ℤ, |s_sm| ≤ (n * P.smudgeBd : ℕ) →
      ZMod.modulusSwitch 2 ((((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - s_sm : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((((2 ^ k : ℕ) : ℤ) * (BFV.delta q 2 : ℤ) +
        ((2 ^ k : ℕ) : ℤ) * e.coeffs ⟨0, hd⟩ - s_sm : ℤ) : ZMod q) = 1) :
    indCPADAdvantage (mkBFVUncheckedScheme P C secretLaw auxLaw errorIntLaw)
      (mkBFVAddWrapAttackAdv hd k) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_mkBFVUnchecked_attack hd k hk P C secretLaw auxLaw errorIntLaw he false,
    indCPADRealGame_mkBFVUnchecked_attack hd k hk P C secretLaw auxLaw errorIntLaw he true]
  simp [Game.advantage, Game.succProbability]

/-! ### 5. Witnesses -/

private def witBFVParams : MKBFVFloodParams 2 2 3 1048576 where
  hq := by decide
  ht := by decide
  b := 4
  ksLen := 5
  q_le_gadget := by decide
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  maxErrBd := 8192
  smudgeBd := 65536

private def witBFVMsg1 : MKBFVMsg witBFVParams := ⟨1, Negacyclic.ofCoeffs ![1, 2], by decide⟩
private def witBFVMsg2 : MKBFVMsg witBFVParams := ⟨1, Negacyclic.ofCoeffs ![2, 1], by decide⟩

-- Witness W1a (Budget-gated Multi-Key BFV): `n = 2, d = 2, t = 3, q = 2 ^ 20 = 1048576, C = {0}`,
-- `b = 4, ksLen = 5, maxErrBd = 8192, smudgeBd = 65536`; verifies `mul` (`3089`) then `add`
-- (`6179 ≤ 8192`), exact decryption recovery + `CloseTo` on `mul`, and `2`-query `IND-CPA^D`
-- statistical slack `2 * 2 * (2 * 8192) / (2 * 65536 + 1) < 1 / 2 < 1`.
private example :
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Fin 2 → Negacyclic (ZMod 1048576) 2 :=
      ![Negacyclic.ofCoeffs ![3, 1], Negacyclic.ofCoeffs ![5, 2]]
    let crsA : Fin 5 → Negacyclic (ZMod 1048576) 2 := fun k => Negacyclic.ofCoeffs ![(k.val + 1), 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let rks : Fin 2 → MKRelinKey 2 1048576 5 := fun i =>
      { bVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) 0 crsA fun _ => (1 : ℤ) • e).entries k).body
        dVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (s i)) crsA
            fun _ => (1 : ℤ) • e).entries k).body
        fVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (s i)) crsA
            fun _ => (1 : ℤ) • e).entries k).body }
    let pk : MKBFVPublicKey 2 2 1048576 5 C :=
      ⟨fun i => s i.val, fun i => s i.val, crsA, crsA, rks⟩
    let ct₁ : MKCiphertext 2 2 1048576 :=
      ⟨a, ∑ i : Fin 2, a i * castPoly (s i) +
        castPoly ((BFV.delta 1048576 3 : ℤ) • BFV.plainLift witBFVMsg1.msg + e)⟩
    let ct₂ : MKCiphertext 2 2 1048576 :=
      ⟨a, ∑ i : Fin 2, a i * castPoly (s i) +
        castPoly ((BFV.delta 1048576 3 : ℤ) • BFV.plainLift witBFVMsg2.msg + e)⟩
    let A : INDCPADAdversary (Option (MKBFVMsg witBFVParams))
        (Option (ℕ × MKCiphertext 2 2 1048576)) (MKBFVPublicKey 2 2 1048576 5 C) MKBFVOp
        (Option (Negacyclic (ZMod 1048576) 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witBFVMsg1) (some witBFVMsg2))
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witBFVMsg2) (some witBFVMsg1))
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKBFVOp.mul [0, 1])
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKBFVOp.add [2, 2])
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 2)
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 3)
        return true
    mkBFVStepBudget witBFVParams .mul [1, 1] = some 3089 ∧
    mkBFVStepBudget witBFVParams .add [3089, 3089] = some 6179 ∧
    (∃ xm bm ctm,
      mkBFVEvalPlain witBFVParams .mul [some witBFVMsg1, some witBFVMsg2] = some xm ∧
      mkBFVEvalCt witBFVParams pk .mul [some (1, ct₁), some (1, ct₂)] = some (bm, ctm) ∧
      (∀ y ∈ ((mkBFVScheme witBFVParams C law law law).dec s (some (bm, ctm))).support,
        ∃ comb coins, y = some (comb, coins) ∧
          BFV.decrypt 3 0 ⟨0, comb⟩ = witBFVMsg1.msg * witBFVMsg2.msg) ∧
      CloseTo ((mkBFVScheme witBFVParams C law law law).dec s (some (bm, ctm)))
        (mkBFVIdealDec witBFVParams C pk (some xm))
        ((((2 * xm.errBd : ℕ) : ℝ≥0) / (2 * witBFVParams.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) ∧
    2 * (2 : ℝ≥0) * (((2 : ℝ≥0) * witBFVParams.maxErrBd) /
      (2 * witBFVParams.smudgeBd + 1 : ℝ≥0)) < 1 / 2 ∧
    indCPADAdvantage (mkBFVScheme witBFVParams C law law law) A ≤
      indCPADSimAdvantage (mkBFVScheme witBFVParams C law law law)
        (mkBFVIdealDec witBFVParams C) A +
      2 * (2 : ℝ≥0) * (((2 : ℝ≥0) * witBFVParams.maxErrBd) /
        (2 * witBFVParams.smudgeBd + 1 : ℝ≥0)) := by
  intro C law s a crsA e rks pk ct₁ ct₂ A
  have hC : C ≠ Finset.univ := by decide
  have he : ∀ p : Fin 2, |e.coeffs p| ≤ (1 : ℤ) := fun p => by fin_cases p <;> decide
  have hpk : ValidMKBFVKeys witBFVParams pk s :=
    ⟨fun i p => by fin_cases i <;> fin_cases p <;> decide,
     s, fun i p => by fin_cases i <;> fin_cases p <;> decide,
     fun i => ⟨fun _ => e, fun _ => e, fun _ => e,
       isMKRelinKey_of_kskEncrypt 1 4 crsA crsA (castPoly (s i)) (castPoly (s i)) _ _ _,
       fun _ => he, fun _ => he, fun _ => he⟩⟩
  have hvp := validMKBFVPair_eval witBFVParams (pk := pk) (s := s) hpk .mul
    [some witBFVMsg1, some witBFVMsg2] [some (1, ct₁), some (1, ct₂)]
    (.cons ⟨rfl, e, by simp [ct₁, MKCiphertext.phase], he⟩
      (.cons ⟨rfl, e, by simp [ct₂, MKCiphertext.phase], he⟩ .nil))
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 2 := fun _ => by
    have hqt (q : INDCPADQuery (Option (MKBFVMsg witBFVParams)) MKBFVOp) :=
      ProbOracleComp.isCostBounded_query
        (spec := indCPADSpec (Option (MKBFVMsg witBFVParams))
          (Option (ℕ × MKCiphertext 2 2 1048576)) MKBFVOp
          (Option (Negacyclic (ZMod 1048576) 2 × ((i : C) → Negacyclic ℤ 2)))) decQueryCost q
    simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec] using
      (hqt (INDCPADQuery.enc (some witBFVMsg1) (some witBFVMsg2))).bind fun _ =>
      (hqt (INDCPADQuery.enc (some witBFVMsg2) (some witBFVMsg1))).bind fun _ =>
      (hqt (INDCPADQuery.eval MKBFVOp.mul [0, 1])).bind fun _ =>
      (hqt (INDCPADQuery.eval MKBFVOp.add [2, 2])).bind fun _ =>
      (hqt (INDCPADQuery.dec 2)).bind fun _ =>
      (hqt (INDCPADQuery.dec 3)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hmul_step : mkBFVStepBudget witBFVParams .mul [1, 1] = some 3089 := by
    simp [mkBFVStepBudget, mkBFVRawStepBudget, mkBFVAdmissibleMeta, mkBFVMulNoiseBound,
      mkBFVTensorNoiseBound, mkRelinNoiseBound, witBFVParams]
  refine ⟨hmul_step, by decide, ?_, by norm_num [witBFVParams],
    by simpa only [Nat.cast_ofNat] using
      indCPADAdvantage_mkBFVScheme_le witBFVParams C hC law law law hlaw hlaw hlaw hlaw A hq⟩
  have hms : mkBFVEvalPlain witBFVParams .mul [some witBFVMsg1, some witBFVMsg2] =
      some ⟨3089, witBFVMsg1.msg * witBFVMsg2.msg, (mkBFVStepBudget_some_iff.mp hmul_step).2⟩ := by
    dsimp only [mkBFVEvalPlain]
    split
    · next b hs =>
      rw [show witBFVMsg1.errBd = 1 from rfl, show witBFVMsg2.errBd = 1 from rfl, hmul_step] at hs
      cases hs
      rfl
    · next hs =>
      rw [show witBFVMsg1.errBd = 1 from rfl, show witBFVMsg2.errBd = 1 from rfl, hmul_step] at hs
      cases hs
  cases hc : mkBFVEvalCt witBFVParams pk .mul [some (1, ct₁), some (1, ct₂)] with
  | none =>
    rw [hms, hc] at hvp
    exact hvp.elim
  | some bc =>
    obtain ⟨_, v, hph, hv⟩ := hms ▸ hc ▸ hvp
    have hdec := mkBFVScheme_dec_exact_and_closeTo_ideal witBFVParams C
      law law law pk s _ bc.1 bc.2 v hph hv
    exact ⟨_, bc.1, bc.2, hms, rfl, hdec.1, hdec.2 hC⟩

-- Witness W1b (Exact `Adv = 1` unchecked Multi-Key BFV attack under active smudging):
-- `n = 2, d = 2, t = 2, q = 127, b = 7, ksLen = 1, freshErrBd = 1, maxErrBd = 1, smudgeBd = 5`,
-- `C = {0}`, uniform `±1` secret/aux/error laws, and `k = 7` self-additions (`2 ^ 7 = 128 ≡ 1`
-- mod `127`): fresh encryptions are admissible (`mkBFVAdmissibleMeta P 1 = true`), `add 0 0` is
-- rejected, and `mkBFVAddWrapAttackAdv _ 7` wins with exact `indCPADAdvantage = 1`.
private example :
    let P : MKBFVFloodParams 2 2 2 127 := ⟨by decide, by decide, 7, 1, by decide, 1, 1, 1, 1, 1, 5⟩
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    mkBFVAdmissibleMeta P 1 = true ∧
    mkBFVStepBudget P .add [1, 1] = none ∧
    DecQueryBounded (mkBFVAddWrapAttackAdv (n := 2) (d := 2) (q := 127) (ksLen := 1) (C := C)
      (by decide) 7) 1 ∧
    indCPADAdvantage (mkBFVUncheckedScheme P C law law law)
      (mkBFVAddWrapAttackAdv (by decide) 7) = 1 := by
  intro P C law
  refine ⟨by decide, by decide, decQueryBounded_mkBFVAddWrapAttackAdv (by decide) 7,
    indCPADAdvantage_mkBFVUnchecked_eq_one (by decide) 7 (by decide) P C law law law
      fun e he s_sm hsm => ?_⟩
  have he0 := (mem_support_polyUniformPMF 2 1 e).mp he ⟨0, by decide⟩
  have hbd : |e.coeffs ⟨0, by decide⟩ - s_sm| ≤ (11 : ℕ) := by
    have hsm' : |s_sm| ≤ (10 : ℤ) := by simpa [P] using hsm
    have := abs_sub (e.coeffs ⟨0, by decide⟩) s_sm
    omega
  constructor
  · have h := Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq (Q := 127) (q := 2)
      (m := (0 : ZMod 2)) (e := e.coeffs ⟨0, by decide⟩ - s_sm) hbd (by decide)
    have hcast : ((((2 ^ 7 : ℕ) : ℤ) * e.coeffs ⟨0, by decide⟩ - s_sm : ℤ) : ZMod 127) =
        ((((127 / 2 : ℕ) : ℤ) * ((0 : ZMod 2).val : ℤ) +
          (e.coeffs ⟨0, by decide⟩ - s_sm) : ℤ) : ZMod 127) := by
      push_cast
      rw [show (128 : ZMod 127) = 1 by decide]
      simp [ZMod.val_zero]
    rw [hcast]
    exact h
  · have h := Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq (Q := 127) (q := 2)
      (m := (1 : ZMod 2)) (e := e.coeffs ⟨0, by decide⟩ - s_sm) hbd (by decide)
    have hcast : ((((2 ^ 7 : ℕ) : ℤ) * (BFV.delta 127 2 : ℤ) +
          ((2 ^ 7 : ℕ) : ℤ) * e.coeffs ⟨0, by decide⟩ - s_sm : ℤ) : ZMod 127) =
        ((((127 / 2 : ℕ) : ℤ) * ((1 : ZMod 2).val : ℤ) +
          (e.coeffs ⟨0, by decide⟩ - s_sm) : ℤ) : ZMod 127) := by
      push_cast
      rw [show (128 : ZMod 127) = 1 by decide, show (8064 : ZMod 127) = 63 by decide]
      simp [ZMod.val_one]
      ring
    rw [hcast]
    exact h

-- Witness W2 (`C = ∅`, `q_D = 0` boundary, `neg`, and rejection): empty corrupt coalition with
-- zero decryption queries collapses the statistical slack to `0`, `mkBFVStepBudget` admits `neg`
-- with `q % t = 1` wrap noise and rejects error budgets above `P.maxErrBd`.
private example :
    let C : Finset (Fin 2) := ∅
    let law := polyUniformPMF 2 1
    let A : INDCPADAdversary (Option (MKBFVMsg witBFVParams))
        (Option (ℕ × MKCiphertext 2 2 1048576)) (MKBFVPublicKey 2 2 1048576 5 C) MKBFVOp
        (Option (Negacyclic (ZMod 1048576) 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    mkBFVStepBudget witBFVParams .neg [1] = some 2 ∧
    mkBFVStepBudget witBFVParams .add [6000, 6000] = none ∧
    indCPADAdvantage (mkBFVScheme witBFVParams C law law law) A ≤
      indCPADSimAdvantage (mkBFVScheme witBFVParams C law law law)
        (mkBFVIdealDec witBFVParams C) A + 0 := by
  intro C law A
  have hC : C ≠ Finset.univ := by decide
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨by decide, by decide, ?_⟩
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_mkBFVScheme_le witBFVParams C hC law law law hlaw hlaw hlaw hlaw A hq

end Cslib.Crypto.RLWE.MultiKey
