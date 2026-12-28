/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.AdditiveIndCPAD

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Tactic.SuppCases

/-!
# Single-Honest-Party Statistical Simulation for Collective-PK Additive Threshold BFV

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
full-coalition necessity for 1-round collective-public-key additive `n`-of-`n` threshold leveled BFV
over `Negacyclic (ZMod q) d` for **arbitrary** positive ciphertext modulus `q` (including
power-of-two `q = 2 ^ k`, with no `q.Prime` requirement, no `n!`, and no `(n!) ^ 2` noise or
smudging blowup). Background: threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], exact BFV homomorphic arithmetic
[FanVercauteren2012], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party additive BFV flooding** (`bfvAdditiveDecPMF`, `bfvAdditiveIdealDecPMF`,
   `bfvAdditiveDecPMF_exact`, `closeTo_bfvAdditiveDec_ideal`): pairs the combined noisy BFV phase
   with corrupt parties' smudging coins `(e_sm i)_{i ∈ C}`. For any proper corrupt coalition
   `C ≠ Finset.univ`, `closeTo_additiveFlood_of_eq` yields `CloseTo` distance
   `d * B_e / (2 * B_sm + 1)` with no wrap-around guard, while `bfv_decrypt_correct` gives exact
   recovery of `m` under `2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q`.
2. **Leveled collective-PK additive BFV `IND-CPA^D` scheme and bounds** (`additiveBFVAdmissible`,
   `AdditiveBFVMsg`, `additiveBFVRawStep`, `additiveBFVStep`, `additiveBFVEvalPlain`,
   `additiveBFVEvalCt`, `bfvAdditiveScheme`, `bfvAdditiveIdealDec`,
   `ValidAdditiveBFVPair`, `validAdditiveBFVPair_eval`,
   `bfvAdditiveScheme_dec_exact_and_closeTo_ideal`, `indCPADAdvantage_bfvAdditiveScheme_le`):
   reuses `AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `additiveRLWEKeyGen`, and
   `ValidAdditiveRLWEKeys` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveIndCPAD.lean`; key generation
   samples bounded additive shares `s`, builds the 1-round `collectivePK`, and draws `rlk` from
   `kskLaw`; encryption uses purely `pk.pk` via `PublicKey.encryptDet 1` (never touching `sk`);
   evaluation supports `add`, `sub`, `neg` (tracking BFV `q % t` wrap noise), and relinearized
   `BFV.mul`.
3. **Full-coalition necessity bound** (`bfvAdditiveFullCoalitionDistinguisher`,
   `decQueryBounded_bfvAdditiveFullCoalitionDistinguisher`,
   `indCPADAdvantage_bfvAdditive_fullCoalition_eq_one`): when `C = Finset.univ` and
   `x₀.msg ≠ x₁.msg`, summing the exposed shares recovers `x.msg` from a challenge ciphertext
   with exact advantage `1` in `0` decryption queries (requiring no `hrlkErr` bound).

## Scope

* `indCPADAdvantage_bfvAdditiveScheme_le` is the statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBFVIndCPAD.lean`), not an end-to-end
  computational `IND-CPA^D` theorem. `enc` exposes `x.errBd` and the `Option` tag in the clear;
  an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to equal
  public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on
  `collectivePK`, `PublicKey.encryptDet`, and `rlk` given corrupt shares.
* Each decryption query returns `(comb, corrupt smudging coins on C)` rather than individual honest
  partial decryptions; for transcript-level simulation including honest partials, see
  `partialDecrypt_multi_closeTo` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`.
* `closeTo_bfvAdditiveDec_ideal` holds without a wrap-around guard because `bfvAdditiveDecPMF`
  outputs modulo `q`.
* Key generation samples bounded integer shares `s : Fin n → Negacyclic ℤ d`, uniform mask `a`,
  bounded key errors `e_pk : Fin n → Negacyclic ℤ d`, and `rlk` from `kskLaw` for
  `(∑ i, s i) ^ 2 → ∑ i, s i`. Static semi-honest corruptions only; distributed key-generation
  transcript simulation, active security, and adaptive corruptions are out of scope.
* `indCPADAdvantage_bfvAdditiveScheme_le` reuses `indCPADAdvantage_option_le` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean` directly.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveIdealDecPMF`: real and plaintext-only flooded additive
  `n`-of-`n` threshold BFV decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveBFVMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVEvalCt`: admissibility predicate, message bundle,
  and leveled `{add, sub, neg, mul}` evaluation (reusing `AdditiveRLWEParams` and
  `AdditiveRLWEParams.freshErrBd` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidAdditiveBFVPair`: collective-PK additive threshold BFV
  `ApproxHEScheme`, ideal simulator, and tracked ciphertext invariant (reusing
  `additiveRLWEKeyGen 1` and `ValidAdditiveRLWEKeys 1` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveFullCoalitionDistinguisher`: `0`-decryption-query
  distinguisher witnessing necessity of `C ≠ Finset.univ`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bfvAdditiveDec_ideal`: exact `BFV.decrypt` recovery and
  single-honest-party statistical simulation over arbitrary modulus `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.validAdditiveBFVPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvAdditiveScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvAdditiveScheme_le`: invariant preservation,
  paired exact decryption and flooding simulation, and adaptive `IND-CPA^D` statistical-simulation
  bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bfvAdditiveFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvAdditive_fullCoalition_eq_one`: exact
  full-coalition `IND-CPA^D` advantage `1` with `0` decryption queries.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS vol. 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS vol. 10991,
  pp. 565–596, Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Single-Honest-Party Additive BFV Flooding -/

/-- Real flooded additive `n`-of-`n` threshold BFV decryption: draws independent uniform smudging
polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`, combines all `n` shares
via `combine Finset.univ` of `bfvPartial`, and outputs the combined noisy phase modulo `q` paired
with the corrupt parties' smudging coins `(e_sm i)_{i ∈ C}`. -/
@[expose] noncomputable def bfvAdditiveDecPMF {d q n : ℕ} (C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (combine Finset.univ ct fun i => bfvPartial ct (shares i) (e_sm i), fun i => e_sm i.val)

/-- Ideal plaintext-only flooded additive `n`-of-`n` threshold BFV decryption: outputs
`castPoly (BFV.delta q t • BFV.plainLift m - ∑ i, e_sm i)` paired with `(e_sm i)_{i ∈ C}`,
independent of the shares and ciphertext error. -/
@[expose] noncomputable def bfvAdditiveIdealDecPMF (t q : ℕ) {d n : ℕ} (C : Finset (Fin n))
    (B_sm : ℕ) (m : Negacyclic (ZMod t) d) :
    PMF (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m - ∑ i : Fin n, e_sm i), fun i => e_sm i.val)

/-- Exact threshold BFV plaintext recovery for every output supported by `bfvAdditiveDecPMF`:
`BFV.decrypt t 0 ⟨0, comb⟩` recovers `m` whenever
`2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem bfvAdditiveDecPMF_exact {d t q n B_e B_sm : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (shares : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, shares i = s) (C : Finset (Fin n))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hq : 2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q)
    {comb : Negacyclic (ZMod q) d} {coins : (i : C) → Negacyclic ℤ d}
    (hy : (comb, coins) ∈ (bfvAdditiveDecPMF C B_sm shares ct).support) :
    BFV.decrypt t 0 ⟨0, comb⟩ = m := by
  supp_cases hy [bfvAdditiveDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  rw [← hcomb]
  exact bfv_decrypt_correct s shares hs ct m e e_sm hphase he
    (fun i l => (mem_support_polyUniformPMF d B_sm (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i) l) hq

/-- Single-honest-party additive BFV flooding: for any proper corrupt coalition `C ≠ Finset.univ`,
real and ideal decryption distributions are `CloseTo` within `d * B_e / (2 * B_sm + 1)` over
arbitrary modulus `q` with no wrap-around guard. -/
theorem closeTo_bfvAdditiveDec_ideal {d t q n B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (shares : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, shares i = s) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)) :
    CloseTo (bfvAdditiveDecPMF C B_sm shares ct) (bfvAdditiveIdealDecPMF t q C B_sm m)
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  simpa only [bfvAdditiveDecPMF, bfvAdditiveIdealDecPMF, one_smul] using
    closeTo_additiveFlood_of_eq C hC 1 ((BFV.delta q t : ℤ) • BFV.plainLift m) e he
      (fun e_sm => combine Finset.univ ct fun i => bfvPartial ct (shares i) (e_sm i))
      castPoly fun e_sm _ => by
        have hc := combine_scaled_eq Finset.univ 1 s shares hs ct e_sm
        simpa only [bfvPartial, partialScaled, one_smul, hphase, ← map_sub] using hc

/-! ### 2. Leveled Collective-PK Additive Threshold BFV Scheme -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the additive BFV
no-wrap guard required by `bfv_decrypt_correct`. -/
@[expose] def additiveBFVAdmissible (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (errBd + n * P.smudgeBd) + (q % t) * (t - 1)) < q)

/-- BFV plaintext message tagged with an admissible tracked `ℓ_∞` error budget. -/
structure AdditiveBFVMsg (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n) where
  /-- Public tracked `ℓ_∞` ciphertext error budget. -/
  errBd : ℕ
  /-- Underlying BFV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and additive BFV no-wrap admissibility guard. -/
  admissible : additiveBFVAdmissible t P errBd = true

instance {d t q n : ℕ} {P : AdditiveRLWEParams d q n} : DecidableEq (AdditiveBFVMsg t P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨ea, ma, _⟩ := a
    obtain ⟨eb, mb, _⟩ := b
    simp only [AdditiveBFVMsg.mk.injEq]

/-- Raw error-budget transition before admissibility gating (`q % t` wrap noise on `add`, `sub`,
and `neg`, and `BFV.mulNoise` under combined secret bound `n * P.secretBd` on `mul`). -/
@[expose] def additiveBFVRawStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .sub, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .neg, [b₁] => some (b₁ + q % t)
  | .mul, [b₁, b₂] => some (BFV.mulNoise d t q P.b P.ksLen P.kskBd (n * P.secretBd) b₁ b₂)
  | _, _ => none

/-- Admissibility-gated error-budget transition for `AdditiveRLWEOp`. -/
@[expose] def additiveBFVStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  (additiveBFVRawStep t P op inputs).filter (additiveBFVAdmissible t P)

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped admissible messages. -/
@[expose] def additiveBFVEvalPlain (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List (Option (AdditiveBFVMsg t P))) :
    Option (AdditiveBFVMsg t P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : additiveBFVStep t P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .sub, [some x₁, some x₂] =>
      match h : additiveBFVStep t P .sub [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg - x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : additiveBFVStep t P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : additiveBFVStep t P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the same `additiveBFVStep` gate as
`additiveBFVEvalPlain`. -/
@[expose] def additiveBFVEvalCt (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (op : AdditiveRLWEOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBFVStep t P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .sub, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBFVStep t P .sub [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ - c₂))
  | .neg, [some (b₁, c₁)] =>
      (additiveBFVStep t P .neg [b₁]).map fun b =>
        (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBFVStep t P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (BFV.mul t P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Budget-gated collective-PK additive `n`-of-`n` threshold BFV `ApproxHEScheme` for corrupt
coalition `C`: `enc` uses purely `pk.pk` via `PublicKey.encryptDet 1`. -/
@[expose] noncomputable def bfvAdditiveScheme (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (AdditiveBFVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      AdditiveRLWEOp (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) where
  keyGen := additiveRLWEKeyGen 1 P C secretLaw pkErrLaw rlkErrLaw
  enc pk _sk msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        uLaw.bind fun u =>
          encErrLaw.bind fun e₀ =>
            encErrLaw.map fun e₁ =>
              some (x.errBd, PublicKey.encryptDet 1 pk.pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)))
  evalPlain := additiveBFVEvalPlain t P
  evalCt := additiveBFVEvalCt t P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) => (bfvAdditiveDecPMF C P.smudgeBd (fun i => castPoly (sk i)) lct).map some

/-- Plaintext-only ideal decryption simulator for `bfvAdditiveScheme`. -/
@[expose] noncomputable def bfvAdditiveIdealDec (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (_pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (msg : Option (AdditiveBFVMsg t P)) :
    PMF (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (bfvAdditiveIdealDecPMF t q C P.smudgeBd x.msg).map some

/-- Tracked phase-error invariant pairing an optional admissible BFV message with an optional
budget-tagged ciphertext under the combined secret `∑ i, s i`. -/
@[expose] def ValidAdditiveBFVPair (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (AdditiveBFVMsg t P))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ v : Negacyclic ℤ d,
        BFV.PhaseRel t (castPoly (∑ i : Fin n, s i)) lct (BFV.plainLift x.msg) v ∧
        ∀ l : Fin d, |v.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem abs_sum_shares_le {d n B : ℕ} (s : Fin n → Negacyclic ℤ d)
    (hs : ∀ i : Fin n, ∀ l : Fin d, |(s i).coeffs l| ≤ (B : ℤ)) (l : Fin d) :
    |(∑ i : Fin n, s i).coeffs l| ≤ ((n * B : ℕ) : ℤ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ s l (fun i _ => hs i l)

private theorem validAdditiveBFVPair_eval_unary (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (s : Fin n → Negacyclic ℤ d) (op : AdditiveRLWEOp)
    (x : AdditiveBFVMsg t P) (b₁ : ℕ) (c₁ : Ciphertext d q)
    (h1 : ValidAdditiveBFVPair t P s (some x) (some (b₁, c₁))) :
    ValidAdditiveBFVPair t P s (additiveBFVEvalPlain t P op [some x])
      (additiveBFVEvalCt t P (C := (∅ : Finset (Fin n))) ⟨fun _ => 0, 0, ⟨fun _ => 0⟩⟩
        op [some (b₁, c₁)]) := by
  rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
  cases op <;> dsimp only [additiveBFVEvalPlain, additiveBFVEvalCt] <;> try trivial
  split
  · next b hs =>
    cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
    have h0 := BFV.phase_sub_noise_le (B₁ := 0) (B₂ := x.errBd)
      (castPoly (∑ i : Fin n, s i)) 0 c₁ 0 x.msg 0 v₁
      (by simp) hp₁ (by simp) hv₁
    have hneg_eq : (0 : Ciphertext d q) - c₁ = (-1 : ZMod q) • c₁ := by
      ext <;> simp
    rw [hneg_eq] at h0
    simp only [zero_sub, zero_add] at h0
    simpa only [hs, Option.map_some, ValidAdditiveBFVPair, RLWE.materializeCiphertext_eq,
      true_and] using ⟨_, h0.1, h0.2⟩
  · next hs => simp only [hs, Option.map_none, ValidAdditiveBFVPair]

/-! ### 3. Preservation, Exact Decryption, Simulation, and Full-Coalition Separation -/

/-- Preservation of `ValidAdditiveBFVPair` across all operations in `AdditiveRLWEOp`. -/
theorem validAdditiveBFVPair_eval (t : ℕ) {d q n : ℕ} [NeZero t] {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (hpk : ValidAdditiveRLWEKeys 1 P pk s) (op : AdditiveRLWEOp)
    (ms : List (Option (AdditiveBFVMsg t P))) (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdditiveBFVPair t P s) ms cts) :
    ValidAdditiveBFVPair t P s
      (additiveBFVEvalPlain t P op ms) (additiveBFVEvalCt t P pk op cts) := by
  have : NeZero q := ⟨P.hq.ne'⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x bc
    rcases bc with ⟨b₁, c₁⟩
    have hu := validAdditiveBFVPair_eval_unary t P s op x b₁ c₁ h1
    cases op <;> simpa only [additiveBFVEvalPlain, additiveBFVEvalCt] using hu
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ bc₁ bc₂
    rcases bc₁ with ⟨b₁, c₁⟩
    rcases bc₂ with ⟨b₂, c₂⟩
    rcases h1 with ⟨rfl, v₁, hp₁, hv₁⟩
    rcases h2 with ⟨rfl, v₂, hp₂, hv₂⟩
    cases op <;> dsimp only [additiveBFVEvalPlain, additiveBFVEvalCt] <;> first | trivial | split
    · next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simpa only [hs, Option.map_some, ValidAdditiveBFVPair, RLWE.materializeCiphertext_eq,
        true_and] using ⟨_, BFV.phase_add_noise_le _ c₁ c₂ x₁.msg x₂.msg v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidAdditiveBFVPair]
    · next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simpa only [hs, Option.map_some, ValidAdditiveBFVPair, RLWE.materializeCiphertext_eq,
        true_and] using ⟨_, BFV.phase_sub_noise_le _ c₁ c₂ x₁.msg x₂.msg v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidAdditiveBFVPair]
    · next b hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some, ValidAdditiveBFVPair, RLWE.materializeCiphertext_eq, true_and]
      by_cases h1 : ((1 : ℕ) : ZMod q) = 0
      · have hq1 : q = 1 := Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h1)
        subst hq1
        exact ⟨0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
      · obtain ⟨hs_bd, _, e_rlk, hrlk, herlk⟩ := hpk
        exact BFV.mul_phaseRel_le P.b P.ksLen P.kskBd (n * P.secretBd) x₁.errBd x₂.errBd
          P.q_le_gadget (∑ i : Fin n, s i) (abs_sum_shares_le s (hs_bd h1)) pk.rlk e_rlk
          (by simpa only [Nat.cast_one, one_smul] using hrlk) herlk
          ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩
    · next hs => simp only [hs, Option.map_none, ValidAdditiveBFVPair]
  · cases op <;> simp only [additiveBFVEvalPlain, additiveBFVEvalCt, ValidAdditiveBFVPair]

/-- Paired exact decryption and single-honest-party statistical simulation for
`bfvAdditiveScheme.dec`: every supported output `(comb, coins)` recovers `x.msg` exactly via
`BFV.decrypt t 0 ⟨0, comb⟩`, and whenever `C ≠ Finset.univ`, real and ideal decryption
distributions are `CloseTo` within `d * x.errBd / (2 * P.smudgeBd + 1)`. -/
theorem bfvAdditiveScheme_dec_exact_and_closeTo_ideal (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (pk : AdditiveRLWEPublicKey d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d)
    (x : AdditiveBFVMsg t P) (b : ℕ) (lct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly (∑ i : Fin n, sk i)) lct (BFV.plainLift x.msg) v)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (x.errBd : ℤ)) :
    (∀ out ∈ ((bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
        (some (b, lct))).support,
      ∃ comb coins, out = some (comb, coins) ∧ BFV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (C ≠ Finset.univ →
      CloseTo ((bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
          (some (b, lct)))
        (bfvAdditiveIdealDec t P C pk (some x))
        ((((d * x.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have hsum : ∑ i : Fin n, castPoly (q := q) (sk i) = castPoly (∑ i : Fin n, sk i) :=
    (map_sum _ _ _).symm
  refine ⟨fun out hout => ?_, fun hC => ?_⟩
  · dsimp only [bfvAdditiveScheme] at hout
    supp_cases hout with ⟨⟨comb, coins⟩, hy, rfl⟩
    exact ⟨comb, coins, rfl, bfvAdditiveDecPMF_exact _ _ hsum C lct x.msg v hph hv
      (of_decide_eq_true x.admissible).2.2 hy⟩
  · exact (closeTo_bfvAdditiveDec_ideal _ _ hsum C hC lct x.msg v hph hv).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-PK additive `n`-of-`n`
threshold BFV for any proper corrupt coalition `C ≠ Finset.univ` and arbitrary positive modulus
`q`: `indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * (d * P.maxErrBd / (2 * P.smudgeBd + 1))`. This is a statistical-simulation step; see
`## Scope`. -/
theorem indCPADAdvantage_bfvAdditiveScheme_le (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (hrlkErr : P.ksLen ≠ 0 → ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (AdditiveBFVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw) A ≤
      indCPADSimAdvantage (bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
        (bfvAdditiveIdealDec t P C) A +
        2 * (q_D : ℝ≥0) * (((d * P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_option_le (bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    (bfvAdditiveIdealDec t P C) (ValidAdditiveRLWEKeys 1 P) (ValidAdditiveBFVPair t P)
    AdditiveBFVMsg.errBd d P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun _ hkp => validAdditiveRLWEKeys_of_mem_support 1 P C secretLaw pkErrLaw rlkErrLaw
      (fun _ _ => hs) (fun _ _ => hpkErr) (fun h _ => hrlkErr h) hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun pk s x _ hkeys hct => by
      dsimp only [bfvAdditiveScheme] at hct
      supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
      obtain ⟨hs_bd, ⟨a, e_pk, hpk_eq, he_pk⟩, _⟩ := hkeys
      by_cases h1 : ((1 : ℕ) : ZMod q) = 0
      · have hq1 : q = 1 := Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h1)
        subst hq1
        exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
      · have hcoll := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk u e₀ e₁
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)) _ (fun _ => rfl) (hs_bd h1) he_pk
          (hu u hu_mem) (hencErr e₀ he₀_mem) (hencErr e₁ he₁_mem)
        rw [← hpk_eq] at hcoll
        refine ⟨rfl, _, ?_,
          fun l => (hcoll.2 l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
        rw [BFV.PhaseRel, map_add, add_comm]
        simpa only [Nat.cast_one, one_smul] using hcoll.1)
    (fun _ _ op ms cts hpk h => validAdditiveBFVPair_eval t P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x ⟨eb, lct⟩ _ hvp => by
      obtain ⟨_, v, hph, hv⟩ := hvp
      exact (bfvAdditiveScheme_dec_exact_and_closeTo_ideal t P C secretLaw pkErrLaw uLaw encErrLaw
        rlkErrLaw pk sk x eb lct v hph hv).2 hC)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-! ### 4. Full-Coalition Necessity Bound -/

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ`: sums the
exposed shares directly, queries `Enc(x₀, x₁)`, computes `BFV.decrypt t 0 ⟨0, c.phase s⟩`, and
checks equality with `x₁.msg`. -/
@[expose] def bfvAdditiveFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : AdditiveBFVMsg t P) :
    INDCPADAdversary (Option (AdditiveBFVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) :=
  additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares
    (fun ph => BFV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `bfvAdditiveFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bfvAdditiveFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : AdditiveBFVMsg t P) :
    DecQueryBounded (bfvAdditiveFullCoalitionDistinguisher t P C x₀ x₁) 0 :=
  decQueryBounded_additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares _ x₀ x₁
    x₁.msg

/-- Full-coalition necessity bound: when `C = Finset.univ` and `x₀.msg ≠ x₁.msg`, the
`0`-decryption-query distinguisher `bfvAdditiveFullCoalitionDistinguisher` wins `IND-CPA^D`
against `bfvAdditiveScheme` with exact advantage `1` (requiring no `hrlkErr` bound, guarding
`hs`/`hpkErr`/`hu` on `n ≠ 0 →`, and needing no primality condition on `q`). -/
theorem indCPADAdvantage_bfvAdditive_fullCoalition_eq_one (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : AdditiveBFVMsg t P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (bfvAdditiveFullCoalitionDistinguisher t P C x₀ x₁) = 1 :=
  indCPADAdvantage_additiveCollective_eq_one 1 P C hC
    (bfvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw rfl
    (fun x => (BFV.delta q t : ℤ) • BFV.plainLift x.msg) AdditiveBFVMsg.errBd (fun _ _ _ => rfl)
    (fun ph => BFV.decrypt t 0 ⟨0, ph⟩) AdditiveBFVMsg.msg
    (fun hn _ => hs hn) (fun hn _ => hpkErr hn) (fun hn _ => hu hn) (fun _ => hencErr) x₀ x₁ hne
    fun x _ _ e B hB hph he => by
      have hx := of_decide_eq_true x.admissible
      have hbudget : 2 * (t * B + (q % t) * (t - 1)) < q :=
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left t
          (hB.trans (hx.1.trans (Nat.le_add_right _ _)))) _)).trans_lt hx.2.2
      exact BFV.decrypt_correct_of_nat_bound 0 _ x.msg e (by
        rw [Ciphertext.phase, mul_zero, sub_zero]
        simpa only [Nat.cast_one, one_smul] using hph) he hbudget

/-! ### 5. Concrete Non-Degenerate Witnesses -/

private def witAdditiveBFVParams : AdditiveRLWEParams 2 (2 ^ 40) 2 where
  hq := by norm_num
  b := 8
  ksLen := 5
  q_le_gadget := by norm_num
  secretBd := 1
  pkErrBd := 1
  uBd := 1
  encErrBd := 1
  kskBd := 1
  maxErrBd := 4000
  smudgeBd := 1000000

private def witAdditiveBFVMsg1 : AdditiveBFVMsg 5 witAdditiveBFVParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [additiveBFVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAdditiveBFVParams]⟩

private def witAdditiveBFVMsg2 : AdditiveBFVMsg 5 witAdditiveBFVParams :=
  ⟨9, Negacyclic.ofCoeffs ![2, 1],
    by norm_num [additiveBFVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAdditiveBFVParams]⟩

private theorem witAdditiveBFV_mul_step :
    additiveBFVStep 5 witAdditiveBFVParams .mul [9, 9] = some 3308 := by
  rw [additiveBFVStep, additiveBFVRawStep, Option.filter_eq_some_iff]
  refine ⟨congrArg some ?_, by norm_num [additiveBFVAdmissible, AdditiveRLWEParams.freshErrBd,
    PublicKey.pkNoiseBound, witAdditiveBFVParams]⟩
  dsimp only [BFV.mulNoise, BFV.tensorNoiseBound, BFV.scaledProdNoiseBound, witAdditiveBFVParams]
  norm_num
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

-- W1a (steps): non-prime power-of-two `q = 2 ^ 40` (`q % 5 = 1`), `t = 5, d = 2, n = 2`: verifies
-- `add` (`19`), `sub` (`19`), `neg` (`10`), `mul` (`3308`), and admissibility rejection.
private example :
    ¬ Nat.Prime (2 ^ 40) ∧
    additiveBFVStep 5 witAdditiveBFVParams .add [9, 9] = some 19 ∧
    additiveBFVStep 5 witAdditiveBFVParams .sub [9, 9] = some 19 ∧
    additiveBFVStep 5 witAdditiveBFVParams .neg [9] = some 10 ∧
    additiveBFVStep 5 witAdditiveBFVParams .mul [9, 9] = some 3308 ∧
    additiveBFVStep 5 witAdditiveBFVParams .add [3000, 3000] = none := by
  have hnot_prime : ¬ Nat.Prime (2 ^ 40) := fun hp => by
    have h2 := hp.eq_one_or_self_of_dvd 2 (by decide : 2 ∣ 2 ^ 40)
    norm_num at h2
  refine ⟨hnot_prime, ?_, ?_, ?_, witAdditiveBFV_mul_step, ?_⟩ <;>
    norm_num [additiveBFVStep, additiveBFVRawStep, additiveBFVAdmissible,
      AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound, witAdditiveBFVParams]

-- W1a (mul + decrypt): collective PK and `PublicKey.encryptDet 1` over `q = 2 ^ 40` (`C = {0}`):
-- evaluates `mul` (`3308`) and verifies exact `BFV.decrypt` recovery on every supported output.
private example :
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let e_pk : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod (2 ^ 40)) 2 := Negacyclic.ofCoeffs ![3, 5]
    let crsA : Fin 5 → Negacyclic (ZMod (2 ^ 40)) 2 :=
      fun j => Negacyclic.ofCoeffs ![j.val + 1, 2]
    let pkCol := collectivePK a fun i =>
      PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e_pk i))
    let pk : AdditiveRLWEPublicKey 2 (2 ^ 40) 5 {0} :=
      ⟨fun i => castPoly (s i.val), pkCol,
        kskEncrypt 8 (castPoly (∑ i : Fin 2, s i)) (castPoly (∑ i : Fin 2, s i) ^ 2) crsA
          fun _ => e⟩
    let c₁ := PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
      (castPoly ((BFV.delta (2 ^ 40) 5 : ℤ) • BFV.plainLift witAdditiveBFVMsg1.msg))
    let c₂ := PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
      (castPoly ((BFV.delta (2 ^ 40) 5 : ℤ) • BFV.plainLift witAdditiveBFVMsg2.msg))
    let law := polyUniformPMF 2 1
    ∃ xm bm ctm,
      additiveBFVEvalPlain 5 witAdditiveBFVParams .mul
        [some witAdditiveBFVMsg1, some witAdditiveBFVMsg2] = some xm ∧
      additiveBFVEvalCt 5 witAdditiveBFVParams pk .mul [some (9, c₁), some (9, c₂)] =
        some (bm, ctm) ∧
      ∀ out ∈ ((bfvAdditiveScheme 5 witAdditiveBFVParams {0} law law law law law).dec s
          (some (bm, ctm))).support,
        ∃ comb coins, out = some (comb, coins) ∧
          BFV.decrypt 5 0 ⟨0, comb⟩ = witAdditiveBFVMsg1.msg * witAdditiveBFVMsg2.msg := by
  intro s e_pk e a crsA pkCol pk c₁ c₂ law
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hs_bd : ∀ i l, |(s i).coeffs l| ≤ (1 : ℤ) := fun i l => by
    fin_cases i <;> fin_cases l <;> decide
  have hpk : ValidAdditiveRLWEKeys 1 witAdditiveBFVParams pk s :=
    ⟨fun _ => hs_bd, ⟨a, e_pk, rfl, fun i l => by fin_cases i <;> fin_cases l <;> decide⟩,
      ⟨fun _ => e,
        (by
          simpa only [Nat.cast_one, one_smul, witAdditiveBFVParams, pk] using
            isKSK_kskEncrypt 8 (castPoly (∑ i : Fin 2, s i)) (castPoly (∑ i : Fin 2, s i) ^ 2)
              crsA fun _ => e),
        fun _ => he⟩⟩
  have hpair (m : AdditiveBFVMsg 5 witAdditiveBFVParams) (hm : m.errBd = 9) :
      ValidAdditiveBFVPair 5 witAdditiveBFVParams s (some m)
        (some (9, PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
          (castPoly ((BFV.delta (2 ^ 40) 5 : ℤ) • BFV.plainLift m.msg)))) := by
    have hc := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk e e e
      (castPoly ((BFV.delta (2 ^ 40) 5 : ℤ) • BFV.plainLift m.msg)) _ (fun _ => rfl)
      hs_bd (fun i l => (by fin_cases i <;> fin_cases l <;> decide : |(e_pk i).coeffs l| ≤ (1 : ℤ)))
      he he he
    refine ⟨hm.symm, _,
      by
        rw [BFV.PhaseRel, map_add, add_comm]
        simpa only [Nat.cast_one, one_smul] using hc.1,
      fun l => by simpa only [hm, PublicKey.pkNoiseBound] using hc.2 l⟩
  have hp1 :
      ValidAdditiveBFVPair 5 witAdditiveBFVParams s (some witAdditiveBFVMsg1) (some (9, c₁)) :=
    hpair witAdditiveBFVMsg1 rfl
  have hp2 :
      ValidAdditiveBFVPair 5 witAdditiveBFVParams s (some witAdditiveBFVMsg2) (some (9, c₂)) :=
    hpair witAdditiveBFVMsg2 rfl
  clear_value s e_pk e a crsA pkCol pk c₁ c₂
  have hmul := witAdditiveBFV_mul_step
  have hms : additiveBFVEvalPlain 5 witAdditiveBFVParams .mul
      [some witAdditiveBFVMsg1, some witAdditiveBFVMsg2] =
      some ⟨3308, witAdditiveBFVMsg1.msg * witAdditiveBFVMsg2.msg,
        (Option.filter_eq_some_iff.mp hmul).2⟩ := by
    dsimp only [additiveBFVEvalPlain]
    split
    · next b hs =>
      cases Option.some.inj (hmul.symm.trans hs)
      rfl
    · next hs => exact absurd (hmul.symm.trans hs) (Option.some_ne_none _)
  have hct : additiveBFVEvalCt 5 witAdditiveBFVParams pk .mul [some (9, c₁), some (9, c₂)] =
      some (3308, RLWE.materializeCiphertext (BFV.mul 5 8 5 pk.rlk c₁ c₂)) := by
    dsimp only [additiveBFVEvalCt]
    rw [hmul]
    rfl
  obtain ⟨e_rlk, hrlk, he_rlk⟩ := hpk.2.2
  obtain ⟨v, hph, hv⟩ := BFV.mul_phaseRel_le 8 5 1 (2 * 1) 9 9 witAdditiveBFVParams.q_le_gadget
    (∑ i : Fin 2, s i) (abs_sum_shares_le s hs_bd) pk.rlk e_rlk
    (by simpa [witAdditiveBFVParams] using hrlk) he_rlk
    ⟨_, hp1.2.choose_spec.1, hp1.2.choose_spec.2⟩ ⟨_, hp2.2.choose_spec.1, hp2.2.choose_spec.2⟩
  rw [show BFV.mulNoise 2 5 (2 ^ 40) 8 5 1 (2 * 1) 9 9 = 3308 from
    Option.some.inj (Option.filter_eq_some_iff.mp hmul).1] at hv
  exact ⟨⟨3308, witAdditiveBFVMsg1.msg * witAdditiveBFVMsg2.msg,
      (Option.filter_eq_some_iff.mp hmul).2⟩,
    3308, RLWE.materializeCiphertext (BFV.mul 5 8 5 pk.rlk c₁ c₂), hms, hct,
    (bfvAdditiveScheme_dec_exact_and_closeTo_ideal 5 witAdditiveBFVParams {0} law law law law law
      pk s ⟨3308, witAdditiveBFVMsg1.msg * witAdditiveBFVMsg2.msg,
        (Option.filter_eq_some_iff.mp hmul).2⟩
      3308 (RLWE.materializeCiphertext (BFV.mul 5 8 5 pk.rlk c₁ c₂)) v
      (by simpa only [RLWE.materializeCiphertext_eq] using hph) hv).1⟩

-- W1a (part 2) & W1b: closed `0`-binder `IND-CPA^D` simulation bound (`slack < 1`) at proper
-- coalition `C = {0}` and exact `Adv = 1` in `0` decryption queries at full coalition
-- `C = Finset.univ` (both over non-prime `q = 2 ^ 40`), plus `W2` boundary (`C = ∅`, `q_D = 0`).
private example :
    let law := polyUniformPMF 2 1
    let A₁ : INDCPADAdversary (Option (AdditiveBFVMsg 5 witAdditiveBFVParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 40))) (AdditiveRLWEPublicKey 2 (2 ^ 40) 5 {0})
        AdditiveRLWEOp
        (Option (Negacyclic (ZMod (2 ^ 40)) 2 × ((i : ({0} : Finset (Fin 2))) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witAdditiveBFVMsg1) (some witAdditiveBFVMsg1))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A₀ : INDCPADAdversary (Option (AdditiveBFVMsg 5 witAdditiveBFVParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 40))) (AdditiveRLWEPublicKey 2 (2 ^ 40) 5 ∅)
        AdditiveRLWEOp
        (Option (Negacyclic (ZMod (2 ^ 40)) 2 × ((i : (∅ : Finset (Fin 2))) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (bfvAdditiveScheme 5 witAdditiveBFVParams {0} law law law law law) A₁ ≤
      indCPADSimAdvantage (bfvAdditiveScheme 5 witAdditiveBFVParams {0} law law law law law)
        (bfvAdditiveIdealDec 5 witAdditiveBFVParams {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 * witAdditiveBFVParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * witAdditiveBFVParams.smudgeBd + 1 : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * witAdditiveBFVParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * witAdditiveBFVParams.smudgeBd + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (bfvAdditiveScheme 5 witAdditiveBFVParams Finset.univ law law law law law)
      (bfvAdditiveFullCoalitionDistinguisher 5 witAdditiveBFVParams Finset.univ
        witAdditiveBFVMsg1 witAdditiveBFVMsg2) = 1 ∧
    indCPADAdvantage (bfvAdditiveScheme 5 witAdditiveBFVParams ∅ law law law law law) A₀ ≤
      indCPADSimAdvantage (bfvAdditiveScheme 5 witAdditiveBFVParams ∅ law law law law law)
        (bfvAdditiveIdealDec 5 witAdditiveBFVParams ∅) A₀ + 0 := by
  intro law A₁ A₀
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq₁ : DecQueryBounded A₁ 1 := fun _ => by
    simpa only [decQueryCost_enc, decQueryCost_dec, zero_add, add_zero] using
      (ProbOracleComp.isCostBounded_query decQueryCost
        (INDCPADQuery.enc (some witAdditiveBFVMsg1) (some witAdditiveBFVMsg1))).bind fun _ =>
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
          OracleComp.IsCostBounded.pure true 0
  have hq₀ : DecQueryBounded A₀ 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  have h1 := indCPADAdvantage_bfvAdditiveScheme_le 5 witAdditiveBFVParams {0} (by decide)
    law law law law law hlaw hlaw hlaw hlaw (fun _ => hlaw) A₁ hq₁
  have h4 := indCPADAdvantage_bfvAdditiveScheme_le 5 witAdditiveBFVParams ∅ (by decide)
    law law law law law hlaw hlaw hlaw hlaw (fun _ => hlaw) A₀ hq₀
  refine ⟨by simpa only [Nat.cast_one] using h1,
    by norm_num [witAdditiveBFVParams],
    indCPADAdvantage_bfvAdditive_fullCoalition_eq_one 5 witAdditiveBFVParams Finset.univ rfl
      law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) hlaw
      witAdditiveBFVMsg1 witAdditiveBFVMsg2 (by decide),
    by simpa only [Nat.cast_zero, mul_zero, zero_mul] using h4⟩

end Cslib.Crypto.RLWE.ThresholdFHE
