/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.AdditiveIndCPAD

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Tactic.SuppCases

/-!
# Single-Honest-Party Statistical Simulation for Collective-PK Additive Threshold BGV

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
full-coalition necessity for 1-round collective-public-key additive `n`-of-`n` threshold leveled BGV
over `Negacyclic (ZMod q) d` for **arbitrary** positive ciphertext modulus `q` (including
power-of-two `q = 2 ^ k`, with no `q.Prime` requirement, no `n!`, no `(n!) ^ 2` noise or smudging
blowup, and no `q % t` wrap term). Background: threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], leveled BGV homomorphic arithmetic
[BrakerskiGentryVaikuntanathan2014], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party `t`-scaled additive BGV flooding** (`bgvAdditiveDecPMF`,
   `bgvAdditiveIdealDecPMF`, `bgvAdditiveDecPMF_exact`, `closeTo_bgvAdditiveDec_ideal`): pairs the
   combined noisy BGV phase with `t`-scaled smudging (`t • e_sm i` via `bgvPartial`) and corrupt
   parties' smudging coins `(e_sm i)_{i ∈ C}`. For any proper corrupt coalition `C ≠ Finset.univ`,
   `closeTo_additiveFlood_of_eq` yields `CloseTo` distance `d * B_e / (2 * B_sm + 1)` with no
   wrap-around guard, while `bgv_decrypt_correct` gives exact recovery of `m` under
   `2 * (t / 2 + t * B_e + n * t * B_sm) < q`.
2. **Leveled collective-PK additive BGV `IND-CPA^D` scheme and bounds** (`additiveBGVAdmissible`,
   `AdditiveBGVMsg`, `additiveBGVRawStep`, `additiveBGVStep`, `additiveBGVEvalPlain`,
   `additiveBGVEvalCt`, `bgvAdditiveScheme`, `bgvAdditiveIdealDec`,
   `ValidAdditiveBGVPair`, `validAdditiveBGVPair_eval`,
   `bgvAdditiveScheme_dec_exact_and_closeTo_ideal`, `indCPADAdvantage_bgvAdditiveScheme_le`):
   reuses `AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `additiveRLWEKeyGen`, and
   `ValidAdditiveRLWEKeys` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveIndCPAD.lean`; key generation
   samples bounded additive shares `s`, builds the 1-round `collectivePK`, and draws a `t`-scaled
   relinearization key `rlk` from `kskLaw`; encryption uses purely `pk.pk` via
   `PublicKey.encryptDet t` (never touching `sk`); evaluation supports `add`, `sub`, `neg`, and
   relinearized `mul`, reusing `BGV.phase_{add,sub,neg,mul}_scaled_err_le` from
   `CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean`.
3. **Full-coalition necessity bound** (`bgvAdditiveFullCoalitionDistinguisher`,
   `decQueryBounded_bgvAdditiveFullCoalitionDistinguisher`,
   `indCPADAdvantage_bgvAdditive_fullCoalition_eq_one`): when `C = Finset.univ` and
   `x₀.msg ≠ x₁.msg`, summing the exposed shares recovers `x.msg` from a challenge ciphertext
   with exact advantage `1` in `0` decryption queries (requiring no `hrlkErr` bound and guarding
   `hs`/`hpkErr`/`hu` on `n ≠ 0 → (t : ZMod q) ≠ 0 →` and `hencErr` on `(t : ZMod q) ≠ 0 →`).

## Scope

* `indCPADAdvantage_bgvAdditiveScheme_le` is the statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBFVIndCPAD.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBGVIndCPAD.lean`), not an end-to-end
  computational `IND-CPA^D` theorem. `enc` exposes `x.errBd` and the `Option` tag in the clear;
  an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to equal
  public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on
  `collectivePK`, `PublicKey.encryptDet t`, and `t`-scaled `rlk` given corrupt shares (with
  `Nat.Coprime t q` additionally required for computational RLWE security of `t`-scaled keys and
  ciphertexts, even though statistical simulation and exact decryption hold for arbitrary `q > 0`).
* Each decryption query returns `(comb, corrupt smudging coins on C)` rather than individual honest
  partial decryptions; for transcript-level simulation including honest partials, see
  `partialDecrypt_multi_closeTo` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`.
* `closeTo_bgvAdditiveDec_ideal` holds without a wrap-around guard because `bgvAdditiveDecPMF`
  outputs modulo `q`.
* Key generation samples bounded integer shares `s : Fin n → Negacyclic ℤ d`, uniform mask `a`,
  bounded key errors `e_pk : Fin n → Negacyclic ℤ d`, and a `t`-scaled relinearization key `rlk`
  from `kskLaw` for `(∑ i, s i) ^ 2 → ∑ i, s i`. Static semi-honest corruptions only; modulus
  switching, distributed key-generation transcript simulation, active security, and adaptive
  corruptions are out of scope.
* Reuses `AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `AdditiveRLWEPublicKey`,
  `AdditiveRLWEOp`, `closeTo_additiveFlood_of_eq`, `additiveCoalitionDistinguisher`, and
  `indCPADAdvantage_additiveCoalition_eq_one` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveIndCPAD.lean`,
  `indCPADAdvantage_option_le` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean`, and
  `BGV.phase_{add,sub,neg,mul}_scaled_err_le` from
  `CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveIdealDecPMF`: real and plaintext-only flooded additive
  `n`-of-`n` threshold BGV decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveBGVMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVEvalCt`: admissibility predicate, message bundle,
  and leveled `{add, sub, neg, mul}` evaluation (reusing `AdditiveRLWEParams` and
  `AdditiveRLWEParams.freshErrBd` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidAdditiveBGVPair`: collective-PK additive threshold BGV
  `ApproxHEScheme`, ideal simulator, and tracked ciphertext invariant (reusing
  `additiveRLWEKeyGen t` and `ValidAdditiveRLWEKeys t` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveFullCoalitionDistinguisher`: `0`-decryption-query
  distinguisher witnessing necessity of `C ≠ Finset.univ`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bgvAdditiveDec_ideal`: exact `BGV.decrypt` recovery and
  single-honest-party `t`-scaled statistical simulation over arbitrary modulus `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.validAdditiveBGVPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvAdditiveScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvAdditiveScheme_le`: invariant preservation,
  paired exact decryption and flooding simulation, and adaptive `IND-CPA^D` statistical-simulation
  bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bgvAdditiveFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvAdditive_fullCoalition_eq_one`: exact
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
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Single-Honest-Party `t`-Scaled Additive BGV Flooding -/

/-- Real flooded additive `n`-of-`n` threshold BGV decryption: draws independent uniform smudging
polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`, combines all `n` shares
via `combine Finset.univ` of `bgvPartial t`, and outputs the combined noisy phase modulo `q` paired
with the corrupt parties' smudging coins `(e_sm i)_{i ∈ C}`. -/
@[expose] noncomputable def bgvAdditiveDecPMF (t : ℕ) {d q n : ℕ} (C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (combine Finset.univ ct fun i => bgvPartial t ct (shares i) (e_sm i), fun i => e_sm i.val)

/-- Ideal plaintext-only flooded additive `n`-of-`n` threshold BGV decryption: outputs
`castPoly (centerLiftPoly m - t • ∑ i, e_sm i)` paired with `(e_sm i)_{i ∈ C}`, independent of the
shares and ciphertext error. -/
@[expose] noncomputable def bgvAdditiveIdealDecPMF (t q : ℕ) {d n : ℕ} (C : Finset (Fin n))
    (B_sm : ℕ) (m : Negacyclic (ZMod t) d) :
    PMF (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (castPoly (centerLiftPoly m - (t : ℤ) • ∑ i : Fin n, e_sm i), fun i => e_sm i.val)

/-- Exact threshold BGV plaintext recovery for every output supported by `bgvAdditiveDecPMF`:
`BGV.decrypt t 0 ⟨0, comb⟩` recovers `m` whenever `2 * (t / 2 + t * B_e + n * t * B_sm) < q`. -/
theorem bgvAdditiveDecPMF_exact {d t q n B_e B_sm : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (shares : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, shares i = s) (C : Finset (Fin n))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hq : 2 * (t / 2 + t * B_e + n * t * B_sm) < q)
    {comb : Negacyclic (ZMod q) d} {coins : (i : C) → Negacyclic ℤ d}
    (hy : (comb, coins) ∈ (bgvAdditiveDecPMF t C B_sm shares ct).support) :
    BGV.decrypt t 0 ⟨0, comb⟩ = m := by
  supp_cases hy [bgvAdditiveDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  rw [← hcomb]
  exact bgv_decrypt_correct s shares hs ct (centerLiftPoly m + (t : ℤ) • e) m e_sm
    hphase (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m he)
    (fun i l => (mem_support_polyUniformPMF d B_sm (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i) l) hq

/-- Single-honest-party `t`-scaled additive BGV flooding: for any proper corrupt coalition
`C ≠ Finset.univ`, real and ideal decryption distributions are `CloseTo` within
`d * B_e / (2 * B_sm + 1)` over arbitrary modulus `q` with no wrap-around guard. The error bound
`he` is required only when `(t : ZMod q) ≠ 0`. -/
theorem closeTo_bgvAdditiveDec_ideal {d t q n B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (shares : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, shares i = s) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : (t : ZMod q) ≠ 0 → ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)) :
    CloseTo (bgvAdditiveDecPMF t C B_sm shares ct) (bgvAdditiveIdealDecPMF t q C B_sm m)
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  by_cases htq : (t : ZMod q) = 0
  · have hcast0 : ∀ v : Negacyclic ℤ d, castPoly (q := q) ((t : ℤ) • v) = 0 := fun v => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, htq, zero_smul]
    have heq : bgvAdditiveDecPMF t C B_sm shares ct = bgvAdditiveIdealDecPMF t q C B_sm m := by
      unfold bgvAdditiveDecPMF bgvAdditiveIdealDecPMF
      refine congrArg (fun f => PMF.map f _) (funext fun e_sm => Prod.ext ?_ rfl)
      have hc := combine_scaled_eq Finset.univ (t : ℤ) s shares hs ct e_sm
      simpa only [bgvPartial, partialScaled, hphase, map_add, map_sub, hcast0, add_zero,
        sub_zero] using hc
    rw [heq]
    exact (CloseTo.refl _).mono (by positivity)
  · exact closeTo_additiveFlood_of_eq C hC (t : ℤ) (centerLiftPoly m) e (he htq)
      (fun e_sm => combine Finset.univ ct fun i => bgvPartial t ct (shares i) (e_sm i))
      castPoly fun e_sm _ => by
        have hc := combine_scaled_eq Finset.univ (t : ℤ) s shares hs ct e_sm
        simpa only [bgvPartial, partialScaled, hphase, ← map_sub] using hc

/-! ### 2. Leveled Collective-PK Additive Threshold BGV Scheme -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the additive BGV
no-wrap guard required by `bgv_decrypt_correct`. -/
@[expose] def additiveBGVAdmissible (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t / 2 + t * errBd + n * t * P.smudgeBd) < q)

/-- BGV plaintext message tagged with an admissible tracked `ℓ_∞` error budget on `e` in
`centerLiftPoly m + t • e`. -/
structure AdditiveBGVMsg (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n) where
  /-- Public tracked `ℓ_∞` error budget on the `t`-scaled error polynomial `e`. -/
  errBd : ℕ
  /-- Underlying BGV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and additive BGV no-wrap admissibility guard. -/
  admissible : additiveBGVAdmissible t P errBd = true

instance {d t q n : ℕ} {P : AdditiveRLWEParams d q n} : DecidableEq (AdditiveBGVMsg t P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨ea, ma, _⟩ := a
    obtain ⟨eb, mb, _⟩ := b
    simp only [AdditiveBGVMsg.mk.injEq]

/-- Raw `t`-scaled error-budget transition before admissibility gating (`+ 1` carry on `add`, `sub`,
and `neg`, and centered-product quotient plus cross and relinearization terms on `mul`). -/
@[expose] def additiveBGVRawStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + 1)
  | .sub, [b₁, b₂] => some (b₁ + b₂ + 1)
  | .neg, [b₁] => some (b₁ + 1)
  | .mul, [b₁, b₂] =>
      some ((d * (t / 2) + 1) / 2 + d * (t / 2) * (b₁ + b₂) + t * d * b₁ * b₂ +
        P.ksLen * d * (2 ^ P.b - 1) * P.kskBd)
  | _, _ => none

/-- Admissibility-gated error-budget transition for `AdditiveRLWEOp`. -/
@[expose] def additiveBGVStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  (additiveBGVRawStep t P op inputs).filter (additiveBGVAdmissible t P)

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped admissible messages. -/
@[expose] def additiveBGVEvalPlain (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List (Option (AdditiveBGVMsg t P))) :
    Option (AdditiveBGVMsg t P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : additiveBGVStep t P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .sub, [some x₁, some x₂] =>
      match h : additiveBGVStep t P .sub [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg - x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : additiveBGVStep t P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : additiveBGVStep t P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the same `additiveBGVStep` gate as
`additiveBGVEvalPlain`. -/
@[expose] def additiveBGVEvalCt (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (op : AdditiveRLWEOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBGVStep t P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .sub, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBGVStep t P .sub [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ - c₂))
  | .neg, [some (b₁, c₁)] =>
      (additiveBGVStep t P .neg [b₁]).map fun b =>
        (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (additiveBGVStep t P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (mulRelin P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Budget-gated collective-PK additive `n`-of-`n` threshold BGV `ApproxHEScheme` for corrupt
coalition `C`: `enc` uses purely `pk.pk` via `PublicKey.encryptDet t`, and `rlk` is drawn from
`kskLaw` with `t`-scaled integer errors. -/
@[expose] noncomputable def bgvAdditiveScheme (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (AdditiveBGVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      AdditiveRLWEOp (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) where
  keyGen := additiveRLWEKeyGen t P C secretLaw pkErrLaw rlkErrLaw
  enc pk _sk msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        uLaw.bind fun u =>
          encErrLaw.bind fun e₀ =>
            encErrLaw.map fun e₁ =>
              some (x.errBd, PublicKey.encryptDet t pk.pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly (centerLiftPoly x.msg)))
  evalPlain := additiveBGVEvalPlain t P
  evalCt := additiveBGVEvalCt t P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) => (bgvAdditiveDecPMF t C P.smudgeBd (fun i => castPoly (sk i)) lct).map some

/-- Plaintext-only ideal decryption simulator for `bgvAdditiveScheme`. -/
@[expose] noncomputable def bgvAdditiveIdealDec (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (_pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (msg : Option (AdditiveBGVMsg t P)) :
    PMF (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (bgvAdditiveIdealDecPMF t q C P.smudgeBd x.msg).map some

/-- Tracked `t`-scaled phase-error invariant pairing an optional admissible BGV message with an
optional budget-tagged ciphertext under the combined secret `∑ i, s i`. -/
@[expose] def ValidAdditiveBGVPair (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (AdditiveBGVMsg t P))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ e : Negacyclic ℤ d,
        lct.phase (castPoly (∑ i : Fin n, s i)) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-! ### 3. Preservation, Exact Decryption, Simulation, and Full-Coalition Separation -/

private theorem validAdditiveBGVPair_eval_aux (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d}
    (hrlk : ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk
        (fun j => (t : ℤ) • e_rlk j) ∧
      ((t : ZMod q) ≠ 0 → ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)))
    (op : AdditiveRLWEOp) (ms : List (Option (AdditiveBGVMsg t P)))
    (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdditiveBGVPair t P s) ms cts) :
    ValidAdditiveBGVPair t P s
      (additiveBGVEvalPlain t P op ms) (additiveBGVEvalCt t P pk op cts) := by
  have : NeZero q := ⟨P.hq.ne'⟩
  have hstep : ∀ {b₀ m c op' bs}, additiveBGVRawStep t P op' bs = some b₀ →
      (∃ e, c.phase (castPoly (∑ i : Fin n, s i)) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
        ∀ l, |e.coeffs l| ≤ (b₀ : ℤ)) →
      ValidAdditiveBGVPair t P s (match h : additiveBGVStep t P op' bs with
        | some b => some ⟨b, m, (Option.filter_eq_some_iff.mp h).2⟩ | none => none)
        ((additiveBGVStep t P op' bs).map fun b => (b, RLWE.materializeCiphertext c)) := by
    intro b₀ m c op' bs hraw he
    split
    next b hf =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp (by rwa [additiveBGVStep, hraw] at hf)).1
      simpa only [hf, Option.map_some, ValidAdditiveBGVPair, RLWE.materializeCiphertext_eq,
        true_and] using he
    next hf => simp only [hf, Option.map_none, ValidAdditiveBGVPair]
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    match a, b, h1 with
    | some x, some (_, c₁), ⟨rfl, e₁, hp₁, he₁⟩ =>
      cases op <;> first | trivial |
        exact hstep rfl (BGV.phase_neg_scaled_err_le _ c₁ x.msg e₁ hp₁ fun _ => he₁)
    | none, none, _ => cases op <;> trivial
    | some _, none, h1 | none, some _, h1 => exact h1.elim
  · rename_i a₁ b₁ a₂ b₂
    match a₁, b₁, a₂, b₂, h1, h2 with
    | some x₁, some (_, c₁), some x₂, some (_, c₂), ⟨rfl, e₁, hp₁, he₁⟩, ⟨rfl, e₂, hp₂, he₂⟩ =>
      cases op <;> try trivial
      · exact hstep rfl (BGV.phase_add_scaled_err_le _ c₁ c₂ x₁.msg x₂.msg e₁ e₂ hp₁ hp₂
          (fun _ => he₁) (fun _ => he₂))
      · exact hstep rfl (BGV.phase_sub_scaled_err_le _ c₁ c₂ x₁.msg x₂.msg e₁ e₂ hp₁ hp₂
          (fun _ => he₁) (fun _ => he₂))
      · obtain ⟨e_rlk, hk, herlk⟩ := hrlk
        exact hstep rfl (BGV.phase_mul_scaled_err_le P.q_le_gadget _ pk.rlk e_rlk hk herlk
          c₁ c₂ x₁.msg x₂.msg e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    | none, none, _, _, _, _ | some _, some _, none, none, _, _ => cases op <;> trivial
    | some _, none, _, _, h1, _ | none, some _, _, _, h1, _ => exact h1.elim
    | _, _, some _, none, _, h2 | _, _, none, some _, _, h2 => exact h2.elim
  · cases op <;> simp only [additiveBGVEvalPlain, additiveBGVEvalCt, ValidAdditiveBGVPair]

/-- Preservation of `ValidAdditiveBGVPair` across all operations in `AdditiveRLWEOp`. -/
theorem validAdditiveBGVPair_eval (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (hpk : ValidAdditiveRLWEKeys t P pk s) (op : AdditiveRLWEOp)
    (ms : List (Option (AdditiveBGVMsg t P))) (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdditiveBGVPair t P s) ms cts) :
    ValidAdditiveBGVPair t P s
      (additiveBGVEvalPlain t P op ms) (additiveBGVEvalCt t P pk op cts) :=
  let ⟨e_rlk, hk, herlk⟩ := hpk.2.2
  validAdditiveBGVPair_eval_aux t P ⟨e_rlk, hk, fun _ => herlk⟩ op ms cts h

/-- Paired exact decryption and single-honest-party `t`-scaled statistical simulation for
`bgvAdditiveScheme.dec`: every supported output `(comb, coins)` recovers `x.msg` exactly via
`BGV.decrypt t 0 ⟨0, comb⟩`, and whenever `C ≠ Finset.univ`, real and ideal decryption
distributions are `CloseTo` within `d * x.errBd / (2 * P.smudgeBd + 1)`. -/
theorem bgvAdditiveScheme_dec_exact_and_closeTo_ideal (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (pk : AdditiveRLWEPublicKey d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d)
    (x : AdditiveBGVMsg t P) (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : lct.phase (castPoly (∑ i : Fin n, sk i)) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    (∀ out ∈ ((bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
        (some (b, lct))).support,
      ∃ comb coins, out = some (comb, coins) ∧ BGV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (C ≠ Finset.univ →
      CloseTo ((bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
          (some (b, lct)))
        (bgvAdditiveIdealDec t P C pk (some x))
        ((((d * x.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have hsum : ∑ i : Fin n, castPoly (q := q) (sk i) = castPoly (∑ i : Fin n, sk i) :=
    (map_sum _ _ _).symm
  refine ⟨fun out hout => ?_, fun hC => ?_⟩
  · dsimp only [bgvAdditiveScheme] at hout
    supp_cases hout with ⟨⟨comb, coins⟩, hy, rfl⟩
    exact ⟨comb, coins, rfl, bgvAdditiveDecPMF_exact _ _ hsum C lct x.msg e hph he
      (of_decide_eq_true x.admissible).2.2 hy⟩
  · exact (closeTo_bgvAdditiveDec_ideal _ _ hsum C hC lct x.msg e hph (fun _ => he)).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-PK additive `n`-of-`n`
threshold BGV for any proper corrupt coalition `C ≠ Finset.univ` and arbitrary positive modulus
`q`: `indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * (d * P.maxErrBd / (2 * P.smudgeBd + 1))`. Law-support bounds are required only when
`(t : ZMod q) ≠ 0`. This is a statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_bgvAdditiveScheme_le (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : (t : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : (t : ZMod q) ≠ 0 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : (t : ZMod q) ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : (t : ZMod q) ≠ 0 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (hrlkErr : P.ksLen ≠ 0 → (t : ZMod q) ≠ 0 →
      ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (AdditiveBGVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw) A ≤
      indCPADSimAdvantage (bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
        (bgvAdditiveIdealDec t P C) A +
        2 * (q_D : ℝ≥0) * (((d * P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  let Inv (pk : AdditiveRLWEPublicKey d q P.ksLen C) (s : Fin n → Negacyclic ℤ d) : Prop :=
    ((t : ZMod q) ≠ 0 → ∀ i l, |(s i).coeffs l| ≤ (P.secretBd : ℤ)) ∧
    (∃ (a : Negacyclic (ZMod q) d) (e_pk : Fin n → Negacyclic ℤ d), pk.pk = collectivePK a (fun i =>
        PublicKey.keyGenDet t (castPoly (s i)) a (castPoly (e_pk i))) ∧
      ((t : ZMod q) ≠ 0 → ∀ i l, |(e_pk i).coeffs l| ≤ (P.pkErrBd : ℤ))) ∧
    (∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk
        (fun j => (t : ℤ) • e_rlk j) ∧
      ((t : ZMod q) ≠ 0 → ∀ j l, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)))
  indCPADAdvantage_option_le (bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    (bgvAdditiveIdealDec t P C) Inv (ValidAdditiveBGVPair t P)
    AdditiveBGVMsg.errBd d P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun _ hkp => by
      by_cases htq : (t : ZMod q) = 0
      · let _ : NeZero q := ⟨P.hq.ne'⟩
        dsimp only [bgvAdditiveScheme, additiveRLWEKeyGen] at hkp
        supp_cases hkp with ⟨s, _, a, e_pk, _, rlk, hrlk_mem, rfl⟩
        obtain ⟨e', hrlk, he'⟩ := exists_isKSK_of_mem_support_kskLaw hrlk_mem
        refine ⟨fun h => absurd htq h,
          ⟨a, 0, by simp [PublicKey.keyGenDet, htq], fun h => absurd htq h⟩,
          ⟨0, fun j => ?_, fun h => absurd htq h⟩⟩
        obtain ⟨e, _, he_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp (he' j)
        have h0 : castPoly (q := q) ((t : ℤ) • e) = 0 := by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, htq, zero_smul]
        simpa only [← he_eq, h0, Pi.zero_apply, smul_zero, map_zero] using hrlk j
      · obtain ⟨hs', ⟨a, e_pk, hpk, hepk⟩, ⟨e_rlk, hk, hek⟩⟩ :=
          validAdditiveRLWEKeys_of_mem_support t P C secretLaw pkErrLaw rlkErrLaw
            (fun _ => hs htq) (fun _ _ => hpkErr htq) (fun h _ => hrlkErr h htq) hkp
        exact ⟨fun _ => hs', ⟨a, e_pk, hpk, fun _ => hepk⟩, ⟨e_rlk, hk, fun _ => hek⟩⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun pk s x _ hkeys hct => by
      dsimp only [bgvAdditiveScheme] at hct
      supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
      obtain ⟨hs_bd, ⟨a, e_pk, hpk_eq, he_pk⟩, _⟩ := hkeys
      by_cases htq : (t : ZMod q) = 0
      · have hcast := collectivePK_eq_keyGenDet t a (fun i => castPoly (s i))
          (fun i => castPoly (e_pk i)) _ (fun _ => rfl)
        refine ⟨rfl, 0, ?_, fun _ => by simp⟩
        rw [hpk_eq, hcast, ← map_sum, ← map_sum, PublicKey.phase_encryptDet_keyGenDet,
          htq, zero_smul, zero_add, smul_zero, add_zero]
      · have hcoll := collectivePK_encrypt_phase_and_noise_le t a s e_pk u e₀ e₁
          (castPoly (centerLiftPoly x.msg)) _ (fun _ => rfl) (hs_bd htq) (he_pk htq)
          (hu htq u hu_mem) (hencErr htq e₀ he₀_mem) (hencErr htq e₁ he₁_mem)
        rw [← hpk_eq] at hcoll
        exact ⟨rfl, _, by rw [hcoll.1, map_add, add_comm],
          fun l => (hcoll.2 l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h => validAdditiveBGVPair_eval_aux t P hpk.2.2 op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun _ sk x ⟨_, lct⟩ _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      exact (closeTo_bgvAdditiveDec_ideal _ _ (map_sum _ _ _).symm C hC lct x.msg e hph
        (fun _ => he)).map some)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-! ### 4. Full-Coalition Necessity Bound -/

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ`: sums the
exposed shares directly, queries `Enc(x₀, x₁)`, computes `BGV.decrypt t 0 ⟨0, c.phase s⟩`, and
checks equality with `x₁.msg`. -/
@[expose] def bgvAdditiveFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : AdditiveBGVMsg t P) :
    INDCPADAdversary (Option (AdditiveBGVMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d))) :=
  additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares
    (fun ph => BGV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `bgvAdditiveFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bgvAdditiveFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : AdditiveBGVMsg t P) :
    DecQueryBounded (bgvAdditiveFullCoalitionDistinguisher t P C x₀ x₁) 0 :=
  decQueryBounded_additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares _ x₀ x₁
    x₁.msg

/-- Full-coalition necessity bound: when `C = Finset.univ` and `x₀.msg ≠ x₁.msg`, the
`0`-decryption-query distinguisher `bgvAdditiveFullCoalitionDistinguisher` wins `IND-CPA^D`
against `bgvAdditiveScheme` with exact advantage `1` (requiring no `hrlkErr` bound, guarding
`hs`/`hpkErr`/`hu` on `n ≠ 0 → (t : ZMod q) ≠ 0 →` and `hencErr` on `(t : ZMod q) ≠ 0 →`, and
needing no primality condition on `q`). -/
theorem indCPADAdvantage_bgvAdditive_fullCoalition_eq_one (t : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → (t : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → (t : ZMod q) ≠ 0 →
      ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → (t : ZMod q) ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : (t : ZMod q) ≠ 0 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : AdditiveBGVMsg t P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (bgvAdditiveFullCoalitionDistinguisher t P C x₀ x₁) = 1 :=
  indCPADAdvantage_additiveCollective_eq_one t P C hC
    (bgvAdditiveScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw rfl
    (fun x => centerLiftPoly x.msg) AdditiveBGVMsg.errBd (fun _ _ _ => rfl)
    (fun ph => BGV.decrypt t 0 ⟨0, ph⟩) AdditiveBGVMsg.msg hs hpkErr hu hencErr x₀ x₁ hne
    fun x _ _ e B hB hph he => by
      have hx := of_decide_eq_true x.admissible
      refine (BGV.decrypt_correct 0 _ (centerLiftPoly x.msg) e
        (by rwa [Ciphertext.phase, mul_zero, sub_zero]) fun l => ?_).trans
        (castPoly_centerLiftPoly x.msg)
      have h1 := BGV.abs_encrypt_phase_le x.msg he l
      have h2 : 2 * (t / 2 + t * B) < q :=
        (Nat.mul_le_mul_left 2 ((Nat.add_le_add_left (Nat.mul_le_mul_left t
          (hB.trans hx.1)) _).trans (Nat.le_add_right _ _))).trans_lt hx.2.2
      omega

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witAdditiveBGVParams : AdditiveRLWEParams 2 (2 ^ 40) 2 where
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

private def witAdditiveBGVMsg1 : AdditiveBGVMsg 5 witAdditiveBGVParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [additiveBGVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAdditiveBGVParams]⟩

private def witAdditiveBGVMsg2 : AdditiveBGVMsg 5 witAdditiveBGVParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 1],
    by norm_num [additiveBGVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAdditiveBGVParams]⟩

private theorem witAdditiveBGV_mul_step :
    additiveBGVStep 5 witAdditiveBGVParams .mul [9, 9] = some 3434 := by
  norm_num [additiveBGVStep, additiveBGVRawStep, additiveBGVAdmissible,
    AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound, witAdditiveBGVParams]

-- W1a (steps): non-prime power-of-two `q = 2 ^ 40`, `t = 5, d = 2, n = 2`: verifies `add`
-- (`19`), `sub` (`19`), `neg` (`10`), `mul` (`3434`), and admissibility rejection.
private example :
    ¬ Nat.Prime (2 ^ 40) ∧
    additiveBGVStep 5 witAdditiveBGVParams .add [9, 9] = some 19 ∧
    additiveBGVStep 5 witAdditiveBGVParams .sub [9, 9] = some 19 ∧
    additiveBGVStep 5 witAdditiveBGVParams .neg [9] = some 10 ∧
    additiveBGVStep 5 witAdditiveBGVParams .mul [9, 9] = some 3434 ∧
    additiveBGVStep 5 witAdditiveBGVParams .add [3000, 3000] = none := by
  have hnot_prime : ¬ Nat.Prime (2 ^ 40) := fun hp => by
    have h2 := hp.eq_one_or_self_of_dvd 2 (by decide : 2 ∣ 2 ^ 40)
    norm_num at h2
  refine ⟨hnot_prime, ?_, ?_, ?_, witAdditiveBGV_mul_step, ?_⟩ <;>
    norm_num [additiveBGVStep, additiveBGVRawStep, additiveBGVAdmissible,
      AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound, witAdditiveBGVParams]

-- W1a (mul + decrypt + CloseTo < 1): collective PK and `PublicKey.encryptDet 5` over `q = 2 ^ 40`
-- (`C = {0}`): evaluates `mul` (`3434`), verifies exact `BGV.decrypt` recovery and `CloseTo < 1`.
private example :
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let e_pk : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod (2 ^ 40)) 2 := Negacyclic.ofCoeffs ![3, 5]
    let crsA : Fin 5 → Negacyclic (ZMod (2 ^ 40)) 2 :=
      fun j => Negacyclic.ofCoeffs ![j.val + 1, 2]
    let pkCol := collectivePK a fun i =>
      PublicKey.keyGenDet 5 (castPoly (s i)) a (castPoly (e_pk i))
    let pk : AdditiveRLWEPublicKey 2 (2 ^ 40) 5 {0} :=
      ⟨fun i => castPoly (s i.val), pkCol,
        kskEncrypt 8 (castPoly (∑ i : Fin 2, s i)) (castPoly (∑ i : Fin 2, s i) ^ 2) crsA
          fun _ => (5 : ℤ) • e⟩
    let c₁ := PublicKey.encryptDet 5 pkCol (castPoly e) (castPoly e) (castPoly e)
      (castPoly (centerLiftPoly witAdditiveBGVMsg1.msg))
    let c₂ := PublicKey.encryptDet 5 pkCol (castPoly e) (castPoly e) (castPoly e)
      (castPoly (centerLiftPoly witAdditiveBGVMsg2.msg))
    let law := polyUniformPMF 2 1
    ∃ xm bm ctm,
      additiveBGVEvalPlain 5 witAdditiveBGVParams .mul
        [some witAdditiveBGVMsg1, some witAdditiveBGVMsg2] = some xm ∧
      additiveBGVEvalCt 5 witAdditiveBGVParams pk .mul [some (9, c₁), some (9, c₂)] =
        some (bm, ctm) ∧
      (∀ out ∈ ((bgvAdditiveScheme 5 witAdditiveBGVParams {0} law law law law law).dec s
          (some (bm, ctm))).support,
        ∃ comb coins, out = some (comb, coins) ∧
          BGV.decrypt 5 0 ⟨0, comb⟩ = witAdditiveBGVMsg1.msg * witAdditiveBGVMsg2.msg) ∧
      CloseTo ((bgvAdditiveScheme 5 witAdditiveBGVParams {0} law law law law law).dec s
          (some (bm, ctm)))
        (bgvAdditiveIdealDec 5 witAdditiveBGVParams {0} pk (some xm))
        ((((2 * 3434 : ℕ) : ℝ≥0) / (2 * 1000000 + 1 : ℝ≥0) : ℝ≥0)) ∧
      ((((2 * 3434 : ℕ) : ℝ≥0) / (2 * 1000000 + 1 : ℝ≥0) : ℝ≥0)) < 1 := by
  intro s e_pk e a crsA pkCol pk c₁ c₂ law
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hs_bd : ∀ i l, |(s i).coeffs l| ≤ (1 : ℤ) := fun i l => by
    fin_cases i <;> fin_cases l <;> decide
  have he_pk : ∀ i l, |(e_pk i).coeffs l| ≤ (1 : ℤ) := fun i l => by
    fin_cases i <;> fin_cases l <;> decide
  have hpk : ValidAdditiveRLWEKeys 5 witAdditiveBGVParams pk s :=
    ⟨hs_bd, ⟨a, e_pk, rfl, he_pk⟩, ⟨fun _ => e, isKSK_kskEncrypt 8 _ _ crsA _, fun _ => he⟩⟩
  have hpair (m : AdditiveBGVMsg 5 witAdditiveBGVParams) (hm : m.errBd = 9) :
      ValidAdditiveBGVPair 5 witAdditiveBGVParams s (some m)
        (some (9, PublicKey.encryptDet 5 pkCol (castPoly e) (castPoly e) (castPoly e)
          (castPoly (centerLiftPoly m.msg)))) := by
    have hc := collectivePK_encrypt_phase_and_noise_le 5 a s e_pk e e e
      (castPoly (centerLiftPoly m.msg)) _ (fun _ => rfl) hs_bd he_pk he he he
    exact ⟨hm.symm, _, by rw [hc.1, map_add, add_comm],
      fun l => by simpa only [hm, PublicKey.pkNoiseBound] using hc.2 l⟩
  have hp1 :
      ValidAdditiveBGVPair 5 witAdditiveBGVParams s (some witAdditiveBGVMsg1) (some (9, c₁)) :=
    hpair witAdditiveBGVMsg1 rfl
  have hp2 :
      ValidAdditiveBGVPair 5 witAdditiveBGVParams s (some witAdditiveBGVMsg2) (some (9, c₂)) :=
    hpair witAdditiveBGVMsg2 rfl
  clear_value s e_pk e a crsA pkCol pk c₁ c₂
  have hmul := witAdditiveBGV_mul_step
  have hadm := (Option.filter_eq_some_iff.mp (by simpa only [additiveBGVStep] using hmul)).2
  have hms : additiveBGVEvalPlain 5 witAdditiveBGVParams .mul
      [some witAdditiveBGVMsg1, some witAdditiveBGVMsg2] =
      some ⟨3434, witAdditiveBGVMsg1.msg * witAdditiveBGVMsg2.msg, hadm⟩ := by
    dsimp only [additiveBGVEvalPlain]
    split
    · next b hs =>
      cases Option.some.inj (hmul.symm.trans hs)
      rfl
    · next hs => exact absurd (hmul.symm.trans hs) (Option.some_ne_none _)
  have hct : additiveBGVEvalCt 5 witAdditiveBGVParams pk .mul [some (9, c₁), some (9, c₂)] =
      some (3434, RLWE.materializeCiphertext (mulRelin 8 5 pk.rlk c₁ c₂)) := by
    dsimp only [additiveBGVEvalCt]
    rw [hmul]
    rfl
  have hvp := validAdditiveBGVPair_eval 5 witAdditiveBGVParams hpk .mul _ _
    (List.Forall₂.cons hp1 (List.Forall₂.cons hp2 List.Forall₂.nil))
  rw [hms, hct] at hvp
  obtain ⟨_, e_mul, hph, he_mul⟩ := hvp
  have hdec := bgvAdditiveScheme_dec_exact_and_closeTo_ideal 5 witAdditiveBGVParams {0}
    law law law law law pk s ⟨3434, witAdditiveBGVMsg1.msg * witAdditiveBGVMsg2.msg, hadm⟩
    3434 _ e_mul hph he_mul
  exact ⟨_, 3434, _, hms, hct, hdec.1, hdec.2 (by decide), by norm_num⟩

-- W1a (IND-CPA^D bound) & W1b (full coalition): closed `0`-binder `IND-CPA^D` simulation bound
-- (`slack < 1`) at proper coalition `C = {0}` and exact `Adv = 1` in `0` decryption queries at
-- full coalition `C = Finset.univ` (`q = 2 ^ 40`), plus `W2` boundary (`q_D = 0, C = ∅`).
private example :
    let law := polyUniformPMF 2 1
    let A₁ : INDCPADAdversary (Option (AdditiveBGVMsg 5 witAdditiveBGVParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 40))) (AdditiveRLWEPublicKey 2 (2 ^ 40) 5 {0})
        AdditiveRLWEOp
        (Option (Negacyclic (ZMod (2 ^ 40)) 2 × ((i : ({0} : Finset (Fin 2))) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witAdditiveBGVMsg1) (some witAdditiveBGVMsg1))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A₀ : INDCPADAdversary (Option (AdditiveBGVMsg 5 witAdditiveBGVParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 40))) (AdditiveRLWEPublicKey 2 (2 ^ 40) 5 ∅)
        AdditiveRLWEOp
        (Option (Negacyclic (ZMod (2 ^ 40)) 2 × ((i : (∅ : Finset (Fin 2))) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (bgvAdditiveScheme 5 witAdditiveBGVParams {0} law law law law law) A₁ ≤
      indCPADSimAdvantage (bgvAdditiveScheme 5 witAdditiveBGVParams {0} law law law law law)
        (bgvAdditiveIdealDec 5 witAdditiveBGVParams {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 * witAdditiveBGVParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * witAdditiveBGVParams.smudgeBd + 1 : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * witAdditiveBGVParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * witAdditiveBGVParams.smudgeBd + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (bgvAdditiveScheme 5 witAdditiveBGVParams Finset.univ law law law law law)
      (bgvAdditiveFullCoalitionDistinguisher 5 witAdditiveBGVParams Finset.univ
        witAdditiveBGVMsg1 witAdditiveBGVMsg2) = 1 ∧
    indCPADAdvantage (bgvAdditiveScheme 5 witAdditiveBGVParams ∅ law law law law law) A₀ ≤
      indCPADSimAdvantage (bgvAdditiveScheme 5 witAdditiveBGVParams ∅ law law law law law)
        (bgvAdditiveIdealDec 5 witAdditiveBGVParams ∅) A₀ + 0 := by
  intro law A₁ A₀
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq₁ : DecQueryBounded A₁ 1 := fun _ => by
    simpa only [decQueryCost_enc, decQueryCost_dec, zero_add, add_zero] using
      (ProbOracleComp.isCostBounded_query decQueryCost
        (INDCPADQuery.enc (some witAdditiveBGVMsg1) (some witAdditiveBGVMsg1))).bind fun _ =>
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
          OracleComp.IsCostBounded.pure true 0
  have hq₀ : DecQueryBounded A₀ 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  have h1 := indCPADAdvantage_bgvAdditiveScheme_le 5 witAdditiveBGVParams {0} (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ _ => hlaw) A₁ hq₁
  have h4 := indCPADAdvantage_bgvAdditiveScheme_le 5 witAdditiveBGVParams ∅ (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ _ => hlaw) A₀ hq₀
  refine ⟨by simpa only [Nat.cast_one] using h1,
    by norm_num [witAdditiveBGVParams],
    indCPADAdvantage_bgvAdditive_fullCoalition_eq_one 5 witAdditiveBGVParams Finset.univ rfl
      law law law law law (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ => hlaw)
      witAdditiveBGVMsg1 witAdditiveBGVMsg2 (by decide),
    by simpa only [Nat.cast_zero, mul_zero, zero_mul] using h4⟩

-- W2 (boundaries `d = 0` and `n = 0`): verifies zero-slack `IND-CPA^D` bound at `d = 0` and
-- `n = 0` full-coalition separation without `hs`/`hpkErr`/`hu`/`hrlkErr`.
private example :
    let P_d0 : AdditiveRLWEParams 0 (2 ^ 40) 2 :=
      { hq := by norm_num, b := 8, ksLen := 5, q_le_gadget := by norm_num,
        secretBd := 1, pkErrBd := 1, uBd := 1, encErrBd := 1, kskBd := 1, maxErrBd := 10,
        smudgeBd := 0 }
    let P_n0 : AdditiveRLWEParams 2 (2 ^ 40) 0 :=
      { hq := by norm_num, b := 8, ksLen := 5, q_le_gadget := by norm_num,
        secretBd := 0, pkErrBd := 0, uBd := 0, encErrBd := 1, kskBd := 0, maxErrBd := 1,
        smudgeBd := 0 }
    let law0 := polyUniformPMF 0 1
    let law2 := polyUniformPMF 2 1
    let A_d0 : INDCPADAdversary (Option (AdditiveBGVMsg 5 P_d0))
        (Option (ℕ × Ciphertext 0 (2 ^ 40))) (AdditiveRLWEPublicKey 0 (2 ^ 40) 5 {0})
        AdditiveRLWEOp
        (Option (Negacyclic (ZMod (2 ^ 40)) 0 × ((i : ({0} : Finset (Fin 2))) → Negacyclic ℤ 0))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let m0 : AdditiveBGVMsg 5 P_n0 := ⟨1, Negacyclic.ofCoeffs ![0, 0],
      by norm_num [additiveBGVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    let m1 : AdditiveBGVMsg 5 P_n0 := ⟨1, Negacyclic.ofCoeffs ![1, 0],
      by norm_num [additiveBGVAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    indCPADAdvantage (bgvAdditiveScheme 5 P_d0 {0} law0 law0 law0 law0 law0) A_d0 ≤
      indCPADSimAdvantage (bgvAdditiveScheme 5 P_d0 {0} law0 law0 law0 law0 law0)
        (bgvAdditiveIdealDec 5 P_d0 {0}) A_d0 + 0 ∧
    indCPADAdvantage (bgvAdditiveScheme 5 P_n0 Finset.univ law2 law2 law2 law2 law2)
      (bgvAdditiveFullCoalitionDistinguisher 5 P_n0 Finset.univ m0 m1) = 1 := by
  intro P_d0 P_n0 law0 law2 A_d0 m0 m1
  have hlaw0 : ∀ p ∈ law0.support, ∀ l : Fin 0, |p.coeffs l| ≤ (1 : ℤ) := fun _ _ l => Fin.elim0 l
  have hlaw2 : ∀ p ∈ law2.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A_d0 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hd0 := indCPADAdvantage_bgvAdditiveScheme_le 5 P_d0 {0} (by decide)
    law0 law0 law0 law0 law0 (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0)
    (fun _ _ => hlaw0) A_d0 hq
  exact ⟨by simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using hd0,
    indCPADAdvantage_bgvAdditive_fullCoalition_eq_one 5 P_n0 Finset.univ rfl
      law2 law2 law2 law2 law2 (fun h _ => absurd rfl h) (fun h _ => absurd rfl h)
      (fun h _ => absurd rfl h) (fun _ => hlaw2) m0 m1 (by decide)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
