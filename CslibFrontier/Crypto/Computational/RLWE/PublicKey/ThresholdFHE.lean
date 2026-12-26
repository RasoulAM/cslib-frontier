/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Collective Threshold Public-Key Encryption `IND-CPA` from Module-LWE

Lifts the algebraic 1-round collective public-key aggregation in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean` to a word-level `n`-party
collective public-key encryption scheme on top of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [LyubashevskyPeikertRegev2010]):

1. **Word-level collective key aggregation** (`sumResidues`, `collectivePKWord`,
   `collectivePKWord_eq`, `computableInPolyTime_collectivePKWord`, `combinePKWord`): aggregates an
   arbitrary list of party public-key share bodies modulo `q` under a common mask word in uniform
   polynomial time, matching `ThresholdFHE.collectivePK` on encoded ciphertexts.
2. **Passive `(n - 1)`-corruption `IND-CPA` security** (`encCorruptShares`, `sampleCorruptShares`,
   `collectiveKeyGen`, `collectiveEncrypt`, `isPPTOn_collectiveKeyGen`,
   `collective_indCPAOf_of_decisionModuleLWEWith`): models `m κ` static passive corrupt parties
   whose `(s_i, e_i)` pairs are sampled honestly and exposed alongside the aggregated collective
   public key `pk_agg` (for `m κ + 1` parties total, with `1` honest party). Security is proved in
   two hops through `Encryption.advantage_publicKeyGame_le` from the same rank-one one-sample and
   two-sample `DecisionModuleLWEWith` assumptions as `PublicKey.Family`, introducing no new
   hardness assumption:
   - *Hop 1* (`Family.pk_indistinguishable`): replaces the honest party's public key by a uniform
     one-sample word (statistically for the sampled mask via `Family.closeTo_samplePKWord`, then by
     one-sample Module-LWE); by translation invariance on `Negacyclic (ZMod q) d`, the aggregated
     key `pk_agg` becomes uniform and independent of the exposed corrupt shares.
   - *Hop 2*: moves corrupt-share sampling into the adversary's `choose` phase and delegates
     directly to `PublicKey.Family.uniformPK_advantage_negligible` (two-sample Module-LWE).
3. **Collective fresh threshold decryption** (`collective_bgv_decrypt_eq`,
   `collective_bfv_decrypt_eq`, `collective_ckks_decrypt_error_le`): composes
   `ThresholdFHE.collectivePK_encrypt_phase_and_noise_le` with 1-round additive threshold decryption
   from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean`.

## Scope

Static passive corruption of all `m κ` parties other than one honest party (covering `m κ = 0`
as well), with no malicious-share zero-knowledge proofs, no adaptive corruption, and no
evaluation-key generation or circular-security assumptions. The collective key generator reuses
`PublicKey.Family`'s samplers directly for both the honest party and the exposed corrupt parties,
and `collective_indCPAOf_of_decisionModuleLWEWith` requires `IsPPTOn` on all five samplers (since
the reduction itself samples the `m κ` corrupt pairs).
`collectiveEncrypt` reads every message word totally as `d` residues modulo `q`, so the scheme
satisfies unrestricted `Encryption.INDCPAOf` (and `Encryption.INDCPAOn` via
`Encryption.INDCPAOf.indcpaOn`). Decryption correctness theorems are stated at the polynomial
level for `PublicKey.encryptDet` composed with `ThresholdFHE.collectivePK` and connect to the
word scheme via `collectivePKWord_eq` and `PublicKey.Family.eval_encrypt`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.sumResidues`: coefficientwise sum modulo `q` of residue lists.
* `Cslib.Crypto.RLWE.PublicKey.collectivePKWord`,
  `Cslib.Crypto.RLWE.PublicKey.combinePKWord`: word-level collective public-key aggregation.
* `Cslib.Crypto.RLWE.PublicKey.encCorruptShares`,
  `Cslib.Crypto.RLWE.PublicKey.sampleCorruptShares`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveEncrypt`: corrupt-view collective key generation and
  encryption.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.collectivePKWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectivePKWord`: correctness and uniform
  polynomial-time realizability of `collectivePKWord`.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_collectiveKeyGen`: uniform strict PPT realizability of
  `collectiveKeyGen`.
* `Cslib.Crypto.RLWE.PublicKey.collective_indCPAOf_of_decisionModuleLWEWith`: unrestricted
  `Encryption.INDCPAOf` of the collective scheme with `m κ` exposed corrupt parties from
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.collective_bgv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.collective_bfv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.collective_ckks_decrypt_error_le`: 1-round threshold BGV, BFV, and
  CKKS decryption correctness/error bounds for fresh encryptions under `collectivePK`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Word-Level Collective Public-Key Aggregation -/

/-- Coefficientwise sum modulo `q` of a list of residue lists, padded to length `d`. -/
@[expose] def sumResidues (d q : ℕ) (bodies : List (List ℕ)) : List ℕ :=
  (List.range d).map fun i => (bodies.map fun b => b.getD i 0).sum % q

private theorem sumResidues_eq {d q : ℕ} (bodies : List (List ℕ)) :
    sumResidues d q bodies =
      polyResidues ((bodies.map (decodePolyResidues d q)).sum).coeffs := by
  have hsum (bs : List (List ℕ)) (i : Fin d) :
      (((bs.map fun b => b.getD i.val 0).sum : ℕ) : ZMod q) =
        ((bs.map (decodePolyResidues d q)).sum).coeffs i := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, coeffs_add, Pi.add_apply, ih]
      simp [decodePolyResidues]
  apply List.ext_getElem (by simp [sumResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [sumResidues] using hi
  simp only [sumResidues, List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    ← ZMod.val_natCast]
  exact congrArg ZMod.val (hsum bodies ⟨i, hid⟩)

/-- Word-level aggregation of party public-key share body residue lists under a common mask `a`. -/
@[expose] def collectivePKWord (d q : ℕ) (a : List ℕ) (bodies : List (List ℕ)) : List Bool :=
  ctWord d q (padResidues d q a) (sumResidues d q bodies)

/-- `collectivePKWord` agrees with `encodeCiphertext ∘ ThresholdFHE.collectivePK` on
`polyResidues`. -/
theorem collectivePKWord_eq {d q n : ℕ} [NeZero q] (a : Negacyclic (ZMod q) d)
    (shares : Fin n → Ciphertext d q) :
    collectivePKWord d q (polyResidues a.coeffs)
        (List.ofFn fun i => polyResidues (shares i).body.coeffs) =
      encodeCiphertext (ThresholdFHE.collectivePK a shares) := by
  rw [collectivePKWord, padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    sumResidues_eq]
  change ctWord d q (polyResidues a.coeffs) _ = _
  have hbody : ((List.ofFn fun i => polyResidues (shares i).body.coeffs).map
      (decodePolyResidues d q)).sum = (ThresholdFHE.collectivePK a shares).body := by
    simp [ThresholdFHE.collectivePK, List.map_ofFn, Function.comp_def,
      decodePolyResidues_polyResidues, List.sum_ofFn]
  rw [hbody]
  exact ctWord_eq (ThresholdFHE.collectivePK a shares)

/-- `collectivePKWord` is computable in uniform polynomial time for unary `d`, binary `q`, and
framed residue-list inputs. -/
theorem computableInPolyTime_collectivePKWord {d q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List (List ℕ) => collectivePKWord (d p.1) (q p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) encPolyVecResidues)) encBits := by
  realize_ppt [collectivePKWord, sumResidues, ctWord]

/-! ### 2. Corrupt-View Collective Scheme and `IND-CPA` Security -/

/-- Bit-string encoding of a list of corrupt parties' `(s_i, e_i)` residue pairs. -/
abbrev encCorruptShares : List (List ℕ × List ℕ) ↪ List Bool :=
  encList (encProd (encList encNat) (encList encNat))

/-- Sum of corrupt parties' public-key body contributions `a * s_i + η • e_i` in
`Negacyclic (ZMod q) d`. -/
private def corruptBodySum (d q η : ℕ) (a : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ)) : Negacyclic (ZMod q) d :=
  (corr.map fun p =>
    a * decodePolyResidues d q p.1 + (η : ZMod q) • decodePolyResidues d q p.2).sum

/-- Add the corrupt parties' public-key share bodies `a * s_i + η • e_i` to an honest public-key
word `pk`. -/
@[expose] def combinePKWord (d q η : ℕ) (pk : List Bool)
    (corr : List (List ℕ × List ℕ)) : List Bool :=
  let key := decodeRLWEBatchResidues 1 d pk
  let a := padResidues d q (key.1.headD [])
  collectivePKWord d q a (key.2.headD [] :: corr.map fun p => mulAddRes d q η a p.1 p.2)

private theorem combinePKWord_encodeCiphertext {d q : ℕ} [NeZero q] (η : ℕ)
    (pk : Ciphertext d q) (corr : List (List ℕ × List ℕ)) :
    combinePKWord d q η (encodeCiphertext pk) corr =
      encodeCiphertext ⟨pk.mask, pk.body + corruptBodySum d q η pk.mask corr⟩ := by
  rw [combinePKWord, collectivePKWord, decode_encodeCiphertext]
  dsimp only
  rw [List.headD_cons, List.headD_cons]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues, sumResidues_eq]
  have hbody : ((polyResidues pk.body.coeffs ::
      corr.map fun p => mulAddRes d q η (polyResidues pk.mask.coeffs) p.1 p.2).map
      (decodePolyResidues d q)).sum = pk.body + corruptBodySum d q η pk.mask corr := by
    simp only [List.map_cons, List.sum_cons, decodePolyResidues_polyResidues, corruptBodySum,
      List.map_map, Function.comp_def, mulAddRes_eq]
  rw [hbody]
  exact ctWord_eq ⟨pk.mask, pk.body + corruptBodySum d q η pk.mask corr⟩

/-- Sample `m κ` independent corrupt parties' `(s_i, e_i)` residue pairs from `F`. -/
noncomputable def sampleCorruptShares (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List (List ℕ × List ℕ)) :=
  OracleComp.replicate (m κ) do
    let s ← F.sampleS κ
    let e ← F.sampleEPk κ
    return (s, e)

/-- Collective key generation exposing the aggregated public key `pk_agg` together with all `m κ`
corrupt parties' `(s_i, e_i)` pairs, while retaining the honest party's secret key `sk_h`. -/
noncomputable def collectiveKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let corr ← sampleCorruptShares F m κ
  let pk_agg := combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr
  return (encProd encBits encBits (pk_agg, encCorruptShares corr), sk_h)

/-- Encryption under a collective public-key view `(pk_agg, corruptShares)`: extracts `pk_agg`
and runs `F.encrypt`. -/
noncomputable def collectiveEncrypt (F : Family) (κ : ℕ) (pkView msg : List Bool) :
    ProbComp (List Bool) :=
  F.encrypt κ ((Decoder.pair Decoder.bits Decoder.bits).decode pkView).1 msg

private theorem isPPTOn_sampleCorruptShares {F : Family} {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary encCorruptShares (sampleCorruptShares F m) := by
  have hpair : IsPPTOn encUnary (encProd (encList encNat) (encList encNat)) (fun κ => do
      let s ← F.sampleS κ
      let e ← F.sampleEPk κ
      return (s, e)) := by realize_ppt
  exact hpair.replicate hm

/-- `collectiveKeyGen` is uniform strict PPT when parameters (`d, m` unary; `q, η` binary) are
polynomial-time and the key samplers `sampleS, sampleEPk` are uniform strict PPT. -/
theorem isPPTOn_collectiveKeyGen {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (collectiveKeyGen F m) := by
  have := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have := isPPTOn_sampleCorruptShares hm hS hEPk
  realize_ppt [collectiveKeyGen, combinePKWord, collectivePKWord, sumResidues, ctWord, mulAddRes]

private def pkShiftEquiv {d q : ℕ} (η : ℕ) (corr : List (List ℕ × List ℕ)) :
    (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) ≃
      (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) where
  toFun p := (p.1, p.2 + corruptBodySum d q η p.1 corr)
  invFun p := (p.1, p.2 - corruptBodySum d q η p.1 corr)
  left_inv p := by simp
  right_inv p := by simp

private noncomputable def idealPKView (F : Family) (m : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_u =>
    (ProbComp.eval (sampleCorruptShares F m κ)).map fun corr =>
      encProd encBits encBits (pk_u, encCorruptShares corr)

private theorem idealPKView_eq_lift (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ((ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_h =>
      (ProbComp.eval (sampleCorruptShares F m κ)).map fun corr =>
        encProd encBits encBits
          (combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr, encCorruptShares corr)) =
      idealPKView F m κ := by
  rw [idealPKView, uniformEnsemble_one]
  simp only [pmf_norm, Function.comp_def, PMF.map]
  pmf_hoist (ProbComp.eval (sampleCorruptShares F m κ))
  pmf_swap with corr
  relabel_uniform (pkShiftEquiv (F.η κ) corr)
  refine congrArg PMF.pure
    (congrArg (fun x => encProd encBits encBits (x, encCorruptShares corr)) ?_)
  rw [combinePKWord_encodeCiphertext]
  simp [pkShiftEquiv]

/-- **Chosen-message security of `n`-party collective public-key encryption** against `m κ` static
passive corrupt parties (`n = m κ + 1`, one honest party): under the same rank-one one-sample and
two-sample `DecisionModuleLWEWith` assumptions as `PublicKey.Family`, with `η` coprime to `q` and
uniform strict PPT samplers, `(collectiveKeyGen F m, collectiveEncrypt F)` satisfies unrestricted
`Encryption.INDCPAOf` even when all `m κ` corrupt parties' `(s_i, e_i)` pairs are exposed alongside
the aggregated public key. -/
theorem collective_indCPAOf_of_decisionModuleLWEWith {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (collectiveKeyGen F m) (collectiveEncrypt F) := by
  intro adversary hadversary
  have hcorr_ppt := isPPTOn_sampleCorruptShares hm hS hEPk
  have henc_ppt : IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pkView, msg⟩ => collectiveEncrypt F κ pkView msg) := by
    have := Family.isPPTOn_encrypt hd hq hη hU hE0 hE1
    realize_ppt [collectiveEncrypt]
  let liftD : Distinguisher := fun κ pk_h => do
    let corr ← sampleCorruptShares F m κ
    let pkView := encProd encBits encBits
      (combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr, encCorruptShares corr)
    Encryption.keyDistinguisher (collectiveEncrypt F) adversary κ pkView
  have hD_ppt : IsPPT encBool liftD := by
    have := Encryption.isPPT_keyDistinguisher henc_ppt hadversary
    realize_ppt [liftD, combinePKWord, collectivePKWord, sumResidues, ctWord, mulAddRes]
  let idealAdv : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk_u => do
        let corr ← sampleCorruptShares F m κ
        adversary.choose κ (encProd encBits encBits (pk_u, encCorruptShares corr))
      guess := adversary.guess }
  have hidealAdv_ppt : idealAdv.IsPPT encBits :=
    { choose := by
        have := hadversary.choose.on
        realize_ppt [idealAdv]
      guess := hadversary.guess }
  have h₁ := Family.pk_indistinguishable hq hη hcop hpk liftD hD_ppt
  have h₂ := Family.uniformPK_advantage_negligible hd hq hη hcop henc idealAdv hidealAdv_ppt
  have hgame_eq (bit : Bool) (κ : ℕ) :
      Encryption.publicKeyGame (idealPKView F m κ) (collectiveEncrypt F) adversary bit κ =
        Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt idealAdv bit κ := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, idealPKView, collectiveEncrypt,
      idealAdv, pmf_norm, Function.comp_def, Decoder.decode_enc, ↓reduceIte]
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.game (collectiveKeyGen F m) (collectiveEncrypt F)
          adversary false κ))
        (ProbComp.eval (Encryption.game (collectiveKeyGen F m) (collectiveEncrypt F)
          adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (F.keyGen κ)).map Prod.fst) (liftD κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          (liftD κ)) +
      Game.advantage
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt idealAdv false κ)
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt idealAdv true κ) := fun κ => by
    rw [Encryption.eval_game_eq_publicKeyGame, Encryption.eval_game_eq_publicKeyGame]
    refine (Encryption.advantage_publicKeyGame_le _ (idealPKView F m κ) _ adversary κ).trans ?_
    have hreal : distinguishingGame ((ProbComp.eval (collectiveKeyGen F m κ)).map Prod.fst)
          (Encryption.keyDistinguisher (collectiveEncrypt F) adversary κ) =
        distinguishingGame ((ProbComp.eval (F.keyGen κ)).map Prod.fst) (liftD κ) := by
      simp only [distinguishingGame_eq_bind, collectiveKeyGen, liftD, pmf_norm]
    have hideal : distinguishingGame (idealPKView F m κ)
          (Encryption.keyDistinguisher (collectiveEncrypt F) adversary κ) =
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          (liftD κ) := by
      rw [← idealPKView_eq_lift F m κ]
      simp only [distinguishingGame_eq_bind, liftD, pmf_norm]
    rw [hreal, hideal, hgame_eq false κ, hgame_eq true κ]
  negligible using hle

/-! ### 3. Collective Fresh Threshold Decryption Correctness -/

/-- **Collective BGV fresh decryption correctness** (`η = t`): encrypting `centerLiftPoly m` under
an honest `n`-party `collectivePK` and running 1-round additive `ThresholdFHE.bgvDecrypt` recovers
`m` whenever `2 * ((t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e') + n * t * B_sm) < q`.
-/
theorem collective_bgv_decrypt_eq {d t q n B_s B_e B_u B_e' B_sm : ℕ} [NeZero t]
    (a : Negacyclic (ZMod q) d) (s e e_sm : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (shares : Fin n → Ciphertext d q)
    (hshares : ∀ i : Fin n,
      shares i = keyGenDet t (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hq : 2 * ((t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e') + n * t * B_sm) < q) :
    let ct := encryptDet t (ThresholdFHE.collectivePK a shares)
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly m))
    ThresholdFHE.bgvDecrypt t Finset.univ ct
      (fun i => ThresholdFHE.bgvPartial t ct (castPoly (s i)) (e_sm i)) = m := by
  obtain ⟨hph, hbd⟩ := ThresholdFHE.collectivePK_encrypt_phase_and_noise_le t a s e u e₀ e₁
    (castPoly (centerLiftPoly m)) shares hshares hs he hu he₀ he₁
  let v := (∑ i : Fin n, e i) * u + e₁ - e₀ * (∑ i : Fin n, s i)
  refine ThresholdFHE.bgv_decrypt_correct (castPoly (∑ i : Fin n, s i))
    (fun i => castPoly (s i)) (by simp only [map_sum]) _ (centerLiftPoly m + (t : ℤ) • v) m e_sm
    (by rw [hph, map_add, add_comm])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun r => ?_) hsm hq
  have hm := abs_centerLiftPoly_le m r
  have hv := mul_le_mul_of_nonneg_left (hbd r) (Int.natCast_nonneg t)
  have htri := abs_add_le ((centerLiftPoly m).coeffs r) ((t : ℤ) * v.coeffs r)
  rw [abs_mul, Int.abs_natCast] at htri
  simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- **Collective BFV fresh decryption correctness** (`η = 1`): encrypting `Δ • plainLift m` under
an honest `n`-party `collectivePK` and running 1-round additive `ThresholdFHE.bfvDecrypt` recovers
`m` whenever
`2 * (t * (pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem collective_bfv_decrypt_eq {d t q n B_s B_e B_u B_e' B_sm : ℕ} [NeZero t]
    (a : Negacyclic (ZMod q) d) (s e e_sm : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (shares : Fin n → Ciphertext d q)
    (hshares : ∀ i : Fin n,
      shares i = keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := encryptDet 1 (ThresholdFHE.collectivePK a shares)
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))
    ThresholdFHE.bfvDecrypt t Finset.univ ct
      (fun i => ThresholdFHE.bfvPartial ct (castPoly (s i)) (e_sm i)) = m := by
  obtain ⟨hph, hbd⟩ := ThresholdFHE.collectivePK_encrypt_phase_and_noise_le 1 a s e u e₀ e₁
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) shares hshares hs he hu he₀ he₁
  exact ThresholdFHE.bfv_decrypt_correct (castPoly (∑ i : Fin n, s i))
    (fun i => castPoly (s i)) (by simp only [map_sum]) _ m _ e_sm
    (by simpa only [Nat.cast_one, one_smul, map_add, add_comm] using hph) hbd hsm hq

/-- **Collective CKKS fresh approximate decryption error bound** (`η = 1`): encrypting an integer
encoding `v_msg` of `target` within `ε_m` under an honest `n`-party `collectivePK` and running
1-round additive `ThresholdFHE.ckksDecrypt` recovers `target j` within
`(ε_m + d * (pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + n * B_sm)) / Δ`. -/
theorem collective_ckks_decrypt_error_le {d q n B_s B_e B_u B_e' B_sm : ℕ}
    (hd : d ≠ 0) {Δ ε_m : ℝ} (hΔ : 0 < Δ)
    (a : Negacyclic (ZMod q) d) (s e e_sm : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ v_msg : Negacyclic ℤ d) (target : Fin (d / 2) → ℂ)
    (shares : Fin n → Ciphertext d q)
    (hshares : ∀ i : Fin n,
      shares i = keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hm : ∀ j' : Fin (d / 2), ‖CKKS.embedInt hd v_msg j' - (Δ : ℂ) * target j'‖ ≤ ε_m)
    (hnowrap : ∀ r : Fin d,
      |((v_msg + ((∑ i : Fin n, e i) * u + e₁ - e₀ * (∑ i : Fin n, s i)) -
        ∑ i : Fin n, e_sm i).coeffs r : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let ct := encryptDet 1 (ThresholdFHE.collectivePK a shares)
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly v_msg)
    ‖ThresholdFHE.ckksDecrypt hd Δ Finset.univ ct
        (fun i => ThresholdFHE.partialScaled 1 ct (castPoly (s i)) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' : ℝ) +
        (n : ℝ) * (B_sm : ℝ))) / Δ := by
  obtain ⟨hph, hbd⟩ := ThresholdFHE.collectivePK_encrypt_phase_and_noise_le 1 a s e u e₀ e₁
    (castPoly v_msg) shares hshares hs he hu he₀ he₁
  simpa only [Finset.card_univ, Fintype.card_fin] using
    ThresholdFHE.ckks_decrypt_approx_error_of_sum hd hΔ Finset.univ
      (castPoly (∑ i : Fin n, s i)) (fun i => castPoly (s i)) (by simp only [map_sum])
      _ v_msg _ e_sm target
      (by simpa only [Nat.cast_one, one_smul, map_add, add_comm] using hph)
      hm hbd (fun i _ => hsm i) hnowrap j

/-! ### 4. Inline Witnesses -/

-- W1: Word-level `collectivePKWord_eq` on 2 concrete key shares at `d = 2, q = 97`.
private example :
    let a : Negacyclic (ZMod 97) 2 := ofCoeffs ![5, 7]
    let shares : Fin 2 → Ciphertext 2 97 :=
      ![keyGenDet 1 (ofCoeffs ![1, 0]) a (ofCoeffs ![1, 1]),
        keyGenDet 1 (ofCoeffs ![0, 1]) a (ofCoeffs ![2, 0])]
    collectivePKWord 2 97 (polyResidues a.coeffs)
        (List.ofFn fun i => polyResidues (shares i).body.coeffs) =
      encodeCiphertext (ThresholdFHE.collectivePK a shares) :=
  collectivePKWord_eq _ _

-- W2: 2-party collective BGV and BFV decryption with ternary secrets/errors/smudging at
-- `d = 2, t = 3, q = 97` (`pkNoiseBound 2 2 2 1 1 = 9`, margins `68 < 97` and `70 < 97`).
private example (a : Negacyclic (ZMod 97) 2) (s e e_sm : Fin 2 → Negacyclic ℤ 2)
    (u e₀ e₁ : Negacyclic ℤ 2) (m : Negacyclic (ZMod 3) 2)
    (hs : ∀ i r, |(s i).coeffs r| ≤ 1) (he : ∀ i r, |(e i).coeffs r| ≤ 1)
    (hu : ∀ r, |u.coeffs r| ≤ 1) (he₀ : ∀ r, |e₀.coeffs r| ≤ 1) (he₁ : ∀ r, |e₁.coeffs r| ≤ 1)
    (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ 1) :
    let ctBgv := encryptDet 3
      (ThresholdFHE.collectivePK a fun i => keyGenDet 3 (castPoly (s i)) a (castPoly (e i)))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly m))
    let ctBfv := encryptDet 1
      (ThresholdFHE.collectivePK a fun i => keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift m))
    ThresholdFHE.bgvDecrypt 3 Finset.univ ctBgv
      (fun i => ThresholdFHE.bgvPartial 3 ctBgv (castPoly (s i)) (e_sm i)) = m ∧
    ThresholdFHE.bfvDecrypt 3 Finset.univ ctBfv
      (fun i => ThresholdFHE.bfvPartial ctBfv (castPoly (s i)) (e_sm i)) = m :=
  ⟨collective_bgv_decrypt_eq a s e e_sm u e₀ e₁ m _ (fun _ => rfl) hs he hu he₀ he₁ hsm
      (by norm_num [pkNoiseBound]),
   collective_bfv_decrypt_eq a s e e_sm u e₀ e₁ m _ (fun _ => rfl) hs he hu he₀ he₁ hsm
      (by norm_num [pkNoiseBound])⟩

-- W3: 2-party collective CKKS approximate decryption with ternary secrets/errors/smudging at
-- `d = 2, q = 2 ^ 14, Δ = 2 ^ 12, ε_m = 1` (`pkNoiseBound 2 2 2 1 1 = 9`, `hnowrap` `4108 < 8192`,
-- error bound `23 / 4096 < 1 / 100`).
private example (j : Fin (2 / 2)) :
    let a : Negacyclic (ZMod (2 ^ 14)) 2 := ofCoeffs ![3, 5]
    let s : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e_sm : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![-1, 0]]
    let u : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let e₀ : Negacyclic ℤ 2 := ofCoeffs ![0, 1]
    let e₁ : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let v_msg : Negacyclic ℤ 2 := (4097 : ℤ) • (1 : Negacyclic ℤ 2)
    let ct := encryptDet 1
      (ThresholdFHE.collectivePK a fun i => keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly v_msg)
    s 0 ≠ s 1 ∧
      ‖ThresholdFHE.ckksDecrypt (by decide : 2 ≠ 0) (4096 : ℝ) Finset.univ ct
          (fun i => ThresholdFHE.partialScaled 1 ct (castPoly (s i)) (e_sm i)) j - 1‖ <
        1 / 100 := by
  intro a s e e_sm u e₀ e₁ v_msg ct
  have hle := collective_ckks_decrypt_error_le (d := 2) (q := 2 ^ 14) (n := 2)
    (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1) (Δ := 4096) (ε_m := 1)
    (by decide) (by norm_num) a s e e_sm u e₀ e₁ v_msg (fun _ => (1 : ℂ)) _
    (fun _ => rfl)
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [s])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [e])
    (fun r => by fin_cases r <;> simp [u])
    (fun r => by fin_cases r <;> simp [e₀])
    (fun r => by fin_cases r <;> simp [e₁])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [e_sm])
    (fun j' => by
      simp only [v_msg, zsmul_eq_mul, mul_one]
      norm_num)
    (fun r => by
      have hv_bd : |v_msg.coeffs r| ≤ (4097 : ℤ) := by
        fin_cases r <;> norm_num [v_msg, coeffs_smul, coeffs_one]
      have ⟨_, hpk_bd⟩ := ThresholdFHE.collectivePK_encrypt_phase_and_noise_le
        (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) 1 a s e u e₀ e₁
        (castPoly v_msg) _ (fun _ => rfl)
        (fun i r => by fin_cases i <;> fin_cases r <;> simp [s])
        (fun i r => by fin_cases i <;> fin_cases r <;> simp [e])
        (fun r => by fin_cases r <;> simp [u])
        (fun r => by fin_cases r <;> simp [e₀])
        (fun r => by fin_cases r <;> simp [e₁])
      have hsm_bd : |(∑ i : Fin 2, e_sm i).coeffs r| ≤ (2 : ℤ) := by
        fin_cases r <;> simp [e_sm, Fin.sum_univ_two]
      have hpk' : |((∑ i : Fin 2, e i) * u + e₁ - e₀ * (∑ i : Fin 2, s i)).coeffs r| ≤ (9 : ℤ) :=
        (hpk_bd r).trans (by norm_num [pkNoiseBound])
      have htri1 := abs_sub
        ((v_msg + ((∑ i : Fin 2, e i) * u + e₁ - e₀ * (∑ i : Fin 2, s i))).coeffs r)
        ((∑ i : Fin 2, e_sm i).coeffs r)
      have htri2 := abs_add_le (v_msg.coeffs r)
        (((∑ i : Fin 2, e i) * u + e₁ - e₀ * (∑ i : Fin 2, s i)).coeffs r)
      have h1 : |((v_msg + ((∑ i : Fin 2, e i) * u + e₁ - e₀ * (∑ i : Fin 2, s i)) -
          ∑ i : Fin 2, e_sm i).coeffs r)| ≤ (4108 : ℤ) := by
        simp only [coeffs_sub, coeffs_add, Pi.sub_apply, Pi.add_apply] at htri1 htri2 hpk' ⊢
        omega
      have h1R : |(((v_msg + ((∑ i : Fin 2, e i) * u + e₁ - e₀ * (∑ i : Fin 2, s i)) -
          ∑ i : Fin 2, e_sm i).coeffs r : ℤ) : ℝ)| ≤ 4108 := by exact_mod_cast h1
      exact lt_of_le_of_lt h1R (by norm_num))
    j
  exact ⟨fun h => by have := congrArg (fun p => p.coeffs 0) h; simp [s] at this,
    hle.trans_lt (by norm_num [pkNoiseBound])⟩

-- W4: Concrete growing `PublicKey.Family` (`d κ = κ + 1`, `q κ = 2 * κ + 3`, `η κ = 1`, random
-- binary samplers) directly instantiating `computableInPolyTime_collectivePKWord`,
-- `isPPTOn_collectiveKeyGen` (for both `m κ = κ` and `m κ = 0`), and
-- `collective_indCPAOf_of_decisionModuleLWEWith` (given `hpk` and `henc`).
private example :
    let F : Family :=
      { d := fun κ => κ + 1
        q := fun κ => 2 * κ + 3
        η := fun _ => 1
        neZero_q := fun _ => ⟨by omega⟩
        sampleS := fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2) }
    ComputableInPolyTime
        (fun p : ℕ × List ℕ × List (List ℕ) => collectivePKWord (F.d p.1) (F.q p.1) p.2.1 p.2.2)
        (encProd encUnary (encProd (encList encNat) encPolyVecResidues)) encBits ∧
      IsPPTOn encUnary (encProd encBits encBits) (collectiveKeyGen F (fun κ => κ)) ∧
      IsPPTOn encUnary (encProd encBits encBits) (collectiveKeyGen F (fun _ => 0)) ∧
      (DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw →
        Encryption.INDCPAOf encBits (collectiveKeyGen F (fun κ => κ)) (collectiveEncrypt F)) := by
  intro F
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hd : ComputableInPolyTime F.d encUnary encUnary := by realize_ppt [F]
  have hq : ComputableInPolyTime F.q encUnary encNat := by realize_ppt [F]
  have hη : ComputableInPolyTime F.η encUnary encNat := ComputableInPolyTime.const 1
  have hm : ComputableInPolyTime (fun κ => κ) encUnary encUnary := by realize_ppt
  have hm0 : ComputableInPolyTime (fun _ => 0) encUnary encUnary := ComputableInPolyTime.const 0
  have hS : IsPPTOn encUnary (encList encNat) F.sampleS := by realize_ppt [F]
  have hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ) := fun _ => Nat.coprime_one_left _
  exact ⟨computableInPolyTime_collectivePKWord hd hq,
    isPPTOn_collectiveKeyGen hd hq hη hm hS hS,
    isPPTOn_collectiveKeyGen hd hq hη hm0 hS hS,
    fun hpk henc => collective_indCPAOf_of_decisionModuleLWEWith
      hd hq hη hm hS hS hS hS hS hcop hpk henc⟩

end Cslib.Crypto.RLWE.PublicKey
