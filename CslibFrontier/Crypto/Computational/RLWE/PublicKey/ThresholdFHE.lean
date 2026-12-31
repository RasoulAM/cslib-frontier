/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Static-Passive Additive `n`-of-`n` Collective Public-Key Encryption `IND-CPA` from Module-LWE

Lifts the algebraic 1-round collective public-key aggregation in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean` to a word-level
static-passive additive `n`-of-`n` collective public-key encryption scheme on top of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [LyubashevskyPeikertRegev2010]):

1. **Word-level collective key aggregation** (`collectivePKWord`, `collectivePKWord_eq`,
   `computableInPolyTime_collectivePKWord`): delegates to
   `ThresholdFHE.collectivePKResidues` to aggregate a non-empty list of party public-key share
   bodies modulo `q` under a common mask word in uniform polynomial time (rejecting empty share
   lists with `none` to prevent trivial zero-key aggregation), matching
   `ThresholdFHE.collectivePK` on encoded ciphertexts.
2. **Static-passive `(n - 1)`-corruption `IND-CPA` security** (`encCorruptShares`,
   `passiveCollectiveKeyGen`, `eval_passiveCollectiveKeyGen`, `isPPTOn_passiveCollectiveKeyGen`,
   `passiveCollective_indCPAOn_of_decisionModuleLWEWith`): models `m κ` static passive corrupt
   parties whose `(s_i, e_i)` pairs are sampled honestly and exposed in the auxiliary slot of
   `(encCorruptShares corr, pk_agg)` (for `m κ + 1` parties total, with `1` honest party), paired
   with the matching aggregate secret key `sk_agg = sumResidues d q (s_h :: corr.map Prod.fst)`.
   Encryption reuses `PublicKey.encryptWithAuxKey` directly. Security follows from
   `PublicKey.Family.pk_indistinguishable` (via `ComputationallyIndistinguishable.bind` and
   `Equiv.prodShear` translation invariance on `Negacyclic (ZMod q) d`) composed with
   `PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable`, introducing no new hardness assumption.
3. **Collective fresh threshold decryption and 1-round key switching** (`collective_bgv_decrypt_eq`,
   `collective_bfv_decrypt_eq`, `collective_ckks_decrypt_error_le`, `PCKSPartyInput`,
   `encPCKSParty`, `collectivePCKSResidues`, `CKSPartyInput`, `encCKSParty`,
   `collectiveCKSResidues`): composes `ThresholdFHE.collectivePK_encrypt_phase_and_noise_le` with
   1-round additive threshold decryption from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean`, and composes
   `ThresholdFHE.pcks{Share,Combine}Residues` and `ThresholdFHE.cks{Share,Combine}Residues` into
   end-to-end 1-round multiparty `PCKS` and `CKS` protocol evaluators.

## Scope

Additive `n`-of-`n` sharing (`n = m κ + 1`, one honest party, `m κ` static passive corruptions,
covering `m κ = 0` as well), not `t`-of-`n` threshold access structures. There are no
malicious-share zero-knowledge proofs (active/rushing adversaries can cancel the honest share via
a rogue-key attack; see inline witness W5), no adaptive corruption, no evaluation-key generation
or circular-security assumptions, and no partial-decryption oracle or `IND-CPA^D` security notion.
The static-passive collective key generator reuses `PublicKey.Family`'s samplers directly for both
the honest party and the exposed corrupt parties, exposes the sampled `(s_i, e_i)` residue lists
rather than internal random coins of `F.sampleS` / `F.sampleEPk`, returns the aggregate secret key
`sk_agg` matching `pk_agg` so `(passiveCollectiveKeyGen F m, encryptWithAuxKey F)` is functionally
consistent with `bfvDecryptWord` / `bgvDecryptWord` (while distributed execution uses Section 3's
1-round partial decryption), and `passiveCollective_indCPAOn_of_decisionModuleLWEWith` requires
`IsPPTOn` on all five samplers.
Compare `ThresholdFHE.corruptShareCt_indistinguishable_of_moduleLWEWith` in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Concrete.lean`, which treats symmetric-key,
one-time fixed-two-message ciphertexts without a public key.
`PublicKey.encryptWithAuxKey` validates canonical public-key framing and canonical length-`d`
residue plaintexts modulo `q`, so security holds as `Encryption.INDCPAOn F.validMessages`.
`collectivePKWord` and `passiveCollectiveKeyGen` are non-exposed;
ordinary `module` importers connect them to `ThresholdFHE.collectivePK` and `PublicKey.encryptDet`
through `collectivePKWord_eq`, `eval_passiveCollectiveKeyGen`,
`PublicKey.encryptWithAuxKey_encProd`, and `PublicKey.Family.eval_encrypt`, and reuse the shared
corrupt-share helpers via `corruptBodySum`, `combinePKWord`, `combinePKWord_encodeCiphertext`,
`computableInPolyTime_combinePKWord`, `sampleCorruptShares`, `eval_sampleCorruptShares`, and
`isPPTOn_sampleCorruptShares`.

Registered in the result registry entry `threshold-collective-pk-rlwe`
(`CslibFrontierResults.Entries.ThresholdCollectiveRLWE`).

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.collectivePKWord`: fail-closed word-level collective public-key
  aggregation returning `none` on an empty share list.
* `Cslib.Crypto.RLWE.PublicKey.corruptBodySum`,
  `Cslib.Crypto.RLWE.PublicKey.padPolyVec`,
  `Cslib.Crypto.RLWE.PublicKey.combinePKWord`,
  `Cslib.Crypto.RLWE.PublicKey.sampleCorruptShares` (interface lemma `eval_sampleCorruptShares`):
  shared corrupt-share public-key body sum, word-level body aggregator, and static-passive
  corrupt-share sampler reused across collective evaluation-key modules.
* `Cslib.Crypto.RLWE.PublicKey.encCorruptShares`,
  `Cslib.Crypto.RLWE.PublicKey.passiveCollectiveKeyGen`: corrupt-share encoding and static-passive
  corrupt-view collective key generation (paired with `PublicKey.encryptWithAuxKey` and returning
  the matching aggregate secret key `sk_agg`).
* `Cslib.Crypto.RLWE.PublicKey.PCKSPartyInput`, `Cslib.Crypto.RLWE.PublicKey.encPCKSParty`,
  `Cslib.Crypto.RLWE.PublicKey.collectivePCKSResidues`: party-input record, `enc_structure`
  encoding, and end-to-end 1-round collective public-key switching (`PCKS`) protocol delegating to
  `ThresholdFHE.pcksShareResidues` and `ThresholdFHE.pcksCombineResidues`.
* `Cslib.Crypto.RLWE.PublicKey.CKSPartyInput`, `Cslib.Crypto.RLWE.PublicKey.encCKSParty`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveCKSResidues`: party-input record, `enc_structure`
  encoding, and end-to-end 1-round collective key-switching (`CKS`) protocol delegating to
  `ThresholdFHE.cksShareResidues` and `ThresholdFHE.cksCombineResidues`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.collectivePKWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectivePKWord`: correctness on non-empty
  share vectors and uniform polynomial-time realizability of `collectivePKWord`.
* `Cslib.Crypto.RLWE.PublicKey.corruptBodySum_eq`,
  `Cslib.Crypto.RLWE.PublicKey.padPolyVec_length`,
  `Cslib.Crypto.RLWE.PublicKey.padPolyVec_getD`,
  `Cslib.Crypto.RLWE.PublicKey.padPolyVec_map_padResidues`,
  `Cslib.Crypto.RLWE.PublicKey.combinePKWord_encodeCiphertext`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_combinePKWord`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_sampleCorruptShares`,
  `Cslib.Crypto.RLWE.PublicKey.pk_eq_collectivePK`,
  `Cslib.Crypto.RLWE.PublicKey.sum_sShares_eq`,
  `Cslib.Crypto.RLWE.PublicKey.collectivePK_ct_phase_bd`: interface lemmas, uniform
  polynomial-time / PPT certificates, `Fin.cons` aggregation equalities, and collective
  public-key phase/noise bound for the shared corrupt-share helpers.
* `Cslib.Crypto.RLWE.PublicKey.eval_passiveCollectiveKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_passiveCollectiveKeyGen`: joint `(pkView, sk_agg)`
  semantics and uniform strict PPT realizability of `passiveCollectiveKeyGen`.
* `Cslib.Crypto.RLWE.PublicKey.passiveCollective_indCPAOn_of_decisionModuleLWEWith`: static-passive
  `Encryption.INDCPAOn F.validMessages` of `(passiveCollectiveKeyGen F m, encryptWithAuxKey F)`
  with `m κ` exposed honestly sampled corrupt parties from `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.collective_bgv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.collective_bfv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.collective_ckks_decrypt_error_le`: 1-round threshold BGV, BFV, and
  CKKS decryption correctness/error bounds for fresh encryptions under `collectivePK`.
* `Cslib.Crypto.RLWE.PublicKey.collectivePCKSResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectivePCKSResidues`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveCKSResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectiveCKSResidues`: semantic equivalences
  (with zero-collapse guards `d ≠ 0 → n ≠ 0 → 0 < q`) and uniform `@[fun_prop]` polynomial-time
  certificates for end-to-end `PCKS` and `CKS`.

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

/-- Word-level aggregation of a non-empty list of party public-key share body residue lists under
a common mask `a`. Returns `none` when `bodies` is empty so zero-share aggregation cannot emit a
trivially decryptable zero-key public key `⟨a, 0⟩`. -/
def collectivePKWord (d q : ℕ) (a : List ℕ) (bodies : List (List ℕ)) : Option (List Bool) :=
  if bodies.isEmpty then none
  else
    let pk := ThresholdFHE.collectivePKResidues d q a (bodies.map fun b => ([], b))
    some (ctWord d q pk.1 pk.2)

/-- `collectivePKWord` rejects an empty share-body list with `none`. -/
theorem collectivePKWord_nil (d q : ℕ) (a : List ℕ) :
    collectivePKWord d q a [] = none := by
  simp [collectivePKWord]

/-- `collectivePKWord` agrees with `some ∘ encodeCiphertext ∘ ThresholdFHE.collectivePK` on
non-empty `polyResidues` share vectors (`[NeZero n]`). -/
theorem collectivePKWord_eq {d q n : ℕ} [NeZero q] [NeZero n] (a : Negacyclic (ZMod q) d)
    (shares : Fin n → Ciphertext d q) :
    collectivePKWord d q (polyResidues a.coeffs)
        (List.ofFn fun i => polyResidues (shares i).body.coeffs) =
      some (encodeCiphertext (ThresholdFHE.collectivePK a shares)) := by
  have hne : (List.ofFn fun i => polyResidues (shares i).body.coeffs).isEmpty = false := by
    simp [NeZero.ne n]
  have hres : ThresholdFHE.collectivePKResidues d q (polyResidues a.coeffs)
      ((List.ofFn fun i => polyResidues (shares i).body.coeffs).map fun b => ([], b)) =
      ctResidues (ThresholdFHE.collectivePK a shares) := by
    have hsnd : ((List.ofFn fun i => polyResidues (shares i).body.coeffs).map
        fun b => (([] : List ℕ), b)).map Prod.snd =
        (List.ofFn fun i => ctResidues (shares i)).map Prod.snd := by
      simp only [ctResidues, List.map_ofFn]
      rfl
    rw [ThresholdFHE.collectivePKResidues, hsnd, ← ThresholdFHE.collectivePKResidues]
    exact ThresholdFHE.collectivePKResidues_eq (fun _ _ => NeZero.pos q) a shares
  rw [collectivePKWord, hne]
  dsimp only
  rw [hres]
  exact congrArg some (ctWord_eq (ThresholdFHE.collectivePK a shares))

/-- `collectivePKWord` is computable in uniform polynomial time for unary `d`, binary `q`, and
framed residue-list inputs, returning `encOption encBits`. -/
theorem computableInPolyTime_collectivePKWord {d q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List (List ℕ) => collectivePKWord (d p.1) (q p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) encPolyVecResidues)) (encOption encBits) := by
  have _ := @ThresholdFHE.computableInPolyTime_collectivePKResidues
  realize_ppt [collectivePKWord, ctWord]

/-! ### 2. Static-Passive Corrupt-View Collective Scheme and `IND-CPA` Security -/

/-- Bit-string encoding of a list of corrupt parties' `(s_i, e_i)` residue pairs: framed list
(`encList`) of framed pairs (`encProd`), each containing framed `s_i` followed by framed `e_i`,
where each polynomial is a framed list of binary-encoded natural-number residues (`encNat`). -/
abbrev encCorruptShares : List (List ℕ × List ℕ) ↪ List Bool :=
  encList (encProd (encList encNat) (encList encNat))

/-- Truncate or right-pad a polynomial residue vector with empty residue lists to length `ℓ`. -/
@[expose] def padPolyVec (ℓ : ℕ) (v : List (List ℕ)) : List (List ℕ) :=
  v.take ℓ ++ List.replicate (ℓ - v.length) []

/-- `padPolyVec ℓ v` always has length `ℓ`. -/
theorem padPolyVec_length (ℓ : ℕ) (v : List (List ℕ)) :
    (padPolyVec ℓ v).length = ℓ := by
  simp [padPolyVec]
  omega

/-- For `j < ℓ`, `padPolyVec ℓ v` agrees with `v` under `getD j []`. -/
theorem padPolyVec_getD (ℓ : ℕ) (v : List (List ℕ)) (j : ℕ) (hj : j < ℓ) :
    (padPolyVec ℓ v).getD j [] = v.getD j [] := by
  by_cases hlen : j < v.length
  · have hlt : j < (v.take ℓ).length := by
      simp only [List.length_take]
      omega
    simp [padPolyVec, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
      List.getElem?_take_of_lt hj, hlen]
  · have hge : v.length ≤ j := Nat.le_of_not_lt hlen
    have htake : (v.take ℓ).length = v.length := by
      simp only [List.length_take]
      omega
    simp [padPolyVec, List.getD_eq_getElem?_getD, List.getElem?_append_right (htake ▸ hge),
      htake, show j - v.length < ℓ - v.length by omega, List.getElem?_eq_none hge]

/-- Mapping `padResidues d q` over `padPolyVec ℓ v` matches decoding each entry `j : Fin ℓ` and
re-encoding via `polyResidues`. -/
theorem padPolyVec_map_padResidues {d q ℓ : ℕ} (v : List (List ℕ)) :
    (padPolyVec ℓ v).map (padResidues d q) =
      List.ofFn fun j : Fin ℓ => polyResidues (decodePolyResidues d q (v.getD j.val [])).coeffs :=
  List.ext_getElem (by simp [padPolyVec_length]) fun j hj _ => by
    have hjℓ : j < ℓ := by simpa [padPolyVec_length] using hj
    rw [List.getElem_map, List.getElem_ofFn, padResidues_eq_polyResidues,
      show (padPolyVec ℓ v)[j]'(by simpa [padPolyVec_length] using hjℓ) =
        (padPolyVec ℓ v).getD j [] from by
          simp [List.getD_eq_getElem?_getD, padPolyVec_length, hjℓ],
      padPolyVec_getD ℓ v j hjℓ]

/-- Sum of corrupt parties' public-key body contributions `a * s_i + η • e_i` in
`Negacyclic (ZMod q) d`. -/
@[expose] def corruptBodySum (d q η : ℕ) (a : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ)) : Negacyclic (ZMod q) d :=
  (corr.map fun p =>
    a * decodePolyResidues d q p.1 + (η : ZMod q) • decodePolyResidues d q p.2).sum

/-- `corruptBodySum` factors into the mask times the summed corrupt secrets plus `η` times the
summed corrupt public-key errors. -/
theorem corruptBodySum_eq {d q : ℕ} (η : ℕ) (a : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ)) :
    corruptBodySum d q η a corr =
      a * (corr.map fun p => decodePolyResidues d q p.1).sum +
        (η : ZMod q) • (corr.map fun p => decodePolyResidues d q p.2).sum := by
  unfold corruptBodySum
  induction corr with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, smul_add]
    abel

/-- Word-level public-key body aggregator: adds the RLWE body contributions
`a * s_i + η • e_i mod q` of each corrupt `(s_i, e_i)` share pair onto `pk`. -/
@[expose] def combinePKWord (d q η : ℕ) (pk : List Bool)
    (corr : List (List ℕ × List ℕ)) : List Bool :=
  let key := decodeRLWEBatchResidues 1 d pk
  let a := padResidues d q (key.1.headD [])
  ctWord d q a (sumResidues d q (key.2.headD [] :: corr.map fun p => mulAddRes d q η a p.1 p.2))

/-- `combinePKWord` adds `corruptBodySum` onto `pk.body` while preserving `pk.mask`. -/
theorem combinePKWord_encodeCiphertext {d q : ℕ} (hq : d ≠ 0 → q ≠ 0) (η : ℕ)
    (pk : Ciphertext d q) (corr : List (List ℕ × List ℕ)) :
    combinePKWord d q η (encodeCiphertext pk) corr =
      encodeCiphertext ⟨pk.mask, pk.body + corruptBodySum d q η pk.mask corr⟩ := by
  cases d with
  | zero =>
    rw [combinePKWord, decode_encodeCiphertext]
    simp only [padResidues, ctWord, sumResidues, List.range_zero, List.map_nil]
    have henc (ct : Ciphertext 0 q) :
        encodeCiphertext ct = encodeRLWEBatchResidues 0 q [[]] [[]] := by
      simp [encodeCiphertext, encodeRLWEBatchResidues, ModuleLWE.encodeSample,
        ModuleSIS.encodeMatrix, SIS.encodeMatrix, rotMatrixResidues]
    rw [henc]
  | succ d =>
    have : NeZero q := ⟨hq (Nat.succ_ne_zero d)⟩
    rw [combinePKWord, decode_encodeCiphertext]
    dsimp only
    rw [List.headD_cons, List.headD_cons]
    simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues, sumResidues_eq]
    have hbody : ((polyResidues pk.body.coeffs ::
        corr.map fun p => mulAddRes (d + 1) q η (polyResidues pk.mask.coeffs) p.1 p.2).map
        (decodePolyResidues (d + 1) q)).sum =
        pk.body + corruptBodySum (d + 1) q η pk.mask corr := by
      simp only [List.map_cons, List.sum_cons, decodePolyResidues_polyResidues, corruptBodySum,
        List.map_map, Function.comp_def, mulAddRes_eq]
    rw [hbody]
    exact ctWord_eq ⟨pk.mask, pk.body + corruptBodySum (d + 1) q η pk.mask corr⟩

/-- `combinePKWord` is computable in uniform polynomial time for unary `d` and binary `q, η`. -/
@[fun_prop]
theorem computableInPolyTime_combinePKWord {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {pk : α → List Bool} {corr : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hpk : ComputableInPolyTime pk enc encBits)
    (hc : ComputableInPolyTime corr enc encCorruptShares) :
    ComputableInPolyTime (fun x => combinePKWord (d x) (q x) (η x) (pk x) (corr x))
      enc encBits := by
  realize_ppt [combinePKWord, sumResidues, ctWord, mulAddRes]

/-- Sample `m κ` honestly generated static-passive corrupt `(s_i, e_i)` share pairs from `F`. -/
noncomputable def sampleCorruptShares (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List (List ℕ × List ℕ)) :=
  OracleComp.replicate (m κ) do
    let s ← F.sampleS κ
    let e ← F.sampleEPk κ
    return (s, e)

/-- Evaluation semantics of `sampleCorruptShares`. -/
theorem eval_sampleCorruptShares (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp.eval (sampleCorruptShares F m κ) =
      ProbComp.eval (OracleComp.replicate (m κ) do
        let s ← F.sampleS κ
        let e ← F.sampleEPk κ
        return (s, e)) := by
  unfold sampleCorruptShares
  rfl

/-- Static-passive collective key generation exposing all `m κ` honestly sampled corrupt parties'
`(s_i, e_i)` pairs in the auxiliary slot alongside the aggregated public key `pk_agg` (matching
`encryptWithAuxKey`), and returning the combined aggregate secret key
`sk_agg = encList encNat (sumResidues d q (s_h :: corr.map Prod.fst))` corresponding to `pk_agg`.
-/
noncomputable def passiveCollectiveKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let corr ← sampleCorruptShares F m κ
  let pk_agg := combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr
  let sk_agg := encList encNat
    (sumResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode sk_h :: corr.map Prod.fst))
  return (encProd encBits encBits (encCorruptShares corr, pk_agg), sk_agg)

/-- Adding the decoded corrupt RLWE body sum onto `keyGenDet η s_h aP e_h` agrees with
`ThresholdFHE.collectivePK` on `Fin.cons`. -/
theorem pk_eq_collectivePK {d q m : ℕ} (η : ℕ) (aP s_h e_h : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ)) (hlen : corr.length = m) :
    (⟨aP, (keyGenDet η s_h aP e_h).body + corruptBodySum d q η aP corr⟩ : Ciphertext d q) =
      ThresholdFHE.collectivePK aP (Fin.cons (keyGenDet η s_h aP e_h) fun i : Fin m =>
        let p := corr.getD i.val ([], [])
        keyGenDet η (decodePolyResidues d q p.1) aP (decodePolyResidues d q p.2)) := by
  refine Ciphertext.ext rfl ?_
  dsimp only [ThresholdFHE.collectivePK, corruptBodySum]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, keyGenDet]
  refine congrArg _ ?_
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
  have hlt : i < corr.length := by simpa [hlen] using hi
  simp [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hlt]

/-- `sumResidues` over `s_h :: corrPK.map Prod.fst` matches `polyResidues` of the `Fin (m + 1)`
aggregate secret key sum. -/
theorem sum_sShares_eq {d q m : ℕ} (s_h : List ℕ) (corrPK : List (List ℕ × List ℕ))
    (hlen : corrPK.length = m) :
    sumResidues d q (s_h :: corrPK.map Prod.fst) =
      polyResidues (∑ i : Fin (m + 1),
        Fin.cons (decodePolyResidues d q s_h)
          (fun j : Fin m => decodePolyResidues d q (corrPK.getD j.val ([], [])).1) i).coeffs := by
  rw [sumResidues_eq, Fin.sum_univ_succ]
  simp only [List.map_cons, List.sum_cons, Fin.cons_zero, Fin.cons_succ]
  refine congrArg (fun p : Negacyclic (ZMod q) d => polyResidues p.coeffs)
    (congrArg (decodePolyResidues d q s_h + ·) ?_)
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
  have hlt : i < corrPK.length := by simpa [hlen] using hi
  simp [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hlt]

/-- Phase representation and `ℓ_∞` noise bound for an encryption of `centerLiftPoly m` under an
honest `n`-party `ThresholdFHE.collectivePK` (`η = t`). -/
theorem collectivePK_ct_phase_bd {d t q n B_s B_e B_u B_e' : ℕ} (ht : d ≠ 0 → t ≠ 0)
    (a : Negacyclic (ZMod q) d) (s e : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (pkShares : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pkShares i = keyGenDet t (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : n * B_e ≠ 0 → ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : n * B_s ≠ 0 → ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ)) :
    ∃ v : Negacyclic ℤ d,
      (encryptDet t (ThresholdFHE.collectivePK a pkShares) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly (centerLiftPoly m))).phase (castPoly (∑ i : Fin n, s i)) =
        castPoly v ∧
      castPoly (q := t) v = m ∧
      ∀ r : Fin d, |v.coeffs r| ≤
        ((t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' : ℕ) : ℤ) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, Negacyclic.ext (funext fun r => r.elim0),
      Negacyclic.ext (funext fun r => r.elim0), fun r => r.elim0⟩
  have : NeZero t := ⟨ht hd⟩
  have hpk_det : ThresholdFHE.collectivePK a pkShares =
      keyGenDet t (castPoly (∑ i : Fin n, s i)) a (castPoly (∑ i : Fin n, e i)) := by
    rw [ThresholdFHE.collectivePK_eq_keyGenDet t a (fun i => castPoly (s i))
      (fun i => castPoly (e i)) pkShares hpk, ← map_sum, ← map_sum]
  have hsum_bd {B : ℕ} (p : Fin n → Negacyclic ℤ d)
      (hp : ∀ i r, |(p i).coeffs r| ≤ (B : ℤ)) r :
      |(∑ i : Fin n, p i).coeffs r| ≤ ((n * B : ℕ) : ℤ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ p r fun i _ => hp i r
  have hzero {B : ℕ} (p : Fin n → Negacyclic ℤ d)
      (hp : ∀ i r, |(p i).coeffs r| ≤ (B : ℤ)) (h0 : n * B = 0) : ∑ i : Fin n, p i = 0 :=
    Negacyclic.ext (funext fun r => abs_nonpos_iff.mp (by simpa [h0] using hsum_bd p hp r))
  let u' := if n * B_e = 0 then 0 else u
  let e₀' := if n * B_s = 0 then 0 else e₀
  have h1 : (∑ i : Fin n, e i) * u = (∑ i : Fin n, e i) * u' :=
    if h : n * B_e = 0 then by simp [hzero e he h, u', h] else by simp [u', h]
  have h2 : e₀ * (∑ i : Fin n, s i) = e₀' * (∑ i : Fin n, s i) :=
    if h : n * B_s = 0 then by simp [hzero s hs h, e₀', h] else by simp [e₀', h]
  refine ⟨centerLiftPoly m + (t : ℤ) • ((∑ i : Fin n, e i) * u' + e₁ - e₀' * (∑ i : Fin n, s i)),
    by
      rw [hpk_det, phase_encryptDet_keyGenDet]
      simp only [← map_mul, ← map_add, ← map_sub, h1, h2]
      rw [← BGV.castPoly_smul_nat, ← map_add, add_comm],
    by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero], fun r => ?_⟩
  have hbd := abs_pkNoise_le (u := u') (e₀ := e₀') (hsum_bd s hs) (hsum_bd e he)
    (fun r' => if h : n * B_e = 0 then by simp [u', h] else by simpa [u', h] using hu h r')
    (fun r' => if h : n * B_s = 0 then by simp [e₀', h] else by simpa [e₀', h] using he₀ h r')
    he₁ r
  have htri := abs_add_le ((centerLiftPoly m).coeffs r)
    ((t : ℤ) * ((∑ i : Fin n, e i) * u' + e₁ - e₀' * (∑ i : Fin n, s i)).coeffs r)
  rw [abs_mul, Int.abs_natCast] at htri
  simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  linarith [abs_centerLiftPoly_le m r, mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg t)]

/-- Joint `(pkView, sk_agg)` semantics of `passiveCollectiveKeyGen`: samples the honest share
`(a_h, s_h, e_h)` and `m κ` static-passive corrupt pairs `(s_i, e_i)`, aggregates all `m κ + 1`
`keyGenDet` shares under the shared mask `a_h` via `ThresholdFHE.collectivePK`, and returns
`(encProd encBits encBits (encCorruptShares corr, encodeCiphertext pk_agg),
encList encNat (polyResidues (∑ i, sShares i).coeffs))`. -/
theorem eval_passiveCollectiveKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (passiveCollectiveKeyGen F m κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let s_h ← ProbComp.eval (F.sampleS κ)
      let e_h ← ProbComp.eval (F.sampleEPk κ)
      let corr ← ProbComp.eval (OracleComp.replicate (m κ) do
        let s ← F.sampleS κ
        let e ← F.sampleEPk κ
        return (s, e))
      let aP := decodePolyResidues d q aL
      let sShares : Fin (m κ + 1) → Negacyclic (ZMod q) d := Fin.cons
        (decodePolyResidues d q s_h)
        (fun i => decodePolyResidues d q (corr.getD i.val ([], [])).1)
      let shares : Fin (m κ + 1) → Ciphertext d q := Fin.cons
        (keyGenDet η (decodePolyResidues d q s_h) aP (decodePolyResidues d q e_h))
        (fun i =>
          let p := corr.getD i.val ([], [])
          keyGenDet η (decodePolyResidues d q p.1) aP (decodePolyResidues d q p.2))
      return (encProd encBits encBits
        (encCorruptShares corr, encodeCiphertext (ThresholdFHE.collectivePK aP shares)),
        encList encNat (polyResidues (∑ i : Fin (m κ + 1), sShares i).coeffs)) := by
  unfold passiveCollectiveKeyGen sampleCorruptShares
  simp only [pmf_norm, Family.eval_keyGen, Decoder.decode_enc]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s_h =>
    congrArg _ (funext fun e_h => PMF.ext fun y => ?_)))
  simp only [PMF.bind_apply]
  refine tsum_congr fun corr => ?_
  by_cases hcorr : corr ∈ (ProbComp.eval (OracleComp.replicate (m κ) do
      let s ← F.sampleS κ
      Prod.mk s <$> F.sampleEPk κ)).support
  · have hlen : corr.length = m κ := ((ProbComp.mem_support_replicate_iff _ _ _).mp hcorr).1
    refine congrArg _ (congrFun (congrArg DFunLike.coe ?_) y)
    rw [combinePKWord_encodeCiphertext (fun _ => NeZero.ne (F.q κ))]
    refine congrArg PMF.pure (Prod.ext (congrArg (fun x =>
      encProd encBits encBits (encCorruptShares corr, encodeCiphertext x))
      (pk_eq_collectivePK (F.η κ) _ _ _ corr hlen))
      (congrArg (encList encNat) (sum_sShares_eq s_h corr hlen)))
  · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcorr)]

/-- `sampleCorruptShares` is uniform strict PPT for unary `m` and PPT `sampleS, sampleEPk`. -/
theorem isPPTOn_sampleCorruptShares {F : Family} {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary encCorruptShares (sampleCorruptShares F m) := by
  have hpair : IsPPTOn encUnary (encProd (encList encNat) (encList encNat)) (fun κ => do
      let s ← F.sampleS κ
      let e ← F.sampleEPk κ
      return (s, e)) := by realize_ppt
  exact hpair.replicate hm

/-- `passiveCollectiveKeyGen` is uniform strict PPT when parameters (`d, m` unary; `q, η` binary)
are polynomial-time and the key samplers `sampleS, sampleEPk` are uniform strict PPT. -/
theorem isPPTOn_passiveCollectiveKeyGen {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (passiveCollectiveKeyGen F m) := by
  have := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have := isPPTOn_sampleCorruptShares hm hS hEPk
  realize_ppt [passiveCollectiveKeyGen, combinePKWord, sumResidues, ctWord, mulAddRes]

private theorem idealPKView_eq_lift (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ((ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_h =>
      (ProbComp.eval (sampleCorruptShares F m κ)).map fun corr =>
        encProd encBits encBits
          (encCorruptShares corr, combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr)) =
      ((ProbComp.eval (sampleCorruptShares F m κ)).bind fun corr =>
        PMF.pure (encCorruptShares corr)).bind fun aux =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
            encProd encBits encBits (aux, pk_u) := by
  rw [uniformEnsemble_one]
  simp only [pmf_norm, Function.comp_def, PMF.map]
  pmf_hoist (ProbComp.eval (sampleCorruptShares F m κ))
  pmf_swap with corr
  relabel_uniform (Equiv.prodShear (Equiv.refl _)
    fun a => Equiv.addRight (corruptBodySum (F.d κ) (F.q κ) (F.η κ) a corr))
  refine congrArg PMF.pure
    (congrArg (fun x => encProd encBits encBits (encCorruptShares corr, x)) ?_)
  rw [combinePKWord_encodeCiphertext (fun _ => NeZero.ne (F.q κ))]
  simp

/-- **Static-passive chosen-message security of additive `n`-of-`n` collective public-key
encryption** against `m κ` static passive corrupt parties (`n = m κ + 1`, one honest party): under
the same rank-one one-sample and two-sample `DecisionModuleLWEWith` assumptions as
`PublicKey.Family`, with `η` coprime to `q` and uniform strict PPT samplers,
`(passiveCollectiveKeyGen F m, encryptWithAuxKey F)` satisfies
`Encryption.INDCPAOn F.validMessages` even when all `m κ` honestly sampled corrupt parties'
`(s_i, e_i)` pairs are exposed alongside the aggregated public key. Does not cover active/rushing
malicious share generation (see W5). -/
theorem passiveCollective_indCPAOn_of_decisionModuleLWEWith {F : Family} {m : ℕ → ℕ}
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
    Encryption.INDCPAOn F.validMessages encBits (passiveCollectiveKeyGen F m)
      (encryptWithAuxKey F) := by
  let sampleAux (κ : ℕ) : ProbComp (List Bool) := do
    let corr ← sampleCorruptShares F m κ
    return encCorruptShares corr
  let post (κ : ℕ) (pk_h : List Bool) : ProbComp (List Bool) := do
    let corr ← sampleCorruptShares F m κ
    let pk_agg := combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr
    return encProd encBits encBits (encCorruptShares corr, pk_agg)
  have hcorr_ppt := isPPTOn_sampleCorruptShares hm hS hEPk
  have haux_ppt : IsPPTOn encUnary encBits sampleAux := by realize_ppt [sampleAux]
  have hpost_ppt : IsPPT encBits post := by
    realize_ppt [post, combinePKWord, sumResidues, ctWord, mulAddRes]
  have hkey_ind := (Family.pk_indistinguishable hq hη hcop hpk).bind hpost_ppt
  have hreal : (fun κ => ((ProbComp.eval (F.keyGen κ)).map Prod.fst).bind
      fun pk_h => ProbComp.eval (post κ pk_h)) =
      fun κ => (ProbComp.eval (passiveCollectiveKeyGen F m κ)).map Prod.fst := funext fun κ => by
    unfold passiveCollectiveKeyGen
    simp only [post, pmf_norm, PMF.map]
  have hideal : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind
      fun pk_h => ProbComp.eval (post κ pk_h)) =
      fun κ => (ProbComp.eval (sampleAux κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
          encProd encBits encBits (aux, pk_u) := funext fun κ => by
    simpa only [post, sampleAux, pmf_norm, PMF.map] using idealPKView_eq_lift F m κ
  rw [hreal, hideal] at hkey_ind
  exact indCPAOn_withAuxKey_of_keyIndistinguishable (passiveCollectiveKeyGen F m) sampleAux
    haux_ppt hkey_ind hd hq hη hU hE0 hE1 hcop henc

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
`(ε_m + d * (pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + n * B_sm)) / Δ`, provided the summed
decrypted polynomial coefficients do not wrap around modulo `q` (`hnowrap`). -/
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

-- W1: Word-level `collectivePKWord_eq` with concrete modular wrap-around (`90 + 10 ≡ 3`,
-- `50 + 50 ≡ 3` mod `97`) on 2 key shares at `d = 2, q = 97`, plus negative check rejecting `[]`.
private example :
    let a : Negacyclic (ZMod 97) 2 := ofCoeffs ![5, 7]
    let shares : Fin 2 → Ciphertext 2 97 :=
      ![keyGenDet 1 (ofCoeffs ![0, 0]) a (ofCoeffs ![90, 50]),
        keyGenDet 1 (ofCoeffs ![0, 0]) a (ofCoeffs ![10, 50])]
    collectivePKWord 2 97 (polyResidues a.coeffs)
        (List.ofFn fun i => polyResidues (shares i).body.coeffs) =
      some (encodeCiphertext ⟨a, ofCoeffs ![3, 3]⟩) ∧
    collectivePKWord 2 97 (polyResidues a.coeffs) [] = none := by
  intro a shares
  refine ⟨?_, collectivePKWord_nil 2 97 _⟩
  rw [collectivePKWord_eq]
  congr 2
  ext i
  · rfl
  · fin_cases i <;> decide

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

-- W3: 2-party collective CKKS approximate decryption with ternary secrets/errors and
-- non-cancelling smudging (`e_sm = ![1, 1]`) at `d = 2, q = 2 ^ 14, Δ = 2 ^ 12, ε_m = 1`
-- (`pkNoiseBound 2 2 2 1 1 = 9`, `hnowrap` `4108 < 8192`, error bound `23 / 4096 < 1 / 100`).
private example (j : Fin (2 / 2)) :
    let a : Negacyclic (ZMod (2 ^ 14)) 2 := ofCoeffs ![3, 5]
    let s : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e_sm : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![1, 0]]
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
  have hs_bd : ∀ i r, |(s i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [s]
  have he_bd : ∀ i r, |(e i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e]
  have hu_bd : ∀ r, |u.coeffs r| ≤ (1 : ℤ) := fun r => by fin_cases r <;> simp [u]
  have he₀_bd : ∀ r, |e₀.coeffs r| ≤ (1 : ℤ) := fun r => by fin_cases r <;> simp [e₀]
  have he₁_bd : ∀ r, |e₁.coeffs r| ≤ (1 : ℤ) := fun r => by fin_cases r <;> simp [e₁]
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e_sm]
  have hle := collective_ckks_decrypt_error_le (d := 2) (q := 2 ^ 14) (n := 2)
    (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1) (Δ := 4096) (ε_m := 1)
    (by decide) (by norm_num) a s e e_sm u e₀ e₁ v_msg (fun _ => (1 : ℂ)) _
    (fun _ => rfl) hs_bd he_bd hu_bd he₀_bd he₁_bd hsm_bd
    (fun _ => by
      simp only [v_msg, zsmul_eq_mul, mul_one]
      norm_num)
    (fun r => by
      have hv_bd : |v_msg.coeffs r| ≤ (4097 : ℤ) := by
        fin_cases r <;> norm_num [v_msg, coeffs_smul, coeffs_one]
      have ⟨_, hpk_bd⟩ := ThresholdFHE.collectivePK_encrypt_phase_and_noise_le
        (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) 1 a s e u e₀ e₁
        (castPoly v_msg) _ (fun _ => rfl) hs_bd he_bd hu_bd he₀_bd he₁_bd
      have hsm_sum : |(∑ i : Fin 2, e_sm i).coeffs r| ≤ (2 : ℤ) := by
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

-- W4: Power-of-two cyclotomic `PublicKey.Family` (`d κ = 2 ^ Nat.size (κ + 1)`,
-- `q κ = 288 * (d κ) ^ 3 + 1`, `η = 1` for BFV and `η = 3` for BGV, binary samplers) clearing
-- collective BFV/BGV noise budgets for `n = m κ + 1 = κ + 1` parties at `t = 3, B_sm = 1`, and
-- instantiating `computableInPolyTime_collectivePKWord`, `isPPTOn_passiveCollectiveKeyGen` (for
-- `m κ = κ` and `0`), and `passiveCollective_indCPAOn_of_decisionModuleLWEWith` (`hpk` and `henc`
-- remain assumed hardness hypotheses, not discharged here).
private example :
    let F : Family :=
      { d := fun κ => 2 ^ Nat.size (κ + 1)
        q := fun κ => 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1
        η := fun _ => 1
        sampleS := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2) }
    let FBgv : Family := { F with η := fun _ => 3 }
    ComputableInPolyTime
        (fun p : ℕ × List ℕ × List (List ℕ) => collectivePKWord (F.d p.1) (F.q p.1) p.2.1 p.2.2)
        (encProd encUnary (encProd (encList encNat) encPolyVecResidues)) (encOption encBits) ∧
      IsPPTOn encUnary (encProd encBits encBits) (passiveCollectiveKeyGen F (fun κ => κ)) ∧
      IsPPTOn encUnary (encProd encBits encBits) (passiveCollectiveKeyGen F (fun _ => 0)) ∧
      (∀ κ, Irreducible ((Polynomial.X : Polynomial ℚ) ^ (F.d κ) + 1)) ∧
      (∀ κ,
        let n := κ + 1
        let B := pkNoiseBound (F.d κ) (n * 1) (n * 1) 1 1
        2 * ((3 / 2 + 3 * B) + n * 3 * 1) < FBgv.q κ ∧
          2 * (3 * (B + n * 1) + (F.q κ % 3) * (3 - 1)) < F.q κ) ∧
      (DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw →
        Encryption.INDCPAOn F.validMessages encBits (passiveCollectiveKeyGen F (fun κ => κ))
          (encryptWithAuxKey F) ∧
        Encryption.INDCPAOn FBgv.validMessages encBits (passiveCollectiveKeyGen FBgv (fun κ => κ))
          (encryptWithAuxKey FBgv)) := by
  intro F FBgv
  have hdeg (κ : ℕ) : κ + 1 < F.d κ ∧ F.d κ ≤ 2 * (κ + 1) := by
    have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
    have hhalf := Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
    exact ⟨Nat.lt_size_self (κ + 1), by
      dsimp only [F]
      rw [show 2 ^ Nat.size (κ + 1) = 2 * 2 ^ (Nat.size (κ + 1) - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hpos]]
      exact Nat.mul_le_mul_left 2 hhalf⟩
  have hd_bin : ComputableInPolyTime F.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt)))
  have hd : ComputableInPolyTime F.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (hdeg κ).2).symm
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288)
        ((ComputableInPolyTime.binary_mul' hd_bin
          (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
          fun κ => congrArg encNat (by ring)))
      (ComputableInPolyTime.const 1)
  have hm : ComputableInPolyTime (fun κ => κ) encUnary encUnary := by realize_ppt
  have _ : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have _ : ComputableInPolyTime (fun κ : ℕ => 2 ^ Nat.size (κ + 1)) encUnary encUnary := hd
  have hS : IsPPTOn encUnary (encList encNat) F.sampleS := by realize_ppt [F]
  have hcop3 : ∀ κ, Nat.Coprime (FBgv.η κ) (FBgv.q κ) := fun κ =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp only [FBgv, F]; omega)
  refine ⟨computableInPolyTime_collectivePKWord hd hq,
    isPPTOn_passiveCollectiveKeyGen hd hq (ComputableInPolyTime.const 1) hm hS hS,
    isPPTOn_passiveCollectiveKeyGen hd hq (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0) hS hS, fun κ => ?_, fun κ => ?_,
    fun hpk henc => ⟨passiveCollective_indCPAOn_of_decisionModuleLWEWith
        hd hq (ComputableInPolyTime.const 1) hm hS hS hS hS hS (fun _ => Nat.coprime_one_left _)
        hpk henc,
      passiveCollective_indCPAOn_of_decisionModuleLWEWith
        hd hq (ComputableInPolyTime.const 3) hm hS hS hS hS hS hcop3 hpk henc⟩⟩
  · have hcyc : Polynomial.cyclotomic (2 ^ (Nat.size (κ + 1) + 1)) ℚ =
        (Polynomial.X : Polynomial ℚ) ^ (F.d κ) + 1 := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
        Finset.sum_range_one, pow_one, add_comm]
      rfl
    exact hcyc ▸ Polynomial.cyclotomic.irreducible_rat (by positivity)
  · have hlt := (hdeg κ).1
    have hnd : κ + 1 ≤ F.d κ := hlt.le
    have hd2 : 2 ≤ F.d κ := by omega
    have hmod : F.q κ % 3 = 1 := by dsimp only [F]; omega
    have hB : pkNoiseBound (F.d κ) ((κ + 1) * 1) ((κ + 1) * 1) 1 1 =
        2 * F.d κ * (κ + 1) + 1 := by dsimp only [pkNoiseBound]; ring
    have hd3 : 2 * (F.d κ * F.d κ) ≤ F.d κ ^ 3 := by
      have : F.d κ ^ 3 = F.d κ * (F.d κ * F.d κ) := by ring
      nlinarith
    dsimp only
    rw [hB, hmod]
    dsimp only [F, FBgv] at hd3 hnd hd2 ⊢
    constructor <;> nlinarith

-- W5: Negative witness for active/rushing malicious share generation (why static-passive
-- qualification is necessary): a rushing corrupt party cancels the honest share body so the
-- aggregated key equals `keyGenDet η s_adv a e_adv` under adversary-known secret `s_adv`.
private example {d q : ℕ} (η : ℕ) (a s_h e_h s_adv e_adv : Negacyclic (ZMod q) d) :
    ThresholdFHE.collectivePK a
        ![keyGenDet η s_h a e_h,
          ⟨a, (keyGenDet η s_adv a e_adv).body - (keyGenDet η s_h a e_h).body⟩] =
      keyGenDet η s_adv a e_adv := by
  ext
  · rfl
  · simp [ThresholdFHE.collectivePK, Fin.sum_univ_two]

-- W6: Positive and negative paired-secret-key witness for `passiveCollectiveKeyGen` at
-- `d = 2, t = 2, q = 17, m κ = 1` (zero noise): the paired aggregate key `sk_agg` decrypts
-- `encryptWithAuxKey` via `bfvDecryptWord` to the original plaintext `msg0`, whereas the single
-- honest share `sk_h` alone fails to decrypt (`[1, 0] ≠ [0, 0]`).
private example :
    let F : Family :=
      { d := fun _ => 2, q := fun _ => 17, η := fun _ => 1
        sampleS := fun _ => pure [1, 0], sampleEPk := fun _ => pure [0, 0]
        sampleU := fun _ => pure [1, 0], sampleE0 := fun _ => pure [0, 0]
        sampleE1 := fun _ => pure [0, 0] }
    let aP : Negacyclic (ZMod 17) 2 := ofCoeffs ![8, 0]
    let s1 : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let shares : Fin 2 → Ciphertext 2 17 :=
      ![keyGenDet 1 (castPoly s1) aP 0, keyGenDet 1 (castPoly s1) aP 0]
    let corr : List (List ℕ × List ℕ) := [([1, 0], [0, 0])]
    let pkView := encProd encBits encBits
      (encCorruptShares corr, encodeCiphertext (ThresholdFHE.collectivePK aP shares))
    let skAgg := encList encNat [2, 0]
    let skH := encList encNat [1, 0]
    let msg0 := encList encNat [0, 0]
    let ct := encryptDet 1 (ThresholdFHE.collectivePK aP shares) (castPoly s1) 0 0 0
    (pkView, skAgg) ∈ (ProbComp.eval (passiveCollectiveKeyGen F (fun _ => 1) 0)).support ∧
      ProbComp.eval (encryptWithAuxKey F 0 pkView msg0) = PMF.pure (encodeCiphertext ct) ∧
      bfvDecryptWord 2 2 17 skAgg (encodeCiphertext ct) = some msg0 ∧
      bfvDecryptWord 2 2 17 skH (encodeCiphertext ct) ≠ some msg0 := by
  intro F aP s1 shares corr pkView skAgg skH msg0 ct
  have hsupp : (pkView, skAgg) ∈
      (ProbComp.eval (passiveCollectiveKeyGen F (fun _ => 1) 0)).support := by
    rw [eval_passiveCollectiveKeyGen]
    simp only [F, zero_add, pmf_norm, PMF.mem_support_bind_iff]
    refine ⟨[8, 0], ?_, ?_⟩
    · simp only [ProbComp.mem_support_replicate_iff, List.length_cons, List.length_nil,
        Nat.reduceAdd, true_and, List.forall_mem_cons]
      have hmod : ∀ v < 17,
          v ∈ (ProbComp.eval (ProbComp.sampleModNat (2 + Nat.size 17) 17)).support :=
        fun v hv => by
          rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
          exact ⟨⟨v, lt_trans hv (by decide)⟩, by simp, Nat.mod_eq_of_lt hv⟩
      exact ⟨hmod 8 (by decide), hmod 0 (by decide), fun _ h => nomatch h⟩
    · refine ⟨corr, ?_, ?_⟩
      · simp only [corr, ProbComp.mem_support_replicate_iff, List.length_singleton,
          List.forall_mem_singleton, true_and, pmf_norm, PMF.mem_support_pure_iff]
      · rw [PMF.mem_support_pure_iff]
        refine Prod.ext (congrArg (fun x => encProd encBits encBits (encCorruptShares corr, x))
          (congrArg encodeCiphertext (Ciphertext.ext (by ext i; fin_cases i <;> decide)
            (by ext i; fin_cases i <;> decide))))
          (congrArg (encList encNat) (by decide))
  have hdecAgg : bfvDecryptWord 2 2 17 skAgg (encodeCiphertext ct) = some msg0 := by
    have hph : ct.phase (decodePolyResidues 2 17 [2, 0]) =
        castPoly ((BFV.delta 17 2 : ℤ) • BFV.plainLift (0 : Negacyclic (ZMod 2) 2) + 0) := by
      have hpl : BFV.plainLift (0 : Negacyclic (ZMod 2) 2) = 0 := by ext i; fin_cases i <;> decide
      rw [hpl, smul_zero, add_zero, map_zero]
      ext i
      fin_cases i <;> decide
    rw [bfvDecryptWord_eq [2, 0] (validMsgWord_encList (d := 2) (q := 17) rfl (by decide)) ct,
      BFV.decrypt_correct_of_nat_bound (B := 0) _ _ (0 : Negacyclic (ZMod 2) 2) 0 hph
        (fun _ => by simp) (by decide)]
    exact congrArg (some ∘ encList encNat) (by decide)
  have hdecH : bfvDecryptWord 2 2 17 skH (encodeCiphertext ct) ≠ some msg0 := by
    have hph : ct.phase (decodePolyResidues 2 17 [1, 0]) = ofCoeffs ![8, 0] := by
      ext i
      fin_cases i <;> decide
    rw [bfvDecryptWord_eq [1, 0] (validMsgWord_encList (d := 2) (q := 17) rfl (by decide)) ct]
    intro h
    have h0 := congrArg (fun l => l.getD 0 0) ((encList encNat).injective (Option.some.inj h))
    simp only [coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Nat.zero_lt_two, ↓reduceDIte, Option.getD_some, BFV.decrypt, hph,
      coeffs_ofCoeffs] at h0
    rw [show (![(8 : ZMod 17), 0] ⟨0, Nat.zero_lt_two⟩) = ((8 : ℤ) : ZMod 17) from rfl,
      ← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)] at h0
    revert h0
    decide
  have henc : ProbComp.eval (encryptWithAuxKey F 0 pkView msg0) =
      PMF.pure (encodeCiphertext ct) := by
    rw [encryptWithAuxKey_encProd, F.eval_encrypt _ _ _ (validMsgWord_encList rfl (by decide))]
    simp only [F, pmf_norm, Decoder.decode_enc]
    exact congrArg (PMF.pure ∘ encodeCiphertext)
      (Ciphertext.ext (by ext i; fin_cases i <;> decide) (by ext i; fin_cases i <;> decide))
  exact ⟨hsupp, henc, hdecAgg, hdecH⟩

/-! ### 5. End-to-End 1-Round Collective `PCKS` and `CKS` Protocols -/

/-- One party's secret share and fresh encryption coins for 1-round `PCKS`. -/
@[ext] structure PCKSPartyInput where
  /-- Party secret-key share residue list. -/
  s : List ℕ
  /-- Fresh ephemeral mask polynomial residue list. -/
  u : List ℕ
  /-- First fresh encryption error polynomial residue list. -/
  e₀ : List ℕ
  /-- Second fresh encryption error polynomial residue list. -/
  e₁ : List ℕ
  deriving DecidableEq

/-- Multi-tape encoding of `PCKSPartyInput` (`encNat` residues). -/
enc_structure encPCKSParty : PCKSPartyInput where
  s : (encList encNat), u : (encList encNat), e₀ : (encList encNat), e₁ : (encList encNat)

/-- End-to-end 1-round collective public-key switching (`PCKS`) delegating share generation and
aggregation to `ThresholdFHE.pcksShareResidues` and `ThresholdFHE.pcksCombineResidues`. -/
@[expose] def collectivePCKSResidues (d q η : ℕ) (pk' ct : List ℕ × List ℕ)
    (parties : List PCKSPartyInput) : List ℕ × List ℕ :=
  ThresholdFHE.pcksCombineResidues d q ct
    (parties.map fun p => ThresholdFHE.pcksShareResidues d q η pk' ct p.s p.u p.e₀ p.e₁)

/-- `collectivePCKSResidues` agrees with `ThresholdFHE.pcksCombine` over `ThresholdFHE.pcksShare`
under `d ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem collectivePCKSResidues_eq {d q n : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q) (η : ℕ)
    (pk' ct : Ciphertext d q) (s u e₀ e₁ : Fin n → Negacyclic (ZMod q) d) :
    collectivePCKSResidues d q η (ctResidues pk') (ctResidues ct)
        (List.ofFn fun i => ⟨polyResidues (s i).coeffs, polyResidues (u i).coeffs,
          polyResidues (e₀ i).coeffs, polyResidues (e₁ i).coeffs⟩) =
      ctResidues (ThresholdFHE.pcksCombine ct fun i =>
        ThresholdFHE.pcksShare η pk' ct (s i) (u i) (e₀ i) (e₁ i)) := by
  by_cases hn : n = 0
  · subst hn
    rw [show (fun i : Fin 0 => ThresholdFHE.pcksShare η pk' ct (s i) (u i) (e₀ i) (e₁ i)) =
        Fin.elim0 from funext fun i => i.elim0]
    simpa [collectivePCKSResidues] using
      ThresholdFHE.pcksCombineResidues_eq hq ct Fin.elim0
  · rw [collectivePCKSResidues, List.map_ofFn]
    have hsh : (fun i : Fin n => ThresholdFHE.pcksShareResidues d q η (ctResidues pk')
        (ctResidues ct) (polyResidues (s i).coeffs) (polyResidues (u i).coeffs)
        (polyResidues (e₀ i).coeffs) (polyResidues (e₁ i).coeffs)) =
        fun i => ctResidues (ThresholdFHE.pcksShare η pk' ct (s i) (u i) (e₀ i) (e₁ i)) :=
      funext fun i => ThresholdFHE.pcksShareResidues_eq (fun hd => hq hd hn) η pk' ct
        (s i) (u i) (e₀ i) (e₁ i)
    rw [show ((fun p : PCKSPartyInput => ThresholdFHE.pcksShareResidues d q η (ctResidues pk')
        (ctResidues ct) p.s p.u p.e₀ p.e₁) ∘
        fun i => ⟨polyResidues (s i).coeffs, polyResidues (u i).coeffs,
          polyResidues (e₀ i).coeffs, polyResidues (e₁ i).coeffs⟩) = _ from hsh]
    exact ThresholdFHE.pcksCombineResidues_eq hq ct _

/-- `collectivePCKSResidues` is computable in uniform polynomial time for unary `d` and binary
`q, η`, keys, ciphertexts, and party inputs. -/
@[fun_prop]
theorem computableInPolyTime_collectivePCKSResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {pk' ct : α → List ℕ × List ℕ} {parties : α → List PCKSPartyInput}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hpk' : ComputableInPolyTime pk' enc encCtResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime parties enc (encList encPCKSParty)) :
    ComputableInPolyTime
      (fun x => collectivePCKSResidues (d x) (q x) (η x) (pk' x) (ct x) (parties x))
      enc encCtResidues := by
  have _ := @ThresholdFHE.computableInPolyTime_pcksShareResidues
  have _ := @ThresholdFHE.computableInPolyTime_pcksCombineResidues
  realize_ppt [collectivePCKSResidues]

/-- One party's source/target secret shares and smudging error for 1-round `CKS`. -/
@[ext] structure CKSPartyInput where
  /-- Source secret-key share residue list. -/
  s : List ℕ
  /-- Target secret-key share residue list. -/
  s' : List ℕ
  /-- Signed integer smudging error coefficient list. -/
  eSm : List ℤ
  deriving DecidableEq

/-- Multi-tape encoding of `CKSPartyInput` (`encNat` / `encIntBin` residues). -/
enc_structure encCKSParty : CKSPartyInput where
  s : (encList encNat), s' : (encList encNat), eSm : (encList encIntBin)

/-- End-to-end 1-round collective key switching (`CKS`) delegating share generation and
aggregation to `ThresholdFHE.cksShareResidues` and `ThresholdFHE.cksCombineResidues`. -/
@[expose] def collectiveCKSResidues (d q η : ℕ) (ct : List ℕ × List ℕ)
    (parties : List CKSPartyInput) : List ℕ × List ℕ :=
  ThresholdFHE.cksCombineResidues d q ct
    (parties.map fun p => ThresholdFHE.cksShareResidues d q η ct p.s p.s' p.eSm)

/-- `collectiveCKSResidues` agrees with `ThresholdFHE.cksCombine` over `ThresholdFHE.cksShare`
under `d ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem collectiveCKSResidues_eq {d q n : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q) (η : ℕ)
    (ct : Ciphertext d q) (s s' : Fin n → Negacyclic (ZMod q) d)
    (eSm : Fin n → Negacyclic ℤ d) :
    collectiveCKSResidues d q η (ctResidues ct)
        (List.ofFn fun i => ⟨polyResidues (s i).coeffs, polyResidues (s' i).coeffs,
          List.ofFn (eSm i).coeffs⟩) =
      ctResidues (ThresholdFHE.cksCombine ct fun i =>
        ThresholdFHE.cksShare η ct (s i) (s' i) (eSm i)) := by
  by_cases hn : n = 0
  · subst hn
    rw [show (fun i : Fin 0 => ThresholdFHE.cksShare η ct (s i) (s' i) (eSm i)) =
        Fin.elim0 from funext fun i => i.elim0]
    simpa [collectiveCKSResidues] using
      ThresholdFHE.cksCombineResidues_eq hq ct Fin.elim0
  · rw [collectiveCKSResidues, List.map_ofFn]
    have hsh : (fun i : Fin n => ThresholdFHE.cksShareResidues d q η (ctResidues ct)
        (polyResidues (s i).coeffs) (polyResidues (s' i).coeffs) (List.ofFn (eSm i).coeffs)) =
        fun i => polyResidues (ThresholdFHE.cksShare η ct (s i) (s' i) (eSm i)).coeffs :=
      funext fun i => ThresholdFHE.cksShareResidues_eq (fun hd => hq hd hn) η ct
        (s i) (s' i) (eSm i)
    rw [show ((fun p : CKSPartyInput => ThresholdFHE.cksShareResidues d q η (ctResidues ct)
        p.s p.s' p.eSm) ∘
        fun i => ⟨polyResidues (s i).coeffs, polyResidues (s' i).coeffs,
          List.ofFn (eSm i).coeffs⟩) = _ from hsh]
    exact ThresholdFHE.cksCombineResidues_eq hq ct _

/-- `collectiveCKSResidues` is computable in uniform polynomial time for unary `d` and binary
`q, η`, ciphertexts, and party inputs. -/
@[fun_prop]
theorem computableInPolyTime_collectiveCKSResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {ct : α → List ℕ × List ℕ} {parties : α → List CKSPartyInput}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime parties enc (encList encCKSParty)) :
    ComputableInPolyTime
      (fun x => collectiveCKSResidues (d x) (q x) (η x) (ct x) (parties x))
      enc encCtResidues := by
  have _ := @ThresholdFHE.computableInPolyTime_cksShareResidues
  have _ := @ThresholdFHE.computableInPolyTime_cksCombineResidues
  realize_ppt [collectiveCKSResidues]

-- W6: Active 2-party PCKS/CKS (d = 2, q = 17) with pinned outputs and n = 0, q = 0 witnesses.
private example :
    let pk' : Ciphertext 2 17 := ⟨ofCoeffs ![3, 5], ofCoeffs ![7, 11]⟩
    let ct : Ciphertext 2 17 := ⟨ofCoeffs ![2, 4], ofCoeffs ![6, 8]⟩
    let ct0 : Ciphertext 2 0 := ⟨ofCoeffs ![-1, 0], ofCoeffs ![0, -1]⟩
    let s : Fin 2 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![1, 2], ofCoeffs ![3, 1]]
    let s' : Fin 2 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![2, 0], ofCoeffs ![1, 3]]
    let u : Fin 2 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e₀ : Fin 2 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![1, -1], ofCoeffs ![0, 2]]
    let e₁ : Fin 2 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![2, 1], ofCoeffs ![-1, 0]]
    let eSm : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, -1]]
    let pcksIn : List PCKSPartyInput :=
      List.ofFn fun i => ⟨polyResidues (s i).coeffs, polyResidues (u i).coeffs,
        polyResidues (e₀ i).coeffs, polyResidues (e₁ i).coeffs⟩
    let cksIn : List CKSPartyInput :=
      List.ofFn fun i => ⟨polyResidues (s i).coeffs, polyResidues (s' i).coeffs,
        List.ofFn (eSm i).coeffs⟩
    collectivePCKSResidues 2 17 2 (ctResidues pk') (ctResidues ct) pcksIn = ([0, 10], [8, 6]) ∧
    collectivePCKSResidues 2 17 2 (ctResidues pk') (ctResidues ct) pcksIn =
      ctResidues (ThresholdFHE.pcksCombine ct fun i =>
        ThresholdFHE.pcksShare 2 pk' ct (s i) (u i) (e₀ i) (e₁ i)) ∧
    collectiveCKSResidues 2 17 2 (ctResidues ct) cksIn = ([2, 4], [2, 6]) ∧
    collectiveCKSResidues 2 17 2 (ctResidues ct) cksIn =
      ctResidues (ThresholdFHE.cksCombine ct fun i =>
        ThresholdFHE.cksShare 2 ct (s i) (s' i) (eSm i)) ∧
    collectivePCKSResidues 2 0 2 (ctResidues ct0) (ctResidues ct0) [] =
      ctResidues (ThresholdFHE.pcksCombine ct0 Fin.elim0) ∧
    collectiveCKSResidues 2 0 2 (ctResidues ct0) [] =
      ctResidues (ThresholdFHE.cksCombine ct0 Fin.elim0) :=
  ⟨by decide,
   collectivePCKSResidues_eq (fun _ _ => by decide) 2 _ _ _ _ _ _,
   by decide,
   collectiveCKSResidues_eq (fun _ _ => by decide) 2 _ _ _ _,
   collectivePCKSResidues_eq (fun _ h => absurd rfl h) 2 _ _
     Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0,
   collectiveCKSResidues_eq (fun _ h => absurd rfl h) 2 _ Fin.elim0 Fin.elim0 Fin.elim0⟩

end Cslib.Crypto.RLWE.PublicKey
