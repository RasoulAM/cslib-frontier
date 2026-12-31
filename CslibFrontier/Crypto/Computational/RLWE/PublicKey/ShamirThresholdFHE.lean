/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Static-Passive `(k + 1)`-of-`n` Shamir Threshold RLWE Public-Key Encryption

Lifts the `(k + 1)`-of-`n` Shamir threshold FHE decryption core in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean` to a word-level static-passive
Shamir threshold RLWE public-key encryption scheme on top of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (background: [Shamir1979],
[Shoup2000Threshold], [LyubashevskyPeikertRegev2010],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [FanVercauteren2012],
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017]):

1. **Word-level Shamir sharing and PPT key generation** (`shamirShareWord`,
   `encShamirCorruptShares`, `passiveShamirKeyGen`, `shamirShareWord_eq`,
   `isPPTOn_passiveShamirKeyGen`, `eval_passiveShamirKeyGen`): evaluates degree-`k` Shamir sharing
   polynomials modulo `q` in uniform polynomial time via `Polynomial.evalCoeffListMod` using a flat
   row-major randomness list `rsFlat` of length `k * d` (coefficient `j` of masking term `m` at
   index `m * d + j`), matching `ThresholdFHE.shamirShare` on `polyResidues`. `passiveShamirKeyGen`
   runs `F.keyGen`, samples `k κ * d κ` masking residues via `ProbComp.sampleModNat`, and exposes
   the corrupt parties' shares in the auxiliary slot of `(encShamirCorruptShares corr, pk)` paired
   with the secret key `sk`.
2. **Corrupt-share uniformity and `IND-CPA` from `DecisionModuleLWEWith`**
   (`closeTo_shamirCorruptView_uniform`, `passiveShamir_indCPAOn_of_decisionModuleLWEWith`): proves
   word-level corrupt-share statistical closeness within `1 / 2 ^ κ` of uniform for any prime
   `F.q κ`, duplicate-free `C κ` of length `≤ k κ`, and `∀ i ∈ C κ, i + 1 < F.q κ` (without
   requiring `k κ + 1 < F.q κ`, covering one-time-pad cases such as `q = 2, k = 1, C = [0]`, and
   guarding `hprime`/`hC_lt` on non-trivial `F.d κ ≠ 0`/`C κ ≠ []`), and composes
   `PublicKey.Family.pk_indistinguishable` with
   `PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable` to obtain
   `Encryption.INDCPAOn F.validMessages` with no new hardness assumption.
3. **Fresh Shamir threshold decryption for BFV, BGV, and CKKS** (`shamir_bfv_decrypt_encryptDet`,
   `shamir_bgv_decrypt_encryptDet`, `shamir_ckks_decrypt_encryptDet_error_le`): composes
   `PublicKey.phase_encryptDet_keyGenDet` and `PublicKey.abs_pkNoise_le` with
   `ThresholdFHE.shamirBfvDecrypt_correct`, `ThresholdFHE.shamirBgvDecrypt_correct`, and
   `ThresholdFHE.ckks_shamir_decrypt_approx_error_le`.
4. **`(k + 1)`-corruption secret recovery and exact `Adv = 1` break** (`lagrangeWeightMod`,
   `reconstructShamirWord`, `reconstructShamirWord_eq`, `shamirCorruptAdversary`,
   `isPPT_shamirCorruptAdversary`, `advantage_shamirCorruptAdversary_eq_one`,
   `not_indCPAOn_passiveShamir_of_corrupt_gt_threshold`): reconstructs `s` modulo prime `q`
   in uniform polynomial time via Lagrange interpolation at `0` (proved through
   `ThresholdFHE.sum_lagrangeInt_smul_shamirShare` and `BinaryGcd.natCast_modInv_eq_inv`), giving a
   uniform strict PPT adversary achieving exact `Game.advantage = 1` when `k + 1 ≤ (C κ).length`,
   `∀ i ∈ C κ, i + 1 < F.q κ`, and `4 * (η * pkNoiseBound) + 2 < q`.

## Scope

* Static-passive `(k + 1)`-of-`n` Shamir sharing of the secret key `s` of a `PublicKey.Family`
  over prime `F.q κ`, with a static duplicate-free corrupt party list `C κ` satisfying
  `∀ i ∈ C κ, i + 1 < F.q κ` (no `n` or `k + 1 < q` assumption in the security and corruption
  theorems; algebraic `ThresholdFHE.shamirShare`, decryption, and reconstruction lemmas use
  `k < n < q`).
* Contrast with related library modules:
  - `CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean` treats additive
    `n`-of-`n` collective key generation (`m κ + 1` parties, `m κ` passive corruptions).
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` and `CKKS.lean` provide
    the algebraic Shamir threshold decryption and smudging simulation without word-level key
    generation or computational `IND-CPA`.
  - `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` covers single-key public-key
    encryption without corrupt-share views.
* `passiveShamirKeyGen` samples masking residues with `ProbComp.sampleModNat` (statistical distance
  at most `1 / 2 ^ κ` from uniform for `k * d` coefficients) and returns the full secret key
  `sk = encList encNat s` alongside `(encShamirCorruptShares corr, pk)` so it stays functionally
  consistent with `bfvDecryptWord` and `bgvDecryptWord`; distributed decryption uses Section 3's
  1-round Shamir partial decryption.
* No distributed key generation, no malicious-share proofs, no adaptive corruptions, no evaluation
  keys or circular-security assumptions, and no partial-decryption oracle (`IND-CPA^D`) are
  modeled here. `passiveShamirKeyGen`, `lagrangeWeightMod`, `reconstructShamirWord`, and
  `shamirCorruptAdversary` are non-exposed; ordinary `module` importers connect them to
  `ThresholdFHE.shamirShare`, `ThresholdRSA.lagrangeInt`, and `keyGenDet` via `shamirShareWord_eq`,
  `eval_passiveShamirKeyGen`, `lagrangeWeightMod_eq`, `reconstructShamirWord_eq`, and
  `advantage_shamirCorruptAdversary_eq_one`.
* `PublicKey.encryptWithAuxKey` validates canonical public-key framing and canonical length-`d`
  residue plaintexts modulo `q`, so security holds as `Encryption.INDCPAOn F.validMessages`.

Registered under `shamir-threshold-rlwe` in the results registry.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.shamirShareWord`: word-level coefficientwise Shamir share using
  `Polynomial.evalCoeffListMod` and a flat row-major randomness list of length `k * d`.
* `Cslib.Crypto.RLWE.PublicKey.decodeShamirRand`: unpacks a flat row-major randomness list into
  coordinatewise `Shamir.Randomness` vectors.
* `Cslib.Crypto.RLWE.PublicKey.encShamirCorruptShares`: bit-string encoding of a list of
  `(partyIdx, shareResidues)` pairs.
* `Cslib.Crypto.RLWE.PublicKey.passiveShamirKeyGen`: static-passive Shamir threshold public-key
  generator exposing corrupt parties' shares alongside `pk`.
* `Cslib.Crypto.RLWE.PublicKey.lagrangeWeightMod`,
  `Cslib.Crypto.RLWE.PublicKey.reconstructShamirWord`: modular Lagrange weight at `0` and
  word-level Shamir secret reconstruction from corrupt shares.
* `Cslib.Crypto.RLWE.PublicKey.shamirCorruptAdversary`: uniform strict PPT `IND-CPA` adversary
  that reconstructs `s` from `k + 1` or more corrupt shares and distinguishes `0` from `q / 2`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.shamirShareWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_shamirShareWord`: exact correspondence with
  `ThresholdFHE.shamirShare` and uniform polynomial-time realizability.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_passiveShamirKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.eval_passiveShamirKeyGen`: uniform strict PPT realizability and
  joint `(pkView, sk)` semantics of `passiveShamirKeyGen`.
* `Cslib.Crypto.RLWE.PublicKey.closeTo_shamirCorruptView_uniform`,
  `Cslib.Crypto.RLWE.PublicKey.passiveShamir_indCPAOn_of_decisionModuleLWEWith`: statistical
  closeness of the approximate corrupt-share view to uniform and
  `Encryption.INDCPAOn F.validMessages` from `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.shamir_bfv_decrypt_encryptDet`,
  `Cslib.Crypto.RLWE.PublicKey.shamir_bgv_decrypt_encryptDet`,
  `Cslib.Crypto.RLWE.PublicKey.shamir_ckks_decrypt_encryptDet_error_le`: fresh BFV, BGV, and CKKS
  Shamir threshold decryption correctness and error bounds under `PublicKey.encryptDet`.
* `Cslib.Crypto.RLWE.PublicKey.lagrangeWeightMod_eq`,
  `Cslib.Crypto.RLWE.PublicKey.reconstructShamirWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_reconstructShamirWord`,
  `Cslib.Crypto.RLWE.PublicKey.isPPT_shamirCorruptAdversary`,
  `Cslib.Crypto.RLWE.PublicKey.advantage_shamirCorruptAdversary_eq_one`,
  `Cslib.Crypto.RLWE.PublicKey.not_indCPAOn_passiveShamir_of_corrupt_gt_threshold`: polynomial-time
  secret recovery, exact `Game.advantage = 1` attack, and refutation of
  `Encryption.INDCPAOn F.validMessages` when at least `k + 1` parties are corrupted.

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
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Negacyclic Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Word-Level Shamir Sharing and PPT Key Generation -/

/-- Word-level coefficientwise `(k + 1)`-of-`n` Shamir share of secret residues `s` at party `i`
(evaluation point `i + 1`) modulo `q`, using `Polynomial.evalCoeffListMod` and a flat row-major
randomness list `rsFlat` of length `k * d` where term `m` (`0 ≤ m < k`) of coordinate `j`
(`0 ≤ j < d`) sits at index `m * d + j`. -/
@[expose] def shamirShareWord (d q k : ℕ) (s rsFlat : List ℕ) (i : ℕ) : List ℕ :=
  (List.range d).map fun j =>
    Polynomial.evalCoeffListMod q (i + 1)
      (s.getD j 0 :: (List.range k).map fun m => rsFlat.getD (m * d + j) 0)

/-- Flat row-major randomness list `rsFlat` decoded into per-coordinate Shamir tail coefficient
vectors (`term m` of `coordinate j` read at index `m * d + j`). -/
@[expose] def decodeShamirRand (d q k : ℕ) {n : ℕ} (rsFlat : List ℕ)
    (hkn : k < n) (hnq : n < q) [Fact q.Prime] :
    Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) :=
  fun j m => ((rsFlat.getD (m.val * d + j.val) 0 : ℕ) : ZMod q)

private theorem shamirShareWord_eq_polyResidues {d q k : ℕ} [NeZero q]
    (s rsFlat : List ℕ) (i : ℕ) :
    shamirShareWord d q k s rsFlat i =
      polyResidues fun j : Fin d =>
        ((s.getD j.val 0 : ℕ) : ZMod q) +
          ((i + 1 : ℕ) : ZMod q) *
            ∑ t : Fin k, ((rsFlat.getD (t.val * d + j.val) 0 : ℕ) : ZMod q) *
              ((i + 1 : ℕ) : ZMod q) ^ t.val := by
  apply List.ext_getElem (by simp [shamirShareWord, polyResidues]) fun j _ _ => ?_
  simp only [shamirShareWord, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  rw [← ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus _ _)]
  refine congrArg ZMod.val ?_
  rw [Polynomial.natCast_evalCoeffListMod, Polynomial.eval_ofCoeffList, List.map_cons,
    Polynomial.evalCoeffList_cons,
    Polynomial.evalCoeffList_map_eq_sum_range (Nat.cast (R := ZMod q)) 0 Nat.cast_zero _ _
      (n := k) (by simp), ← Fin.sum_univ_eq_sum_range]
  refine congrArg (((s.getD j 0 : ℕ) : ZMod q) + ((i + 1 : ℕ) : ZMod q) * ·)
    (Finset.sum_congr rfl fun t _ => ?_)
  simp [List.getD_eq_getElem?_getD, t.isLt]

/-- `shamirShareWord` agrees with `polyResidues` of `ThresholdFHE.shamirShare` on decoded secret
and flat row-major randomness lists. -/
theorem shamirShareWord_eq {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (s rsFlat : List ℕ) (i : Fin n) :
    shamirShareWord d q k s rsFlat i.val =
      polyResidues
        (ThresholdFHE.shamirShare hkn hnq (decodeShamirRand d q k rsFlat hkn hnq)
          (decodePolyResidues d q s) i).coeffs := by
  rw [shamirShareWord_eq_polyResidues]
  refine congrArg polyResidues (funext fun j => ?_)
  simp only [ThresholdFHE.shamirShare, Negacyclic.coeffs_ofCoeffs, Shamir.share,
    Shamir.zmodShamirParams, Shamir.Polynomial.sharingPolynomial_eval, decodePolyResidues]
  refine congrArg (((s.getD j.val 0 : ℕ) : ZMod q) + ·) ?_
  symm
  change ((i.val + 1 : ℕ) : ZMod q) *
      (Shamir.Polynomial.tailPolynomial k
        (fun m : Fin k => ((rsFlat.getD (m.val * d + j.val) 0 : ℕ) : ZMod q))).eval
          ((i.val + 1 : ℕ) : ZMod q) = _
  rw [Shamir.Polynomial.eval_tailPolynomial]

/-- `shamirShareWord` is computable in uniform polynomial time for any encoding `enc` with unary
`(d, k)` and binary `(q, i)` and residue lists `(s, rsFlat)`. -/
@[fun_prop]
theorem computableInPolyTime_shamirShareWord {α : Type} {enc : α ↪ List Bool}
    {d q k i : α → ℕ} {s rsFlat : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hrs : ComputableInPolyTime rsFlat enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime
      (fun x => shamirShareWord (d x) (q x) (k x) (s x) (rsFlat x) (i x))
      enc (encList encNat) := by
  realize_ppt [shamirShareWord]

/-- Bit-string encoding of a list of static-passive corrupt Shamir shares: framed list (`encList`)
of framed pairs (`encProd`), each pairing a binary party index (`encNat`) with its framed residue
list (`encList encNat`). -/
abbrev encShamirCorruptShares : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encProd encNat (encList encNat))

/-- Static-passive Shamir threshold public-key generator: runs `F.keyGen κ` to obtain `(pk, sk)`,
samples `k κ * F.d κ` masking residues via `ProbComp.sampleModNat`, evaluates `shamirShareWord` on
each party index in `C κ`, and outputs
`(encProd encBits encBits (encShamirCorruptShares corr, pk), sk)`. -/
noncomputable def passiveShamirKeyGen (F : Family) (k : ℕ → ℕ) (C : ℕ → List ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk, sk) ← F.keyGen κ
  let s := (Decoder.list Decoder.nat).decode sk
  let rsFlat ← OracleComp.replicate (k κ * F.d κ)
    (ProbComp.sampleModNat (κ + k κ * F.d κ + (F.q κ).size) (F.q κ))
  let corr := (C κ).map fun i => (i, shamirShareWord (F.d κ) (F.q κ) (k κ) s rsFlat i)
  return (encProd encBits encBits (encShamirCorruptShares corr, pk), sk)

/-- Joint `(pkView, sk)` semantics of `passiveShamirKeyGen`: connects the word-level corrupt
shares directly to `ThresholdFHE.shamirShare` and the public key to `keyGenDet`. -/
theorem eval_passiveShamirKeyGen (F : Family) (k n : ℕ → ℕ) (C : ℕ → List ℕ) (κ : ℕ)
    (hprime : Nat.Prime (F.q κ)) (hkn : k κ < n κ) (hnq : n κ < F.q κ)
    (hC_lt : ∀ i ∈ C κ, i < n κ) :
    let : Fact (F.q κ).Prime := ⟨hprime⟩
    ProbComp.eval (passiveShamirKeyGen F k C κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate (F.d κ)
        (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))
      let sL ← ProbComp.eval (F.sampleS κ)
      let eL ← ProbComp.eval (F.sampleEPk κ)
      let rsFlat ← ProbComp.eval (OracleComp.replicate (k κ * F.d κ)
        (ProbComp.sampleModNat (κ + k κ * F.d κ + (F.q κ).size) (F.q κ)))
      let s := decodePolyResidues (F.d κ) (F.q κ) sL
      let pk := encodeCiphertext (keyGenDet (F.η κ) s
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) eL))
      let corr := (C κ).attach.map fun i =>
        (i.val, polyResidues (ThresholdFHE.shamirShare hkn hnq
          (decodeShamirRand (F.d κ) (F.q κ) (k κ) rsFlat hkn hnq) s
          ⟨i.val, hC_lt i.val i.property⟩).coeffs)
      return (encProd encBits encBits (encShamirCorruptShares corr, pk), encList encNat sL) := by
  let : Fact (F.q κ).Prime := ⟨hprime⟩
  unfold passiveShamirKeyGen
  simp only [pmf_norm, Family.eval_keyGen, Decoder.decode_enc]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun sL =>
    congrArg _ (funext fun eL => congrArg _ (funext fun rsFlat => ?_))))
  have hcorr : ((C κ).map fun i =>
      (i, shamirShareWord (F.d κ) (F.q κ) (k κ) sL rsFlat i)) =
      (C κ).attach.map fun i =>
        (i.val, polyResidues (ThresholdFHE.shamirShare hkn hnq
          (decodeShamirRand (F.d κ) (F.q κ) (k κ) rsFlat hkn hnq)
          (decodePolyResidues (F.d κ) (F.q κ) sL) ⟨i.val, hC_lt i.val i.property⟩).coeffs) :=
    List.ext_getElem (by simp) fun j hj _ => by
      have hlt : j < (C κ).length := by simpa using hj
      simp only [List.getElem_map, List.getElem_attach]
      exact congrArg (Prod.mk (C κ)[j])
        (shamirShareWord_eq hkn hnq sL rsFlat ⟨(C κ)[j], hC_lt _ (List.getElem_mem hlt)⟩)
  rw [hcorr]

/-- `passiveShamirKeyGen` is uniform strict PPT when `d, k` (unary), `q, η` (binary), `C`
(`encList encNat`), and the key samplers `sampleS, sampleEPk` are polynomial-time. -/
theorem isPPTOn_passiveShamirKeyGen {F : Family} {k : ℕ → ℕ} {C : ℕ → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary (encList encNat))
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (passiveShamirKeyGen F k C) := by
  have _ := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have _ : ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ × ℕ =>
        shamirShareWord (F.d p.1) (F.q p.1) (k p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encList encNat) (encProd (encList encNat) encNat)))
      (encList encNat) :=
    computableInPolyTime_shamirShareWord (hd.comp (by fun_prop)) (hq.comp (by fun_prop))
      (hk.comp (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)
  have hkd : ComputableInPolyTime (fun κ => k κ * F.d κ) encUnary encUnary := by realize_ppt
  have _ : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + k κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [passiveShamirKeyGen]

/-! ### 2. Corrupt-Share Uniformity and Unrestricted `IND-CPA` -/

/-- Independent ideal corrupt-share sampler drawing `|C κ| * F.d κ` residues via
`ProbComp.sampleModNat`. -/
private noncomputable def sampleIdealShamirAux (F : Family) (C : ℕ → List ℕ) (κ : ℕ) :
    ProbComp (List Bool) := do
  let vs ← OracleComp.replicate ((C κ).length * F.d κ)
    (ProbComp.sampleModNat (κ + (C κ).length * F.d κ + (F.q κ).size) (F.q κ))
  let corr := (List.range (C κ).length).map fun idx =>
    ((C κ).getD idx 0, (List.range (F.d κ)).map fun j => vs.getD (idx * F.d κ + j) 0)
  return encShamirCorruptShares corr

/-- Encoding a uniform `(Fin |C| → Fin d → ZMod q)` table as `encShamirCorruptShares` along `C`. -/
private def encCorruptTable {d q : ℕ} (C : List ℕ) (v : Fin C.length → Fin d → ZMod q) :
    List Bool :=
  encShamirCorruptShares (List.ofFn fun idx : Fin C.length => (C[idx.val], polyResidues (v idx)))

private theorem flat_uniform_map_eq {m d q : ℕ} [NeZero q] {α : Type*}
    (f : (Fin m → Fin d → ℕ) → α) :
    (PMF.uniformOfFintype (Fin (m * d) → ZMod q)).map
      (fun v => f fun i j => (List.ofFn fun idx => (v idx).val).getD (i.val * d + j.val) 0) =
    (PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map (fun w => f fun i j => (w i j).val) := by
  let e : (Fin (m * d) → ZMod q) ≃ (Fin m → Fin d → ZMod q) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry (Fin m) (Fin d) _)
  relabel_uniform e
  congr 1
  funext i j
  have hlt : i.val * d + j.val < m * d := by
    calc i.val * d + j.val < i.val * d + d := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right d i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
    e, finProdFinEquiv, Equiv.trans_apply, Equiv.curry_apply]
  exact congrArg ZMod.val (congrArg _ (Fin.ext (by simp [Nat.mul_comm, Nat.add_comm])))

private theorem uniformOfFintype_map_shamirCorruptTable {d q k : ℕ} [Fact q.Prime]
    (C : List ℕ) (hC_lt : ∀ i ∈ C, i + 1 < q) (hC_nd : C.Nodup) (hC_le : C.length ≤ k)
    (s : List ℕ) :
    (PMF.uniformOfFintype (Fin k → Fin d → ZMod q)).map
      (fun w (idx : Fin C.length) (j : Fin d) =>
        ((s.getD j.val 0 : ℕ) : ZMod q) +
          ((C[idx.val] + 1 : ℕ) : ZMod q) *
            ∑ t : Fin k, w t j * ((C[idx.val] + 1 : ℕ) : ZMod q) ^ t.val) =
    PMF.uniformOfFintype (Fin C.length → Fin d → ZMod q) := by
  let pts : Fin C.length → ZMod q := fun idx => ((C[idx.val] + 1 : ℕ) : ZMod q)
  have hpts_inj : Function.Injective pts := fun a b hab => by
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
    rw [Nat.mod_eq_of_lt (hC_lt _ (List.getElem_mem a.isLt)),
      Nat.mod_eq_of_lt (hC_lt _ (List.getElem_mem b.isLt))] at hmod
    exact (List.nodup_iff_injective_getElem.mp hC_nd) (Nat.succ.inj hmod)
  have hpts_ne : ∀ idx, pts idx ≠ 0 := fun idx h0 =>
    Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (hC_lt _ (List.getElem_mem idx.isLt))
      ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  let φ : (Fin k → Fin d → ZMod q) →+ (Fin C.length → Fin d → ZMod q) :=
    { toFun := fun w idx j => pts idx * ∑ t : Fin k, w t j * pts idx ^ t.val
      map_zero' := by
        ext
        simp
      map_add' := fun _ _ => by
        ext
        simp [add_mul, Finset.sum_add_distrib, mul_add] }
  have hsurj : Function.Surjective φ := fun y => by
    let p (j : Fin d) := Lagrange.interpolate Finset.univ pts fun idx => y idx j * (pts idx)⁻¹
    refine ⟨fun t j => (p j).coeff t.val, funext fun idx => funext fun j => ?_⟩
    have hm_pos : 0 < C.length := Nat.pos_of_ne_zero (Fin.pos idx).ne'
    have hdeg : (p j).degree < (C.length : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := Finset.univ)
          (fun idx => y idx j * (pts idx)⁻¹) hpts_inj.injOn
    have hnat : (p j).natDegree < k := by
      by_cases hp0 : p j = 0
      · rw [hp0, Polynomial.natDegree_zero]
        exact lt_of_lt_of_le hm_pos hC_le
      · exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hdeg) hC_le
    change pts idx * ∑ t : Fin k, (p j).coeff t.val * pts idx ^ t.val = y idx j
    rw [Fin.sum_univ_eq_sum_range (fun t => (p j).coeff t * pts idx ^ t) k,
      ← Polynomial.eval_eq_sum_range' hnat,
      Lagrange.eval_interpolate_at_node _ hpts_inj.injOn (Finset.mem_univ idx),
      mul_comm (y idx j), ← mul_assoc, mul_inv_cancel₀ (hpts_ne idx), one_mul]
  have h1 := PMF.uniformOfFintype_map_addHom φ hsurj
  have h2 := PMF.uniformOfFintype_map_add_left
    (fun (_ : Fin C.length) (j : Fin d) => ((s.getD j.val 0 : ℕ) : ZMod q))
  exact (PMF.map_comp _ _ _).symm.trans ((congrArg _ h1).trans h2)

/-- **Statistical uniformity of the approximate corrupt-share view**: for any secret residue list
`s` and duplicate-free corrupt list `C κ` of length `≤ k κ` with `i + 1 < F.q κ` (prime `F.q κ`
when `F.d κ ≠ 0` and `C κ ≠ []`, with no `k κ + 1 < F.q κ` requirement), sampling `k κ * F.d κ`
masking residues via `ProbComp.sampleModNat` yields corrupt `shamirShareWord` shares within
statistical distance `1 / 2 ^ κ` of uniform `Fin (C κ).length → Fin (F.d κ) → ZMod (F.q κ)`
encoded via `encShamirCorruptShares`. -/
theorem closeTo_shamirCorruptView_uniform (F : Family) (k : ℕ → ℕ) (C : ℕ → List ℕ) (κ : ℕ)
    (hprime : F.d κ ≠ 0 → C κ ≠ [] → Nat.Prime (F.q κ))
    (hC_lt : F.d κ ≠ 0 → ∀ i ∈ C κ, i + 1 < F.q κ) (hC_nd : F.d κ ≠ 0 → (C κ).Nodup)
    (hC_le : F.d κ ≠ 0 → (C κ).length ≤ k κ) (s : List ℕ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate (k κ * F.d κ)
          (ProbComp.sampleModNat (κ + k κ * F.d κ + (F.q κ).size) (F.q κ)))).map fun rsFlat =>
        encShamirCorruptShares ((C κ).map fun i =>
          (i, shamirShareWord (F.d κ) (F.q κ) (k κ) s rsFlat i)))
      ((PMF.uniformOfFintype (Fin (C κ).length → Fin (F.d κ) → ZMod (F.q κ))).map fun v =>
        encShamirCorruptShares (List.ofFn fun idx : Fin (C κ).length =>
          ((C κ)[idx.val], polyResidues (v idx))))
      (1 / 2 ^ κ) := by
  by_cases hd : F.d κ = 0
  · have hL : (fun rsFlat => encShamirCorruptShares ((C κ).map fun i =>
        (i, shamirShareWord (F.d κ) (F.q κ) (k κ) s rsFlat i))) =
        fun _ => encShamirCorruptShares ((C κ).map fun i => (i, [])) :=
      funext fun _ => by simp [shamirShareWord, hd]
    have hR : (fun v : Fin (C κ).length → Fin (F.d κ) → ZMod (F.q κ) =>
        encShamirCorruptShares (List.ofFn fun idx : Fin (C κ).length =>
          ((C κ)[idx.val], polyResidues (v idx)))) =
        fun _ => encShamirCorruptShares ((C κ).map fun i => (i, [])) := funext fun _ =>
      congrArg encShamirCorruptShares (List.ext_getElem (by simp) fun _ _ _ => by
        simp [polyResidues, hd])
    simp only [hL, hR, PMF.map, Function.comp_def, PMF.bind_const]
    exact fun _ => le_add_of_nonneg_right zero_le
  by_cases hC0 : C κ = []
  · simp only [hC0, List.map_nil, List.length_nil, List.ofFn_zero, PMF.map, Function.comp_def,
      PMF.bind_const]
    exact fun _ => le_add_of_nonneg_right zero_le
  let : Fact (F.q κ).Prime := ⟨hprime hd hC0⟩
  let g (m : Fin (k κ) → Fin (F.d κ) → ℕ) : List Bool :=
    encCorruptTable (C κ) fun idx j =>
      ((s.getD j.val 0 : ℕ) : ZMod (F.q κ)) +
        (((C κ)[idx.val] + 1 : ℕ) : ZMod (F.q κ)) *
          ∑ t : Fin (k κ), ((m t j : ℕ) : ZMod (F.q κ)) *
            (((C κ)[idx.val] + 1 : ℕ) : ZMod (F.q κ)) ^ t.val
  have heq_g : (fun rsFlat => encShamirCorruptShares ((C κ).map fun i =>
        (i, shamirShareWord (F.d κ) (F.q κ) (k κ) s rsFlat i))) =
      fun rsFlat => g fun t j => rsFlat.getD (t.val * F.d κ + j.val) 0 := funext fun rsFlat =>
    congrArg encShamirCorruptShares (List.ext_getElem (by simp) fun idx _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, shamirShareWord_eq_polyResidues])
  have hclose :=
    (ProbComp.closeTo_replicate_sampleModNat_add_size (k κ * F.d κ) κ (F.q κ)).symm.map
      (fun rsFlat => g fun t j => rsFlat.getD (t.val * F.d κ + j.val) 0)
  rw [PMF.map_comp, Function.comp_def, flat_uniform_map_eq g] at hclose
  have hunif : (PMF.uniformOfFintype (Fin (k κ) → Fin (F.d κ) → ZMod (F.q κ))).map
      (fun w => g fun t j => (w t j).val) =
      (PMF.uniformOfFintype (Fin (C κ).length → Fin (F.d κ) → ZMod (F.q κ))).map
        (encCorruptTable (C κ)) := by
    simpa only [PMF.map_comp, g, Function.comp_def, ZMod.natCast_zmod_val] using
      congrArg (PMF.map (encCorruptTable (C κ)))
        (uniformOfFintype_map_shamirCorruptTable (d := F.d κ) (q := F.q κ) (k := k κ)
          (C κ) (hC_lt hd) (hC_nd hd) (hC_le hd) s)
  rw [← heq_g, hunif] at hclose
  exact hclose

private theorem closeTo_idealShamirAux_uniform (F : Family) (C : ℕ → List ℕ) (κ : ℕ) :
    CloseTo
      (ProbComp.eval (sampleIdealShamirAux F C κ))
      ((PMF.uniformOfFintype (Fin (C κ).length → Fin (F.d κ) → ZMod (F.q κ))).map
        (encCorruptTable (C κ)))
      (1 / 2 ^ κ) := by
  let fmt (vs : List ℕ) : List Bool :=
    encShamirCorruptShares ((List.range (C κ).length).map fun idx =>
      ((C κ).getD idx 0, (List.range (F.d κ)).map fun j => vs.getD (idx * F.d κ + j) 0))
  let g (m : Fin (C κ).length → Fin (F.d κ) → ℕ) : List Bool :=
    encShamirCorruptShares (List.ofFn fun idx : Fin (C κ).length =>
      ((C κ)[idx.val], List.ofFn fun j : Fin (F.d κ) => m idx j))
  have hclose :=
    (ProbComp.closeTo_replicate_sampleModNat_add_size ((C κ).length * F.d κ) κ (F.q κ)).symm.map fmt
  rw [← show ProbComp.eval (sampleIdealShamirAux F C κ) =
      (ProbComp.eval (OracleComp.replicate ((C κ).length * F.d κ)
        (ProbComp.sampleModNat (κ + (C κ).length * F.d κ + (F.q κ).size) (F.q κ)))).map fmt by
    simp only [sampleIdealShamirAux, fmt, PMF.map, pmf_norm], PMF.map_comp] at hclose
  have hfg : fmt ∘ (fun v : Fin ((C κ).length * F.d κ) → ZMod (F.q κ) =>
      List.ofFn fun j => (v j).val) =
      fun v => g fun idx j =>
        (List.ofFn fun t => (v t).val).getD (idx.val * F.d κ + j.val) 0 := by
    funext v
    refine congrArg encShamirCorruptShares (List.ext_getElem (by simp) fun idx hidx _ => ?_)
    have hlt : idx < (C κ).length := by simpa using hidx
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact congrArg (Prod.mk (C κ)[idx]) (List.ext_getElem (by simp) fun j _ _ => by simp)
  rw [hfg, flat_uniform_map_eq g] at hclose
  exact hclose

private theorem passiveShamirKeyGen_fst_eq_ideal_of_triv (F : Family) (k : ℕ → ℕ)
    (C : ℕ → List ℕ) (κ : ℕ) (htriv : F.d κ = 0 ∨ C κ = []) :
    (ProbComp.eval (passiveShamirKeyGen F k C κ)).map Prod.fst =
      ((ProbComp.eval (F.keyGen κ)).map Prod.fst).bind fun pk =>
        ProbComp.eval (do
          let aux ← sampleIdealShamirAux F C κ
          return encProd encBits encBits (aux, pk)) := by
  rcases htriv with hd0 | hC0
  · have hsh : ∀ s rs i, shamirShareWord 0 (F.q κ) (k κ) s rs i = [] := fun _ _ _ => by
      simp [shamirShareWord]
    simp only [passiveShamirKeyGen, sampleIdealShamirAux, hd0, hsh, pmf_norm,
      PMF.map, PMF.bind_bind, PMF.pure_bind, List.range_zero, List.map_nil, Nat.mul_zero,
      OracleComp.replicate_zero]
    refine congrArg (PMF.bind (F.keyGen κ).eval) (funext fun x => congrArg PMF.pure ?_)
    refine congrArg (fun l => encProd encBits encBits (encShamirCorruptShares l, x.1)) ?_
    exact List.ext_getElem (by simp) fun idx hidx _ => by
      simp [List.getElem?_eq_getElem (by simpa using hidx)]
  · simp only [passiveShamirKeyGen, sampleIdealShamirAux, hC0, pmf_norm,
      PMF.map, PMF.bind_bind, PMF.pure_bind, List.length_nil, List.range_zero, List.map_nil,
      Nat.zero_mul, OracleComp.replicate_zero, PMF.bind_const]

/-- **Static-passive chosen-message security of `(k + 1)`-of-`n` Shamir threshold RLWE
public-key encryption**: under the same rank-one one-sample and two-sample `DecisionModuleLWEWith`
assumptions as `PublicKey.Family` (no new hardness assumption), with prime `F.q κ`, duplicate-free
corrupt list `C κ` of length `≤ k κ` with `i + 1 < F.q κ` (without requiring `k κ + 1 < F.q κ`),
`η` coprime to `q`, and uniform strict PPT samplers,
`(passiveShamirKeyGen F k C, encryptWithAuxKey F)` satisfies `Encryption.INDCPAOn F.validMessages`.
-/
theorem passiveShamir_indCPAOn_of_decisionModuleLWEWith {F : Family} {k : ℕ → ℕ}
    {C : ℕ → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hC : ComputableInPolyTime C encUnary (encList encNat))
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hprime : ∀ κ, F.d κ ≠ 0 → C κ ≠ [] → Nat.Prime (F.q κ))
    (hC_lt : ∀ κ, F.d κ ≠ 0 → C κ ≠ [] → ∀ i ∈ C κ, i + 1 < F.q κ)
    (hC_nd : ∀ κ, F.d κ ≠ 0 → C κ ≠ [] → (C κ).Nodup)
    (hC_le : ∀ κ, F.d κ ≠ 0 → C κ ≠ [] → (C κ).length ≤ k κ)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (passiveShamirKeyGen F k C)
      (encryptWithAuxKey F) := by
  have hlen : ComputableInPolyTime (fun κ => (C κ).length) encUnary encUnary := by realize_ppt
  have hCd : ComputableInPolyTime (fun κ => (C κ).length * F.d κ) encUnary encUnary := by
    realize_ppt
  have _ : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + (C κ).length * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have haux_ppt : IsPPTOn encUnary encBits (sampleIdealShamirAux F C) := by
    realize_ppt [sampleIdealShamirAux]
  let post (κ : ℕ) (pk : List Bool) : ProbComp (List Bool) := do
    let aux ← sampleIdealShamirAux F C κ
    return encProd encBits encBits (aux, pk)
  have hpost_ppt : IsPPT encBits post := by realize_ppt [post]
  have hstat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (passiveShamirKeyGen F k C κ)).map Prod.fst)
      (fun κ => ((ProbComp.eval (F.keyGen κ)).map Prod.fst).bind fun pk =>
        ProbComp.eval (post κ pk)) :=
    ⟨fun κ => 2 / 2 ^ κ, by
      have h1 := negligible_one_div_two_pow
      negligible using fun κ => by
        rw [show (2 : ℝ≥0) / 2 ^ κ = 2 * (1 / 2 ^ κ) by ring], fun κ => by
      dsimp only
      by_cases htriv : F.d κ = 0 ∨ C κ = []
      · rw [passiveShamirKeyGen_fst_eq_ideal_of_triv F k C κ htriv]
        exact fun _ => le_add_of_nonneg_right zero_le
      push Not at htriv
      simp only [passiveShamirKeyGen, post, pmf_norm, Family.eval_keyGen, Decoder.decode_enc,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      refine (CloseTo.bind_right (ε := 2 / 2 ^ κ) _ fun aL _ =>
        CloseTo.bind_right (ε := 2 / 2 ^ κ) _ fun sL _ =>
        CloseTo.bind_right (ε := 2 / 2 ^ κ) _ fun eL _ => ?_).mono (by simp)
      let pk := encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) sL)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) eL))
      have h1 := closeTo_shamirCorruptView_uniform F k C κ (hprime κ)
        (fun hd => hC_lt κ hd htriv.2) (fun _ => hC_nd κ htriv.1 htriv.2)
        (fun _ => hC_le κ htriv.1 htriv.2) sL
      have h12 := (h1.trans (closeTo_idealShamirAux_uniform F C κ).symm).map
        (fun aux => encProd encBits encBits (aux, pk))
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at h12
      exact h12.mono (le_of_eq (by rw [← ENNReal.add_div, one_add_one_eq_two]))⟩
  have hkey_ind := hstat.computationallyIndistinguishable.trans
    ((Family.pk_indistinguishable hq hη hcop hpk).bind hpost_ppt)
  have hideal : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind
      fun pk => ProbComp.eval (post κ pk)) =
      fun κ => (ProbComp.eval (sampleIdealShamirAux F C κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (aux, pk) := funext fun κ => by
    simp only [post, pmf_norm, PMF.map]
    rw [PMF.bind_comm]
  rw [hideal] at hkey_ind
  exact indCPAOn_withAuxKey_of_keyIndistinguishable (passiveShamirKeyGen F k C)
    (sampleIdealShamirAux F C) haux_ppt hkey_ind hd hq hη hU hE0 hE1 hcop henc

/-! ### 3. Fresh Shamir Threshold Decryption for BFV, BGV, and CKKS -/

/-- **Fresh Shamir threshold BFV decryption correctness** (`η = 1`): encrypting `Δ • plainLift m`
under `keyGenDet 1 (castPoly s) a (castPoly e_pk)` via `PublicKey.encryptDet` and running
coalition-independent Shamir threshold decryption over any `S` with `k + 1 ≤ S.card` recovers `m`
exactly when `Nat.Coprime (Nat.factorial n) t` and the combined `pkNoiseBound` budget holds. -/
theorem shamir_bfv_decrypt_encryptDet {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (S : Finset (Fin n)) (hS : d ≠ 0 → t ≠ 1 → k + 1 ≤ S.card) (e_sm : Fin n → Negacyclic ℤ d)
    (hs : d ≠ 0 → t ≠ 1 → ∀ j, |s.coeffs j| ≤ (B_s : ℤ))
    (he : d ≠ 0 → t ≠ 1 → ∀ j, |e_pk.coeffs j| ≤ (B_e : ℤ))
    (hu : d ≠ 0 → t ≠ 1 → ∀ j, |u.coeffs j| ≤ (B_u : ℤ))
    (he₀ : d ≠ 0 → t ≠ 1 → ∀ j, |e₀.coeffs j| ≤ (B_e' : ℤ))
    (he₁ : d ≠ 0 → t ≠ 1 → ∀ j, |e₁.coeffs j| ≤ (B_e' : ℤ))
    (hsm : d ≠ 0 → t ≠ 1 → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : d ≠ 0 → t ≠ 1 → 2 * (t * (Nat.factorial n ^ 2 * pkNoiseBound d B_s B_e B_u B_e' +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))
    ThresholdFHE.shamirBfvDecrypt t hcop S ct
        (fun i => ThresholdFHE.shamirPartial n 1 ct
          (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) = m := by
  by_cases hd : d = 0
  · subst hd
    exact Negacyclic.ext (funext fun i => i.elim0)
  by_cases ht : t = 1
  · subst ht
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  exact ThresholdFHE.shamirBfvDecrypt_correct hkn hnq hcop r (castPoly s) S (hS hd ht) _ m
    (e_pk * u + e₁ - e₀ * s) e_sm
    (by
      rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, map_add, add_comm]
      simp)
    (abs_pkNoise_le (hs hd ht) (he hd ht) (hu hd ht) (he₀ hd ht) (he₁ hd ht))
    (hsm hd ht) (hq hd ht)

/-- **Fresh Shamir threshold BGV decryption correctness** (`η = t`): encrypting `centerLiftPoly m`
under `keyGenDet t (castPoly s) a (castPoly e_pk)` via `PublicKey.encryptDet` and running
coalition-independent Shamir threshold decryption over any `S` with `k + 1 ≤ S.card` recovers `m`
exactly when `Nat.Coprime (Nat.factorial n) t` and the combined `pkNoiseBound` budget holds (error
bounds are guarded on `(t : ZMod q) ≠ 0`, `hq` is guarded on `t ≠ q`, and non-degenerate hypotheses
on `d ≠ 0 → t ≠ 1 →`). -/
theorem shamir_bgv_decrypt_encryptDet {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (S : Finset (Fin n)) (hS : d ≠ 0 → t ≠ 1 → k + 1 ≤ S.card) (e_sm : Fin n → Negacyclic ℤ d)
    (hs : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |s.coeffs j| ≤ (B_s : ℤ))
    (he : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |e_pk.coeffs j| ≤ (B_e : ℤ))
    (hu : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |u.coeffs j| ≤ (B_u : ℤ))
    (he₀ : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |e₀.coeffs j| ≤ (B_e' : ℤ))
    (he₁ : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |e₁.coeffs j| ≤ (B_e' : ℤ))
    (hsm : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : d ≠ 0 → t ≠ 1 → t ≠ q →
      2 * (Nat.factorial n ^ 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let ct := encryptDet t (keyGenDet t (castPoly s) a (castPoly e_pk))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly m))
    ThresholdFHE.shamirBgvDecrypt t hcop S ct
        (fun i => ThresholdFHE.shamirPartial n (t : ℤ) ct
          (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) = m := by
  by_cases hd : d = 0
  · subst hd
    exact Negacyclic.ext (funext fun i => i.elim0)
  by_cases ht : t = 1
  · subst ht
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  by_cases hteq : t = q
  · subst hteq
    dsimp only
    rw [ThresholdFHE.shamirBgvDecrypt,
      ThresholdFHE.shamirCombine_scaled_eq (t : ℤ) hkn hnq r (castPoly s) S (hS hd ht) _ e_sm,
      phase_encryptDet_keyGenDet, ZMod.natCast_self, zero_smul, zero_add,
      BGV.castPoly_smul_nat, ZMod.natCast_self, zero_smul, sub_zero,
      castPoly_centerLiftPoly, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
      castPoly_centerLiftPoly, ThresholdFHE.cancel_unit_factorial_sq hcop]
  have htq : (t : ZMod q) ≠ 0 := fun h0 => by
    obtain ⟨m', hm'⟩ := (ZMod.natCast_eq_zero_iff t q).mp h0
    have hq_pos : 0 < q := (Fact.out : q.Prime).pos
    have ht_pos : 0 < t := NeZero.pos t
    have hm2 : 2 ≤ m' := by
      by_contra h
      have h01 : m' = 0 ∨ m' = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [mul_zero] at hm'
        omega
      · rw [mul_one] at hm'
        exact absurd hm' hteq
    have hle : q ≤ t / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    have hmul : q ≤ Nat.factorial n ^ 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') := by
      have h1 := Nat.mul_le_mul (Nat.one_le_pow 2 (Nat.factorial n) (Nat.factorial_pos n))
        (hle.trans (Nat.le_add_right _ (t * pkNoiseBound d B_s B_e B_u B_e')))
      simpa only [one_mul] using h1
    have hq_le := hq hd ht hteq
    omega
  let v : Negacyclic ℤ d := centerLiftPoly m + (t : ℤ) • (e_pk * u + e₁ - e₀ * s)
  refine ThresholdFHE.shamirBgvDecrypt_correct hkn hnq hcop r (castPoly s) S (hS hd ht) _ v m e_sm
    (by
      rw [phase_encryptDet_keyGenDet, map_add, BGV.castPoly_smul_nat, add_comm]
      simp)
    (by rw [show v = centerLiftPoly m + (t : ℤ) • (e_pk * u + e₁ - e₀ * s) from rfl,
      map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun j => ?_) (hsm hd ht htq) (hq hd ht hteq)
  have hm := abs_centerLiftPoly_le m j
  have hn := mul_le_mul_of_nonneg_left
    (abs_pkNoise_le (hs hd ht htq) (he hd ht htq) (hu hd ht htq) (he₀ hd ht htq)
      (he₁ hd ht htq) j)
    (Int.natCast_nonneg t)
  have htri := abs_add_le ((centerLiftPoly m).coeffs j)
    ((t : ℤ) * (e_pk * u + e₁ - e₀ * s).coeffs j)
  rw [abs_mul, Int.abs_natCast] at htri
  simp only [v, coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- **Fresh Shamir threshold CKKS approximate decryption error bound** (`η = 1`): encrypting an
integer encoding `v_msg` of `target` within `ε_m` under `keyGenDet 1 (castPoly s) a (castPoly e_pk)`
via `PublicKey.encryptDet` and running `ThresholdFHE.ckksShamirDecrypt` over any `S` with
`k + 1 ≤ S.card` recovers `target j` within
`(ε_m + d * (pkNoiseBound d B_s B_e B_u B_e' + S.card * B_sm)) / Δ` when the cleared polynomial
does not wrap modulo `q`. -/
theorem shamir_ckks_decrypt_encryptDet_error_le {d q k n B_s B_e B_u B_e' B_sm : ℕ}
    [Fact q.Prime] (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ ε_m : ℝ} (hΔ : 0 < Δ)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s e_pk u e₀ e₁ v_msg : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d)
    (target : Fin (d / 2) → ℂ) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hs : ∀ j, |s.coeffs j| ≤ (B_s : ℤ)) (he : ∀ j, |e_pk.coeffs j| ≤ (B_e : ℤ))
    (hu : ∀ j, |u.coeffs j| ≤ (B_u : ℤ)) (he₀ : ∀ j, |e₀.coeffs j| ≤ (B_e' : ℤ))
    (he₁ : ∀ j, |e₁.coeffs j| ≤ (B_e' : ℤ))
    (hsm : ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hm : ∀ j' : Fin (d / 2), ‖CKKS.embedInt hd v_msg j' - (Δ : ℂ) * target j'‖ ≤ ε_m)
    (hnowrap : ∀ l : Fin d,
      |(((Nat.factorial n ^ 2 : ℤ) • (v_msg + (e_pk * u + e₁ - e₀ * s)) -
        ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk))
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly v_msg)
    ‖ThresholdFHE.ckksShamirDecrypt hd Δ S ct
        (fun i => ThresholdFHE.shamirPartial n 1 ct
          (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((pkNoiseBound d B_s B_e B_u B_e' : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ :=
  ThresholdFHE.ckks_shamir_decrypt_approx_error_le hkn hnq hd hΔ S hS r (castPoly s) _ v_msg
    (e_pk * u + e₁ - e₀ * s) e_sm target
    (by
      rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, map_add, add_comm]
      simp)
    hm (abs_pkNoise_le hs he hu he₀ he₁) hsm hnowrap j

/-! ### 4. `(k + 1)`-Corruption Secret Recovery and Exact `Adv = 1` Break -/

/-- Modular Lagrange interpolation weight at `0` for party index `i` over the distinct party
indices listed in `corr`, computed modulo `q` using `BinaryGcd.modInv`. -/
def lagrangeWeightMod (q : ℕ) (corr : List (ℕ × List ℕ)) (i : ℕ) : ℕ :=
  let others := corr.filter fun p => p.1 != i
  let num := (others.map fun p => p.1 + 1).prod % q
  let den := (others.map fun p => (p.1 + q - i) % q).prod % q
  (num * BinaryGcd.modInv den q) % q

/-- Word-level Shamir secret reconstruction from a list of `(partyIdx, shareResidues)` pairs
modulo `q`, outputting a length-`d` residue list. -/
def reconstructShamirWord (d q : ℕ) (corr : List (ℕ × List ℕ)) : List ℕ :=
  let ws := corr.map fun p => (lagrangeWeightMod q corr p.1, p.2)
  (List.range d).map fun j => (ws.map fun p => p.1 * p.2.getD j 0).sum % q

private theorem nodup_attach_fin {n : ℕ} (l : List (ℕ × List ℕ))
    (hnd : (l.map Prod.fst).Nodup) (hlt : ∀ p ∈ l, p.1 < n) :
    (l.attach.map fun x => (⟨x.val.1, hlt x.val x.property⟩ : Fin n)).Nodup := by
  have hmap : ((l.attach.map fun x => x.val.1) : List ℕ).Nodup := by
    simpa only [List.map_attach_eq_pmap, List.pmap_eq_map] using hnd
  exact (List.nodup_map_iff_inj_on (List.nodup_attach.mpr (hnd.of_map Prod.fst))).mpr
    fun a ha b hb h => (List.nodup_map_iff_inj_on
      (List.nodup_attach.mpr (hnd.of_map Prod.fst))).mp hmap a ha b hb (congrArg Fin.val h)

private theorem lagrangeWeightMod_num_den_cast {q n : ℕ} [Fact q.Prime] (hnq : n < q)
    (corr : List (ℕ × List ℕ)) (hnd : (corr.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ corr, p.1 < n) (p : ℕ × List ℕ) (hp : p ∈ corr) :
    let S : Finset (Fin n) :=
      (corr.attach.map fun x => (⟨x.val.1, hlt x.val x.property⟩ : Fin n)).toFinset
    let others := corr.filter fun x => x.1 != p.1
    let i : Fin n := ⟨p.1, hlt p hp⟩
    (((others.map fun x => x.1 + 1).prod % q : ℕ) : ZMod q) =
        (ThresholdRSA.lagrangeNum n S i : ZMod q) ∧
      (((others.map fun x => (x.1 + q - p.1) % q).prod % q : ℕ) : ZMod q) =
        (ThresholdRSA.lagrangeDenom n S i : ZMod q) := by
  intro S others i
  have hS_erase :
      (others.attach.map fun x =>
        (⟨x.val.1, hlt x.val (List.mem_of_mem_filter x.property)⟩ : Fin n)).toFinset =
        S.erase i := by
    ext j
    simp only [Finset.mem_erase, S, others, List.mem_toFinset, List.mem_map, List.mem_attach,
      true_and, Subtype.exists, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨fun h => hne (congrArg Fin.val h), x, hx, rfl⟩
    · rintro ⟨hne, x, hx, rfl⟩
      exact ⟨x, ⟨hx, fun h => hne (Fin.ext h)⟩, rfl⟩
  have hnd_fin := nodup_attach_fin others (hnd.sublist (List.filter_sublist.map Prod.fst))
    fun x hx => hlt x (List.mem_of_mem_filter hx)
  have hprod_eq : ∀ (f : Fin n → ZMod q),
      (others.attach.map fun x => f ⟨x.val.1, hlt x.val (List.mem_of_mem_filter x.property)⟩).prod =
        ∏ j ∈ S.erase i, f j := fun f => by
    rw [← hS_erase, List.prod_toFinset _ hnd_fin, List.map_map]
    rfl
  constructor
  · rw [ZMod.natCast_mod, Nat.cast_list_prod]
    have hl : ((others.map fun x => x.1 + 1).map (Nat.cast (R := ZMod q))) =
        others.attach.map fun x => (fun j : Fin n => ((j.val + 1 : ℕ) : ZMod q))
          ⟨x.val.1, hlt x.val (List.mem_of_mem_filter x.property)⟩ :=
      List.ext_getElem (by simp) fun idx hidx _ => by simp
    rw [hl, hprod_eq fun j : Fin n => ((j.val + 1 : ℕ) : ZMod q)]
    simp [ThresholdRSA.lagrangeNum, Int.cast_prod, Int.cast_add, Int.cast_natCast, Int.cast_one]
  · rw [ZMod.natCast_mod, Nat.cast_list_prod]
    have hl : ((others.map fun x => (x.1 + q - p.1) % q).map (Nat.cast (R := ZMod q))) =
        others.attach.map fun x => (fun j : Fin n => ((j.val : ZMod q) - (i.val : ZMod q)))
          ⟨x.val.1, hlt x.val (List.mem_of_mem_filter x.property)⟩ :=
      List.ext_getElem (by simp) fun idx hidx _ => by
        simp only [List.getElem_map, List.getElem_attach, i, ZMod.natCast_mod,
          Nat.cast_sub (le_trans (hlt p hp).le (le_trans hnq.le (Nat.le_add_left _ _))),
          Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hl, hprod_eq fun j : Fin n => ((j.val : ZMod q) - (i.val : ZMod q))]
    simp [ThresholdRSA.lagrangeDenom, Int.cast_prod, Int.cast_sub, Int.cast_natCast]

/-- Exact modular specification of `lagrangeWeightMod`: over prime `q > n`, it equals
`(n! : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q)`. -/
theorem lagrangeWeightMod_eq {q n : ℕ} [Fact q.Prime] (hnq : n < q)
    (corr : List (ℕ × List ℕ)) (hnd : (corr.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ corr, p.1 < n) (p : ℕ × List ℕ) (hp : p ∈ corr) :
    let S : Finset (Fin n) :=
      (corr.attach.map fun x => (⟨x.val.1, hlt x.val x.property⟩ : Fin n)).toFinset
    ((lagrangeWeightMod q corr p.1 : ℕ) : ZMod q) =
      (Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S ⟨p.1, hlt p hp⟩ : ZMod q) := by
  intro S
  let i : Fin n := ⟨p.1, hlt p hp⟩
  let others := corr.filter fun x => x.1 != p.1
  obtain ⟨hnum_cast, hden_cast⟩ := lagrangeWeightMod_num_den_cast hnq corr hnd hlt p hp
  have hfact_ne : (Nat.factorial n : ZMod q) ≠ 0 :=
    CharZeroOrGt.factorial_ne_zero (Or.inr (by rwa [ZMod.ringChar_zmod_n])) le_rfl
  have hden_ne : (ThresholdRSA.lagrangeDenom n S i : ZMod q) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := ThresholdRSA.lagrangeDenom_dvd_delta n S i
    have := congrArg (fun z : ℤ => (z : ZMod q)) hc
    rw [Int.cast_natCast, Int.cast_mul, h0, zero_mul] at this
    exact hfact_ne this
  have hden_cop : Nat.Coprime ((others.map fun x => (x.1 + q - p.1) % q).prod % q) q := by
    refine ((Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr ?_).symm
    intro hdvd
    exact hden_ne (hden_cast.symm.trans ((ZMod.natCast_eq_zero_iff _ q).mpr hdvd))
  have hinv := BinaryGcd.natCast_modInv_eq_inv (Fact.out : q.Prime).pos hden_cop
  have hD_dvd : ((Nat.factorial n : ℤ) / ThresholdRSA.lagrangeDenom n S i : ℤ) *
      ThresholdRSA.lagrangeDenom n S i = (Nat.factorial n : ℤ) :=
    Int.ediv_mul_cancel (ThresholdRSA.lagrangeDenom_dvd_delta n S i)
  have hquo : (((Nat.factorial n : ℤ) / ThresholdRSA.lagrangeDenom n S i : ℤ) : ZMod q) =
      (Nat.factorial n : ZMod q) * (ThresholdRSA.lagrangeDenom n S i : ZMod q)⁻¹ := by
    apply mul_right_cancel₀ hden_ne
    rw [← Int.cast_mul, hD_dvd, Int.cast_natCast, mul_assoc, inv_mul_cancel₀ hden_ne, mul_one]
  simp only [lagrangeWeightMod, others, ZMod.natCast_mod, Nat.cast_mul, hnum_cast, hinv, hden_cast,
    ThresholdRSA.lagrangeInt, Int.cast_mul]
  change (ThresholdRSA.lagrangeNum n S i : ZMod q) * (ThresholdRSA.lagrangeDenom n S i : ZMod q)⁻¹ =
    (Nat.factorial n : ZMod q)⁻¹ *
      ((((Nat.factorial n : ℤ) / ThresholdRSA.lagrangeDenom n S i : ℤ) : ZMod q) *
        (ThresholdRSA.lagrangeNum n S i : ZMod q))
  rw [hquo]
  field_simp [hfact_ne, hden_ne]

/-- Exact secret recovery via `reconstructShamirWord`: from any duplicate-free list of at least
`k + 1` honest Shamir shares over prime `q > n`, `reconstructShamirWord` recovers
`polyResidues s.coeffs` (proved through `ThresholdFHE.sum_lagrangeInt_smul_shamirShare`). -/
theorem reconstructShamirWord_eq {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (corr : List (ℕ × List ℕ))
    (hnd : d ≠ 0 → (corr.map Prod.fst).Nodup) (hlt : d ≠ 0 → ∀ p ∈ corr, p.1 < n)
    (hlen : d ≠ 0 → k + 1 ≤ corr.length)
    (hshares : ∀ (hd : d ≠ 0) (p : ℕ × List ℕ) (hp : p ∈ corr),
      p.2 = polyResidues (ThresholdFHE.shamirShare hkn hnq r s ⟨p.1, hlt hd p hp⟩).coeffs) :
    reconstructShamirWord d q corr = polyResidues s.coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [reconstructShamirWord, polyResidues]
  have hnd := hnd hd
  have hlt := hlt hd
  have hlen := hlen hd
  have hshares := hshares hd
  let S : Finset (Fin n) :=
    (corr.attach.map fun x => (⟨x.val.1, hlt x.val x.property⟩ : Fin n)).toFinset
  have hnd_fin := nodup_attach_fin corr hnd hlt
  have hS_card : k + 1 ≤ S.card := by
    have hc : S.card = corr.length := by
      rw [List.toFinset_card_of_nodup hnd_fin, List.length_map, List.length_attach]
    omega
  have hfact_ne : (Nat.factorial n : ZMod q) ≠ 0 :=
    CharZeroOrGt.factorial_ne_zero (Or.inr (by rwa [ZMod.ringChar_zmod_n])) le_rfl
  have hrec := congrArg ((Nat.factorial n : ZMod q)⁻¹ • ·)
    (ThresholdFHE.sum_lagrangeInt_smul_shamirShare hkn hnq r s S hS_card)
  rw [smul_smul, inv_mul_cancel₀ hfact_ne, one_smul, Finset.smul_sum] at hrec
  apply List.ext_getElem (by simp [reconstructShamirWord, polyResidues]) fun j hj _ => ?_
  have hjd : j < d := by simpa [reconstructShamirWord] using hj
  simp only [reconstructShamirWord, List.getElem_map, List.getElem_range, polyResidues,
    List.getElem_ofFn, ← ZMod.val_natCast, Nat.cast_list_sum, List.map_map,
    Function.comp_def, Nat.cast_mul]
  refine congrArg ZMod.val ?_
  have hsum_eq :
      (corr.map fun p => ((lagrangeWeightMod q corr p.1 : ℕ) : ZMod q) *
        ((p.2.getD j 0 : ℕ) : ZMod q)).sum =
      ∑ i ∈ S, (Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q) *
        (ThresholdFHE.shamirShare hkn hnq r s i).coeffs ⟨j, hjd⟩ := by
    have hlist : (corr.map fun p => ((lagrangeWeightMod q corr p.1 : ℕ) : ZMod q) *
        ((p.2.getD j 0 : ℕ) : ZMod q)) =
        (corr.attach.map fun x => (⟨x.val.1, hlt x.val x.property⟩ : Fin n)).map fun i =>
          (Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q) *
            (ThresholdFHE.shamirShare hkn hnq r s i).coeffs ⟨j, hjd⟩ :=
      List.ext_getElem (by simp) fun idx hidx _ => by
        have hlt_i : idx < corr.length := by simpa using hidx
        simp only [List.getElem_map, List.getElem_attach]
        rw [lagrangeWeightMod_eq hnq corr hnd hlt corr[idx] (List.getElem_mem hlt_i),
          hshares corr[idx] (List.getElem_mem hlt_i)]
        simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjd, ↓reduceDIte,
          Option.getD_some, ZMod.natCast_zmod_val]
        rfl
    rw [hlist, List.sum_toFinset _ hnd_fin]
  rw [hsum_eq]
  have hcoord := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs ⟨j, hjd⟩) hrec
  simpa only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, mul_assoc] using hcoord

/-- `reconstructShamirWord` is computable in uniform polynomial time on unary `d`, binary `q`,
and framed corrupt-share lists `encShamirCorruptShares`. -/
theorem computableInPolyTime_reconstructShamirWord {d q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × List ℕ) => reconstructShamirWord (d p.1) (q p.1) p.2)
      (encProd encUnary encShamirCorruptShares) (encList encNat) := by
  have _ := ComputableInPolyTime.binary_modInv
  have _ := ComputableInPolyTime.binary_prod
  realize_ppt [reconstructShamirWord, lagrangeWeightMod]

/-- Uniform strict PPT adversary breaking `passiveShamirKeyGen` when at least `k + 1` parties are
corrupted: reconstructs `s` from `corr`, challenges canonical `msg₀ = replicate d 0` against
`msg₁ = q / 2 :: replicate (d - 1) 0`, and decides whether the centered phase coordinate `0`
exceeds `q / 4` in magnitude. -/
def shamirCorruptAdversary (F : Family) : Encryption.AdversaryOf (List Bool) where
  choose κ pkView :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode pkView
    let corr := (Decoder.list (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))).decode pair.1
    let skRec := encList encNat (reconstructShamirWord (F.d κ) (F.q κ) corr)
    let m0 := encList encNat (List.replicate (F.d κ) 0)
    let m1 := encList encNat (F.q κ / 2 :: List.replicate (F.d κ - 1) 0)
    pure { msg₀ := m0, msg₁ := m1, state := skRec }
  guess κ skRec ct :=
    let r := ((phaseWordResidues (F.d κ) (F.q κ) skRec ct).getD []).getD 0 0
    pure (decide (F.q κ / 4 < r && r < F.q κ - F.q κ / 4))

/-- `shamirCorruptAdversary` is uniform strict PPT whenever `d` (unary) and `q` (binary) are
polynomial-time. -/
theorem isPPT_shamirCorruptAdversary {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) :
    (shamirCorruptAdversary F).IsPPT encBits := by
  have _ := computableInPolyTime_reconstructShamirWord hd hq
  have hm0 : ComputableInPolyTime (fun a : ℕ × List Bool =>
      encList encNat (List.replicate (F.d a.1) 0)) (encProd encUnary encBits) encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a : ℕ × List Bool => List.replicate (F.d a.1) 0)
      (encProd encUnary encBits) (encList encNat)).encoding_comp
  have hm1 : ComputableInPolyTime (fun a : ℕ × List Bool =>
      encList encNat (F.q a.1 / 2 :: List.replicate (F.d a.1 - 1) 0))
      (encProd encUnary encBits) encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun a : ℕ × List Bool => F.q a.1 / 2 :: List.replicate (F.d a.1 - 1) 0)
      (encProd encUnary encBits) (encList encNat)).encoding_comp
  have hch : ComputableInPolyTime
      (fun a : ℕ × List Bool =>
        let pair := (Decoder.pair Decoder.bits Decoder.bits).decode a.2
        let corr := (Decoder.list (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))).decode
          pair.1
        Encryption.ChoiceOut.mk
          ⟨encList encNat (List.replicate (F.d a.1) 0),
            encList encNat (F.q a.1 / 2 :: List.replicate (F.d a.1 - 1) 0)⟩
          (encList encNat (reconstructShamirWord (F.d a.1) (F.q a.1) corr)))
      (encProd encUnary encBits) (Encryption.encChoiceOut encBits) :=
    Encryption.encChoiceOut_mk_polyTime encBits (by realize_ppt) (by realize_ppt)
  exact ⟨hch.isPPTOn, by realize_ppt [shamirCorruptAdversary]⟩

private theorem decide_phase_zero_eq_bit {d q : ℕ} (hd_pos : 1 ≤ d)
    (hprime : Nat.Prime q) (noiseZ : Negacyclic ℤ d)
    (hB : (q = 2 ∧ noiseZ.coeffs ⟨0, hd_pos⟩ = 0) ∨ 4 * |noiseZ.coeffs ⟨0, hd_pos⟩| + 2 < (q : ℤ))
    (bit : Bool) :
    decide (q / 4 < (polyResidues (castPoly (q := q) noiseZ +
        decodePolyResidues d q (if bit then q / 2 :: List.replicate (d - 1) 0
          else List.replicate d 0)).coeffs).getD 0 0 ∧
      (polyResidues (castPoly (q := q) noiseZ +
        decodePolyResidues d q (if bit then q / 2 :: List.replicate (d - 1) 0
          else List.replicate d 0)).coeffs).getD 0 0 < q - q / 4) =
      bit := by
  have hget : ∀ p : Negacyclic (ZMod q) d,
      (polyResidues p.coeffs).getD 0 0 = (p.coeffs ⟨0, hd_pos⟩).val := fun p => by
    simp [polyResidues, Nat.lt_of_lt_of_le Nat.zero_lt_one hd_pos]
  rw [hget]
  rcases hB with ⟨rfl, hz0⟩ | hB_int
  · cases bit <;> simp [decodePolyResidues, hz0, show (1 : ZMod 2).val = 1 from rfl]
  set z0 : ℤ := noiseZ.coeffs ⟨0, hd_pos⟩
  have hodd : q % 2 = 1 :=
    hprime.eq_two_or_odd.resolve_left fun _ => by linarith [abs_nonneg z0]
  have hz0_abs : -|z0| ≤ z0 ∧ z0 ≤ |z0| := abs_le.mp le_rfl
  have hz_val : ∀ x : ℤ, 0 ≤ x → x < q → (x : ZMod q).val = x.toNat := fun x h0 hlt => by
    rw [show (x : ZMod q) = (x.toNat : ZMod q) by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]
    exact ZMod.val_natCast_of_lt (by omega)
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, decodePolyResidues_replicate_zero, add_zero,
      coeffs_mapPoly, Int.coe_castRingHom]
    refine decide_eq_false ?_
    by_cases h0 : 0 ≤ z0
    · rw [hz_val z0 h0 (by omega)]
      omega
    · rw [show (z0 : ZMod q) = ((z0 + q : ℤ) : ZMod q) by simp,
        hz_val (z0 + q) (by omega) (by omega)]
      omega
  · simp only [↓reduceIte]
    rw [show (castPoly (q := q) noiseZ +
        decodePolyResidues d q (q / 2 :: List.replicate (d - 1) 0)).coeffs ⟨0, hd_pos⟩ =
        Int.cast (R := ZMod q) (z0 + ((q / 2 : ℕ) : ℤ)) by
          rw [Int.cast_add, Int.cast_natCast]
          simp [decodePolyResidues, z0],
      hz_val _ (by omega) (by omega)]
    exact decide_eq_true (by omega)

private theorem corrupt_shares_phase_eq {d q η k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (C : List ℕ)
    (hC_lt : ∀ i ∈ C, i < n) (hC_nd : C.Nodup) (hC_ge : k + 1 ≤ C.length)
    (aL sL eL rsFlat uL e0L e1L mL : List ℕ) :
    phaseWordResidues d q
      (encList encNat (reconstructShamirWord d q (C.attach.map fun i =>
        (i.val, polyResidues (ThresholdFHE.shamirShare hkn hnq
          (decodeShamirRand d q k rsFlat hkn hnq) (decodePolyResidues d q sL)
          ⟨i.val, hC_lt i.val i.property⟩).coeffs))))
      (encodeCiphertext (encryptDet η
        (keyGenDet η (decodePolyResidues d q sL) (decodePolyResidues d q aL)
          (decodePolyResidues d q eL))
        (decodePolyResidues d q uL) (decodePolyResidues d q e0L) (decodePolyResidues d q e1L)
        (decodePolyResidues d q mL))) =
    some (polyResidues (castPoly (q := q)
      ((η : ℤ) • (centerLiftPoly (decodePolyResidues d q eL) *
          centerLiftPoly (decodePolyResidues d q uL) +
        centerLiftPoly (decodePolyResidues d q e1L) -
        centerLiftPoly (decodePolyResidues d q e0L) *
          centerLiftPoly (decodePolyResidues d q sL))) +
      decodePolyResidues d q mL).coeffs) := by
  have hrec := reconstructShamirWord_eq hkn hnq (decodeShamirRand d q k rsFlat hkn hnq)
    (decodePolyResidues d q sL)
    (C.attach.map fun i => (i.val, polyResidues (ThresholdFHE.shamirShare hkn hnq
      (decodeShamirRand d q k rsFlat hkn hnq) (decodePolyResidues d q sL)
      ⟨i.val, hC_lt i.val i.property⟩).coeffs))
    (fun _ => by simpa [List.map_map, Function.comp_def] using hC_nd)
    (fun _ p hp => (List.mem_map.mp hp).elim fun i hi => hi.2 ▸ hC_lt i.val i.property)
    (fun _ => by simpa using hC_ge)
    (fun _ p hp => (List.mem_map.mp hp).elim fun _ hi => hi.2 ▸ rfl)
  rw [hrec, phaseWordResidues_eq _ (validMsgWord_polyResidues _), decodePolyResidues_polyResidues,
    phase_encryptDet_keyGenDet]
  refine congrArg
    (fun p : Negacyclic (ZMod q) d => some (polyResidues (p + decodePolyResidues d q mL).coeffs)) ?_
  simp only [map_sub, map_add, map_mul, BGV.castPoly_smul_nat, castPoly_centerLiftPoly]

/-- **Exact `Adv = 1` `(k + 1)`-corruption break**: when `k κ + 1 ≤ (C κ).length` with duplicate-
free indices satisfying `i + 1 < F.q κ`, prime `F.q κ`, `1 ≤ F.d κ`, and (when
`(F.η κ : ZMod (F.q κ)) ≠ 0`) sampler supports bounded by `B_s, B_e, B_u, B_e'` satisfying
`4 * (F.η κ * pkNoiseBound (F.d κ) B_s B_e B_u B_e') + 2 < F.q κ`,
`shamirCorruptAdversary F` distinguishes `bit = false` from `bit = true` with exact advantage
`1`. -/
theorem advantage_shamirCorruptAdversary_eq_one {F : Family} {k : ℕ → ℕ} {C : ℕ → List ℕ}
    {B_s B_e B_u B_e' : ℕ} (κ : ℕ)
    (hprime : Nat.Prime (F.q κ)) (hd_pos : 1 ≤ F.d κ)
    (hC_lt : ∀ i ∈ C κ, i + 1 < F.q κ) (hC_nd : (C κ).Nodup)
    (hC_ge : k κ + 1 ≤ (C κ).length)
    (hs_supp : (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleS κ)).support,
      ∀ j : Fin (F.d κ), |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_s)
    (he_supp : (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleEPk κ)).support,
      ∀ j : Fin (F.d κ), |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e)
    (hu_supp : (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleU κ)).support,
      ∀ j : Fin (F.d κ), |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_u)
    (he0_supp : (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleE0 κ)).support,
      ∀ j : Fin (F.d κ), |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e')
    (he1_supp : (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleE1 κ)).support,
      ∀ j : Fin (F.d κ), |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e')
    (hbudget : (F.η κ : ZMod (F.q κ)) ≠ 0 →
      4 * (F.η κ * pkNoiseBound (F.d κ) B_s B_e B_u B_e') + 2 < F.q κ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn F.validMessages (passiveShamirKeyGen F k C)
        (encryptWithAuxKey F) (shamirCorruptAdversary F) false κ))
      (ProbComp.eval (Encryption.gameOn F.validMessages (passiveShamirKeyGen F k C)
        (encryptWithAuxKey F) (shamirCorruptAdversary F) true κ)) = 1 := by
  let : Fact (F.q κ).Prime := ⟨hprime⟩
  let n : ℕ → ℕ := fun κ' => F.q κ' - 1
  have hnq : n κ < F.q κ := Nat.sub_lt hprime.pos Nat.one_pos
  have hC_lt' : ∀ i ∈ C κ, i < n κ := fun i hi => Nat.lt_sub_of_add_lt (hC_lt i hi)
  have hkn : k κ < n κ := by
    have hle := Finset.card_le_card (fun i hi =>
      Finset.mem_range.mpr (hC_lt' i (List.mem_toFinset.mp hi)) :
        (C κ).toFinset ⊆ Finset.range (n κ))
    rw [List.toFinset_card_of_nodup hC_nd, Finset.card_range] at hle
    omega
  have hm1_val : validMsgWord (F.d κ) (F.q κ)
      (encList encNat (F.q κ / 2 :: List.replicate (F.d κ - 1) 0)) = true :=
    validMsgWord_encList
      (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hd_pos])
      fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ Nat.div_lt_self hprime.pos one_lt_two)
        fun h => (List.eq_of_mem_replicate h).symm ▸ hprime.pos
  have hgame : ∀ bit : Bool,
      ProbComp.eval (Encryption.gameOn F.validMessages (passiveShamirKeyGen F k C)
        (encryptWithAuxKey F) (shamirCorruptAdversary F) bit κ) = PMF.pure bit := by
    intro bit
    have hmsg_bit : validMsgWord (F.d κ) (F.q κ)
        (if bit then encList encNat (F.q κ / 2 :: List.replicate (F.d κ - 1) 0)
          else encList encNat (List.replicate (F.d κ) 0)) = true :=
      Bool.casesOn bit validMsgWord_replicate_zero hm1_val
    have hdec_bit : Decoder.nat.list.decode
          (if bit then encList encNat (F.q κ / 2 :: List.replicate (F.d κ - 1) 0)
            else encList encNat (List.replicate (F.d κ) 0)) =
        if bit then F.q κ / 2 :: List.replicate (F.d κ - 1) 0 else List.replicate (F.d κ) 0 :=
      Bool.casesOn bit (Decoder.decode_enc _ _) (Decoder.decode_enc _ _)
    simp only [Encryption.gameOn, Family.validMessages, validMsgWord_replicate_zero, hm1_val,
      Bool.and_self, ↓reduceIte, eval_passiveShamirKeyGen F k n C κ hprime hkn hnq hC_lt', pmf_norm,
      shamirCorruptAdversary, Decoder.decode_enc, encryptWithAuxKey_encProd,
      Family.eval_encrypt _ _ _ _ hmsg_bit, hdec_bit]
    let hb {α : Type} {p : PMF α} {f : α → PMF Bool} :=
      @PMF.bind_eq_pure_of_forall_mem_support α Bool p f bit
    refine hb fun aL _ => hb fun sL hsL => hb fun eL heL => hb fun rsFlat _ =>
      hb fun uL huL => hb fun e0L he0L => hb fun e1L he1L => ?_
    let noiseZ : Negacyclic ℤ (F.d κ) := (F.η κ : ℤ) •
      (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) eL) *
        centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) uL) +
      centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e1L) -
      centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e0L) *
        centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) sL))
    rw [corrupt_shares_phase_eq hkn hnq (C κ) hC_lt' hC_nd hC_ge aL sL eL rsFlat uL e0L e1L _]
    simp only [Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hη0 : (F.η κ : ZMod (F.q κ)) = 0
    · rw [show castPoly (q := F.q κ) noiseZ = castPoly (q := F.q κ) (0 : Negacyclic ℤ (F.d κ)) by
        simp only [noiseZ, map_zero, map_sub, map_add, map_mul, BGV.castPoly_smul_nat, hη0,
          zero_smul]]
      exact congrArg PMF.pure (decide_phase_zero_eq_bit hd_pos hprime 0
        ((eq_or_lt_of_le hprime.two_le).elim (fun h2 => Or.inl ⟨h2.symm, rfl⟩)
          (fun hgt => Or.inr (by simpa using hgt))) bit)
    · refine congrArg PMF.pure (decide_phase_zero_eq_bit hd_pos hprime noiseZ (Or.inr ?_) bit)
      have hnb : |noiseZ.coeffs ⟨0, hd_pos⟩| ≤
          (F.η κ * pkNoiseBound (F.d κ) B_s B_e B_u B_e' : ℤ) := by
        simpa only [noiseZ, coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast] using
          mul_le_mul_of_nonneg_left (abs_pkNoise_le (hs_supp hη0 sL hsL) (he_supp hη0 eL heL)
            (hu_supp hη0 uL huL) (he0_supp hη0 e0L he0L) (he1_supp hη0 e1L he1L) ⟨0, hd_pos⟩)
            (Int.natCast_nonneg _)
      have hqZ : (4 : ℤ) * (F.η κ * pkNoiseBound (F.d κ) B_s B_e B_u B_e') + 2 < (F.q κ : ℤ) := by
        exact_mod_cast hbudget hη0
      linarith
  simp [hgame, Game.advantage, Game.succProbability]

/-- Refutation of `Encryption.INDCPAOn F.validMessages` whenever at least `k κ + 1` distinct
parties with `i + 1 < F.q κ` are corrupted at every security parameter `κ` under the
`4 * (η * pkNoiseBound) + 2 < q` noise budget. -/
theorem not_indCPAOn_passiveShamir_of_corrupt_gt_threshold {F : Family} {k : ℕ → ℕ}
    {C : ℕ → List ℕ} {B_s B_e B_u B_e' : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hprime : ∀ κ, Nat.Prime (F.q κ)) (hd_pos : ∀ κ, 1 ≤ F.d κ)
    (hC_lt : ∀ κ, ∀ i ∈ C κ, i + 1 < F.q κ) (hC_nd : ∀ κ, (C κ).Nodup)
    (hC_ge : ∀ κ, k κ + 1 ≤ (C κ).length)
    (hs_supp : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleS κ)).support,
      ∀ j : Fin (F.d κ),
        |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_s κ)
    (he_supp : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleEPk κ)).support,
      ∀ j : Fin (F.d κ),
        |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e κ)
    (hu_supp : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleU κ)).support,
      ∀ j : Fin (F.d κ),
        |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_u κ)
    (he0_supp : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleE0 κ)).support,
      ∀ j : Fin (F.d κ),
        |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e' κ)
    (he1_supp : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ l ∈ (ProbComp.eval (F.sampleE1 κ)).support,
      ∀ j : Fin (F.d κ),
        |(centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) l)).coeffs j| ≤ B_e' κ)
    (hbudget : ∀ κ, (F.η κ : ZMod (F.q κ)) ≠ 0 →
      4 * (F.η κ * pkNoiseBound (F.d κ) (B_s κ) (B_e κ) (B_u κ) (B_e' κ)) + 2 < F.q κ) :
    ¬ Encryption.INDCPAOn F.validMessages encBits (passiveShamirKeyGen F k C)
      (encryptWithAuxKey F) := by
  intro hind
  have hneg := hind (shamirCorruptAdversary F) (isPPT_shamirCorruptAdversary hd hq)
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) (hneg.congr fun κ =>
    advantage_shamirCorruptAdversary_eq_one κ (hprime κ) (hd_pos κ)
      (hC_lt κ) (hC_nd κ) (hC_ge κ) (hs_supp κ) (he_supp κ) (hu_supp κ) (he0_supp κ)
      (he1_supp κ) (hbudget κ))

/-! ### 5. Closed Non-Vacuity Witnesses -/

-- W1: Concrete 2-of-3 Shamir witness (`k = 1, n = 3, d = 2, q = 17`): verifies
-- `shamirShareWord_eq` and `reconstructShamirWord_eq` on corrupt pair `{0, 2}`.
private example :
    ∃ hq : Fact (Nat.Prime 17),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 17 := by decide
      let s : Negacyclic (ZMod 17) 2 := ofCoeffs ![7, 11]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) :=
        decodeShamirRand 2 17 1 [4, 9] hkn hnq
      let sh := ThresholdFHE.shamirShare hkn hnq r s
      shamirShareWord 2 17 1 [7, 11] [4, 9] 0 = polyResidues (sh 0).coeffs ∧
      reconstructShamirWord 2 17
        [(0, polyResidues (sh 0).coeffs), (2, polyResidues (sh 2).coeffs)] =
          polyResidues s.coeffs := by
  have hq : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 17) := hq
  refine ⟨hq, ?_, ?_⟩
  · exact shamirShareWord_eq (k := 1) (n := 3) (by decide) (by decide) [7, 11] [4, 9] 0
  · exact reconstructShamirWord_eq (k := 1) (n := 3) (by decide) (by decide) _ _ _
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) fun _ p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl

-- W2: Concrete 2-of-3 fresh Shamir BFV, BGV, and CKKS threshold decryption witness under
-- `PublicKey.encryptDet` at `d = 2, k = 1, n = 3, t = 5, q = 131071` (prime `2^17 - 1`,
-- `pkNoiseBound 2 1 1 1 1 = 5`, `S = {1, 2}`, nonzero secrets/errors/smudging, `Δ = 1024`).
private example :
    ∃ hq : Fact (Nat.Prime 131071),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 131071 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {1, 2}
      let a : Negacyclic (ZMod 131071) 2 := ofCoeffs ![13, 29]
      let s : Negacyclic ℤ 2 := ofCoeffs ![1, -1]
      let e_pk : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
      let u : Negacyclic ℤ 2 := ofCoeffs ![0, 1]
      let e₀ : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
      let e₁ : Negacyclic ℤ 2 := ofCoeffs ![0, 1]
      let e_sm : Fin 3 → Negacyclic ℤ 2 := fun _ => ofCoeffs ![1, 0]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) :=
        fun _ _ => 4
      let m : Negacyclic (ZMod 5) 2 := ofCoeffs ![2, 3]
      let v_msg : Negacyclic ℤ 2 := (1025 : ℤ) • (1 : Negacyclic ℤ 2)
      let ctBfv := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk))
        (castPoly u) (castPoly e₀) (castPoly e₁)
        (castPoly ((BFV.delta 131071 5 : ℤ) • BFV.plainLift m))
      let ctBgv := encryptDet 5 (keyGenDet 5 (castPoly s) a (castPoly e_pk))
        (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly m))
      let ctCkks := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk))
        (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly v_msg)
      ThresholdFHE.shamirBfvDecrypt 5 hcop S ctBfv
          (fun i => ThresholdFHE.shamirPartial 3 1 ctBfv
            (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) = m ∧
      ThresholdFHE.shamirBgvDecrypt 5 hcop S ctBgv
          (fun i => ThresholdFHE.shamirPartial 3 5 ctBgv
            (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) = m ∧
      ‖ThresholdFHE.ckksShamirDecrypt (by decide : 2 ≠ 0) (1024 : ℝ) S ctCkks
          (fun i => ThresholdFHE.shamirPartial 3 1 ctCkks
            (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i)) ⟨0, by decide⟩ - 1‖ <
        1 / 50 := by
  have hq : Fact (Nat.Prime 131071) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 131071) := hq
  refine ⟨hq, ?_, ?_, ?_⟩
  · exact shamir_bfv_decrypt_encryptDet (k := 1) (n := 3)
      (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ _ (fun _ _ => by decide) _
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ => by norm_num [pkNoiseBound])
  · exact shamir_bgv_decrypt_encryptDet (k := 1) (n := 3)
      (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ _ (fun _ _ => by decide) _
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ => by norm_num [pkNoiseBound])
  · have hle := shamir_ckks_decrypt_encryptDet_error_le (d := 2) (q := 131071) (k := 1) (n := 3)
      (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1) (Δ := 1024) (ε_m := 1)
      (by decide) (by decide) (by decide) (by norm_num) (fun _ _ => 4)
      (ofCoeffs ![1, -1]) (ofCoeffs ![1, 0]) (ofCoeffs ![0, 1]) (ofCoeffs ![1, 0])
      (ofCoeffs ![0, 1]) ((1025 : ℤ) • (1 : Negacyclic ℤ 2)) (ofCoeffs ![13, 29])
      (fun _ => (1 : ℂ)) {1, 2} (by decide) (fun _ => ofCoeffs ![1, 0])
      (fun j => by fin_cases j <;> simp) (fun j => by fin_cases j <;> simp)
      (fun j => by fin_cases j <;> simp) (fun j => by fin_cases j <;> simp)
      (fun j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
      (fun _ => by
        simp only [zsmul_eq_mul, mul_one]
        norm_num)
      (fun l => by
        have hlt_int : |(((Nat.factorial 3 ^ 2 : ℤ) •
            ((1025 : ℤ) • (1 : Negacyclic ℤ 2) +
              (ofCoeffs ![1, 0] * ofCoeffs ![0, 1] + ofCoeffs ![0, 1] -
                ofCoeffs ![1, 0] * ofCoeffs ![1, -1])) -
            ∑ i ∈ ({1, 2} : Finset (Fin 3)),
              ThresholdRSA.lagrangeInt 3 {1, 2} i • ofCoeffs ![1, 0]).coeffs l)| < 65535 := by
          fin_cases l <;> decide
        have hlt_R : |((((Nat.factorial 3 ^ 2 : ℤ) •
            ((1025 : ℤ) • (1 : Negacyclic ℤ 2) +
              (ofCoeffs ![1, 0] * ofCoeffs ![0, 1] + ofCoeffs ![0, 1] -
                ofCoeffs ![1, 0] * ofCoeffs ![1, -1])) -
            ∑ i ∈ ({1, 2} : Finset (Fin 3)),
              ThresholdRSA.lagrangeInt 3 {1, 2} i • ofCoeffs ![1, 0]).coeffs l : ℤ) : ℝ)| <
            65535 := by
          rw [← Int.cast_abs]
          exact_mod_cast hlt_int
        exact hlt_R.trans (by norm_num))
      ⟨0, by decide⟩
    exact hle.trans_lt (by norm_num [pkNoiseBound])

-- W3: Concrete exact `Adv = 1` break and refutation of `Encryption.INDCPAOn F.validMessages` when
-- `k + 1 = 2` parties (`C = [0, 1]`) are corrupted on `d = 2, q = 17, η = 1` with binary samplers.
private example :
    let F : Family :=
      { d := fun _ => 2, q := fun _ => 17, η := fun _ => 1
        sampleS := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2)
        sampleEPk := fun _ => pure [0, 0]
        sampleU := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2)
        sampleE0 := fun _ => pure [0, 0]
        sampleE1 := fun _ => pure [0, 0] }
    Game.advantage
      (ProbComp.eval (Encryption.gameOn F.validMessages
        (passiveShamirKeyGen F (fun _ => 1) (fun _ => [0, 1]))
        (encryptWithAuxKey F) (shamirCorruptAdversary F) false 0))
      (ProbComp.eval (Encryption.gameOn F.validMessages
        (passiveShamirKeyGen F (fun _ => 1) (fun _ => [0, 1]))
        (encryptWithAuxKey F) (shamirCorruptAdversary F) true 0)) = 1 ∧
      ¬ Encryption.INDCPAOn F.validMessages encBits
          (passiveShamirKeyGen F (fun _ => 1) (fun _ => [0, 1])) (encryptWithAuxKey F) := by
  intro F
  have hbin : ∀ l ∈ (ProbComp.eval (OracleComp.replicate 2 (ProbComp.sampleModNat 1 2))).support,
      ∀ j : Fin 2, |(centerLiftPoly (decodePolyResidues 2 17 l)).coeffs j| ≤ (1 : ℤ) := by
    intro l hl j
    have ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hl
    have hj_lt : j.val < l.length := by omega
    have hval := hmem l[j.val] (List.getElem_mem hj_lt)
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hval
    obtain ⟨b, _, hb_eq⟩ := hval
    have hb : b.val % 2 ≤ 1 := by omega
    simp only [coeffs_centerLiftPoly, decodePolyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some, ← hb_eq]
    rw [show ((b.val % 2 : ℕ) : ZMod 17) = (((b.val % 2 : ℕ) : ℤ) : ZMod 17) from
        (Int.cast_natCast (b.val % 2)).symm,
      Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt
        (by
          rw [Int.abs_natCast]
          omega)]
    rw [Int.abs_natCast]
    exact_mod_cast hb
  have hzero : ∀ l ∈ (ProbComp.eval (pure [0, 0] : ProbComp (List ℕ))).support,
      ∀ j : Fin 2, |(centerLiftPoly (decodePolyResidues 2 17 l)).coeffs j| ≤ (0 : ℤ) := by
    intro l hl j
    simp only [pmf_norm, PMF.mem_support_pure_iff] at hl
    subst hl
    fin_cases j <;> simp [decodePolyResidues]
  have hp17 : Nat.Prime 17 := by norm_num
  exact ⟨advantage_shamirCorruptAdversary_eq_one (B_s := 1) (B_e := 0)
      (B_u := 1) (B_e' := 0) 0 hp17 (by decide) (by decide) (by decide) (by decide)
      (fun _ => hbin) (fun _ => hzero) (fun _ => hbin) (fun _ => hzero)
      (fun _ => hzero) (fun _ => by norm_num [pkNoiseBound]),
    not_indCPAOn_passiveShamir_of_corrupt_gt_threshold (B_s := fun _ => 1) (B_e := fun _ => 0)
      (B_u := fun _ => 1) (B_e' := fun _ => 0) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const 17) (fun _ => hp17)
      (fun _ => by
        dsimp only [F]
        decide)
      (fun _ => by
        dsimp only [F]
        decide)
      (fun _ => by decide) (fun _ => by decide)
      (fun _ _ => hbin) (fun _ _ => hzero) (fun _ _ => hbin) (fun _ _ => hzero) (fun _ _ => hzero)
      (fun _ _ => by norm_num [pkNoiseBound])⟩

-- W4: Boundary witness (`k = 0, q = 17, C = []`): `shamirShareWord` returns `s % q`,
-- `closeTo_shamirCorruptView_uniform` holds at `d = 0, C = [], q = 4` (composite `q`),
-- `k = 1, q = 17` shows `s₀ ≠ s₁` colliding at party `0`, and `t = q = 3, d = 1` exercises
-- `shamir_bgv_decrypt_encryptDet` with unbounded errors `5` when `(t : ZMod q) = 0`.
private example :
    let F0 : Family :=
      { d := fun _ => 0, q := fun _ => 4, η := fun _ => 1
        sampleS := fun _ => pure [], sampleEPk := fun _ => pure []
        sampleU := fun _ => pure [], sampleE0 := fun _ => pure []
        sampleE1 := fun _ => pure [] }
    shamirShareWord 2 17 0 [7, 20] [] 0 = [7, 3] ∧
    CloseTo
      ((ProbComp.eval (OracleComp.replicate (1 * F0.d 0)
          (ProbComp.sampleModNat (0 + 1 * F0.d 0 + (F0.q 0).size) (F0.q 0)))).map fun rsFlat =>
        encShamirCorruptShares (([] : List ℕ).map fun i =>
          (i, shamirShareWord (F0.d 0) (F0.q 0) 1 [] rsFlat i)))
      ((PMF.uniformOfFintype (Fin ([] : List ℕ).length → Fin (F0.d 0) → ZMod (F0.q 0))).map
        fun v => encShamirCorruptShares (List.ofFn fun idx : Fin ([] : List ℕ).length =>
          (([] : List ℕ)[idx.val], polyResidues (v idx))))
      (1 / 2 ^ 0) ∧
    shamirShareWord 2 17 1 [0, 0] [5, 0] 0 = shamirShareWord 2 17 1 [5, 0] [0, 0] 0 ∧
    ∃ hq3 : Fact (Nat.Prime 3),
      let _ := hq3
      let ct := encryptDet 3 (keyGenDet 3 (castPoly (ofCoeffs ![5] : Negacyclic ℤ 1)) 0
        (castPoly (ofCoeffs ![5]))) (castPoly (ofCoeffs ![5])) (castPoly (ofCoeffs ![5]))
        (castPoly (ofCoeffs ![5]))
        (castPoly (centerLiftPoly (ofCoeffs ![2] : Negacyclic (ZMod 3) 1)))
      ThresholdFHE.shamirBgvDecrypt 3 (by decide : Nat.Coprime (Nat.factorial 1) 3) {0} ct
        (fun i => ThresholdFHE.shamirPartial 1 3 ct
          (ThresholdFHE.shamirShare (by decide : 0 < 1) (by decide : 1 < 3) (fun _ => ![])
            (castPoly (ofCoeffs ![5])) i) (ofCoeffs ![5])) = ofCoeffs ![2] := by
  intro F0
  have hq3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨by decide,
    closeTo_shamirCorruptView_uniform F0 (fun _ => 1) (fun _ => []) 0
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) [],
    by decide, hq3, ?_⟩
  let : Fact (Nat.Prime 3) := hq3
  exact shamir_bgv_decrypt_encryptDet (d := 1) (t := 3) (q := 3) (k := 0) (n := 1)
    (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) (B_sm := 0)
    (by decide) (by decide) (by decide) (fun _ => ![])
    (ofCoeffs ![5]) (ofCoeffs ![5]) (ofCoeffs ![5]) (ofCoeffs ![5]) (ofCoeffs ![5]) 0
    (ofCoeffs ![2]) {0} (fun _ _ => by decide) (fun _ => ofCoeffs ![5])
    (fun _ _ h => absurd (ZMod.natCast_self 3) h) (fun _ _ h => absurd (ZMod.natCast_self 3) h)
    (fun _ _ h => absurd (ZMod.natCast_self 3) h) (fun _ _ h => absurd (ZMod.natCast_self 3) h)
    (fun _ _ h => absurd (ZMod.natCast_self 3) h) (fun _ _ h => absurd (ZMod.natCast_self 3) h)
    (fun _ _ h => absurd rfl h)

end Cslib.Crypto.RLWE.PublicKey
