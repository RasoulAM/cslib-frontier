/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ShamirThresholdFHE
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirReshare
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime

/-!
# Native Proactive Multi-Epoch Refresh and Dynamic-Committee Shamir Re-Sharing

Provides full-input uniform polynomial-time native `List ℕ` realizations, exact semantic
equivalences, end-to-end exact BFV/BGV plaintext recovery corollaries, and unconditional
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the proactive multi-epoch
zero-share refresh and dynamic-committee `(k, n) → (k', n')` Shamir threshold FHE re-sharing
protocols in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirReshare.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [HerzbergJareckiKrawczykYung1995], [Shamir1979], [Shoup2000Threshold]):

1. **Proactive zero-share refresh (`shamirFHERefreshResidues`, `shamirFHEEpochSharesResidues`)**:
   zips `List.range n` with right-padded `shares` to add zero-secret shares produced by
   `PublicKey.shamirShareWord`, then folds over `deltas` (deriving epoch count `E = deltas.length`
   from the list). Matches `ThresholdFHE.shamirFHERefresh` and
   `ThresholdFHE.shamirFHEEpochShares` at `Fin.last deltas.length`.
2. **Dynamic-committee `(k, n) → (k', n')` re-sharing (`shamirReshareResidues`)**: scales each
   old party's share in `coalition` by `(n!)⁻¹ * lagrangeIntList n cU i'` modulo `q` via
   `BinaryGcd.modInv`, re-shares at degree `k'` to `n'` new parties via `PublicKey.shamirShareWord`,
   and folds received sub-share vectors with linear `List.zip` and `addResidues q`. Matches
   `ThresholdFHE.shamirReshare` under `[Fact q.Prime]` (including `q ≤ n`, where both
   `BinaryGcd.modInv 0 q` and `(0 : ZMod q)⁻¹` equal `0`).
3. **End-to-end proactive epoch and dynamic-committee BFV/BGV decryption pipelines
   (`shamirBfvEpochDecryptResidues`, `shamirBgvEpochDecryptResidues`,
   `shamirBfvReshareDecryptResidues`, `shamirBgvReshareDecryptResidues`)**: composes epoch share
   generation or committee re-sharing with `shamirPartialsZip`, `shamirBfvDecryptResidues`, and
   `shamirBgvDecryptResidues`, providing exact semantic equivalences and end-to-end plaintext
   recovery corollaries chaining `shamirBfvDecrypt_epoch_correct`, `shamirBgvDecrypt_epoch_correct`,
   `shamirBfvDecrypt_reshare_correct`, and `shamirBgvDecrypt_reshare_correct`.

## Scope

* Reuses `PublicKey.shamirShareWord`, `PublicKey.decodeShamirRand`, `PublicKey.shamirShareWord_eq`,
  `ThresholdFHE.shamirPartialsZip`, `ThresholdFHE.shamirBfvDecryptResidues`,
  `ThresholdFHE.shamirBgvDecryptResidues`, `ThresholdRSA.lagrangeIntList`, `BinaryGcd.modInv`,
  `addResidues`, `scaleResidues`, `padResidues`, `encCtResidues`, `encPolyVecResidues`, and
  `encIntPolyList` (no new encoding abbreviations).
* **Encoding boundaries:** only degree `d` and committee parameters `k, n` (plus `k', n'` on
  re-sharing operations; `shamirReshareResidues` takes no `k`) use unary `encUnary`; epoch count
  `E = deltas.length` is derived from `deltas`; moduli `t, q`, coalitions `coalition, coalition'`,
  secrets `s`, ciphertexts `ct`, flat randomness lists `r0Flat, rRefFlat, deltas, rNewFlats`,
  shares, and smudging noise `e_sm` all use binary encodings (`min i n` and `min i' n'` cap
  coalition indices into unary via `ComputableInPolyTime.binary_min_unary'`).
* **Semantic guards:**
  - `shamirFHERefreshResidues_eq` and `shamirFHEEpochSharesResidues_eq`: unconditional given
    `[Fact q.Prime]`, `hkn : k < n`, `hnq : n < q` (including `d = 0` and `deltas = []`).
  - `shamirReshareResidues_eq_zero`: holds unconditionally for all `d, q, n, k', n'` (no primality,
    degree, or modulus guard) whenever `n' = 0`, `d = 0`, `q ≤ 1`, or every capped coalition index
    lies past `shares.length` and either `k' = 0` or it lies past `rNewFlats.length`.
  - `shamirReshareResidues_eq`: given `[Fact q.Prime]`, `hkn' : k' < n'`, `hnq' : n' < q`, gates
    `hnodup`/`hbound` on `d ≠ 0 → S.Nonempty →` and `hS` on `d ≠ 0 →` (including `d = 0`, `S = ∅`,
    `n = 0`, and `q ≤ n`).
  - `shamirBfvEpochDecryptResidues_eq`, `shamirBgvEpochDecryptResidues_eq`: no modulus guard beyond
    `[Fact q.Prime]`, `hkn`, `hnq`, and `hcop`; coalition guards gated on `d ≠ 0 → 1 < t →` (BFV)
    or `d ≠ 0 → t ≠ 1 →` (BGV), with `S.Nonempty` on `hnodup`/`hbound`.
  - `shamirBfvReshareDecryptResidues_eq`, `shamirBgvReshareDecryptResidues_eq`: no modulus guard
    beyond `[Fact q.Prime]`, `hkn`, `hnq`, `hkn'`, `hnq'`, and `hcop'`; new-committee coalition
    guards gated on `d ≠ 0 → 1 < t →` (BFV) or `d ≠ 0 → t ≠ 1 →` (BGV), and old-committee guards
    further gated on `S'.Nonempty →` (with `S.Nonempty` on `hnodup`/`hbound`).
  - All four `*_correct` corollaries inherit their spec noise budgets and coprimality hypotheses,
    gating coalition guards on `d ≠ 0 → 1 < t →` (BFV) or `d ≠ 0 → t ≠ 1 →` (BGV); derived
    parameters `k < n`, `k' < n'`, `n < q` (epoch), and `n' < q` (re-share) are omitted from the
    public statements (old-committee `n < q` remains on both re-share theorems).
* The four end-to-end pipelines are single-machine composites that take the secret `s` and all
  dealers' randomness (not a per-party distributed protocol). All definitions are computable, and
  all seven `ComputableInPolyTime` witnesses are unconditional. Statistical privacy,
  mobile-adversary `CloseTo` bounds, VSS/complaints, malicious dealers, and adaptive corruptions
  belong to `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirReshare.lean` and separate
  modules.
* Registered under `threshold-shamir-reshare-native` in
  `CslibFrontierResults.Entries.ThresholdShamirReshareNative`.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHERefreshResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHEEpochSharesResidues`: native single-epoch and
  multi-epoch proactive zero-share refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareResidues`: native dynamic-committee
  `(k, n) → (k', n')` Shamir re-sharing.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvEpochDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvEpochDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvReshareDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvReshareDecryptResidues`: end-to-end proactive epoch
  and dynamic-committee BFV and BGV decryption pipelines.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHERefreshResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHEEpochSharesResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareResidues_eq_zero`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvEpochDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvEpochDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvReshareDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvReshareDecryptResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvEpochDecryptResidues_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvEpochDecryptResidues_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvReshareDecryptResidues_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvReshareDecryptResidues_correct`: end-to-end exact
  plaintext recovery corollaries.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirFHERefreshResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirFHEEpochSharesResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirReshareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvEpochDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBgvEpochDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvReshareDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBgvReshareDecryptResidues`:
  unconditional uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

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
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [A. Herzberg, S. Jarecki, H. Krawczyk, and M. Yung, *Proactive Secret Sharing Or: How to Cope
  With Perpetual Leakage*][HerzbergJareckiKrawczykYung1995], CRYPTO '95, Springer, 1995.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.PublicKey
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.ThresholdRSA Turing.MultiTapeTM

/-! ### 1. Native Proactive Refresh, Re-Sharing, and End-to-End Pipelines -/

/-- Single-epoch proactive zero-share refresh across `n` parties over `List ℕ` residue vectors,
zipping `List.range n` with right-padded `shares` and adding zero-secret shares produced by
`PublicKey.shamirShareWord`. -/
@[expose] def shamirFHERefreshResidues (d q k n : ℕ) (rRefFlat : List ℕ)
    (shares : List (List ℕ)) : List (List ℕ) :=
  let sPad := shares ++ List.replicate (n - shares.length) []
  ((List.range n).zip sPad).map fun p =>
    addResidues q (padResidues d q p.2)
      (shamirShareWord d q k (List.replicate d 0) rRefFlat p.1)

/-- Multi-epoch proactive `(k + 1)`-of-`n` Shamir share trajectory: computes initial shares from
`s` and `r0Flat`, then folds `shamirFHERefreshResidues` over `deltas` (deriving epoch count
`deltas.length` from the list). -/
@[expose] def shamirFHEEpochSharesResidues (d q k n : ℕ) (s r0Flat : List ℕ)
    (deltas : List (List ℕ)) : List (List ℕ) :=
  let init := (List.range n).map (shamirShareWord d q k (padResidues d q s) r0Flat)
  deltas.foldl (fun acc rRef => shamirFHERefreshResidues d q k n rRef acc) init

/-- Dynamic-committee `(k, n) → (k', n')` Shamir re-sharing over `List ℕ` residue vectors: each
old party in `coalition` (capped with `min · n`) scales its share by
`(n!)⁻¹ * lagrangeIntList n cU i'` modulo `q` via `BinaryGcd.modInv`, re-shares at degree `k'`
to `n'` new parties, and sums sub-share vectors linearly via `List.zip` and `addResidues q`. -/
@[expose] def shamirReshareResidues (d q n k' n' : ℕ) (coalition : List ℕ)
    (rNewFlats shares : List (List ℕ)) : List (List ℕ) :=
  let cU := coalition.map fun i => min i n
  let invFac := BinaryGcd.modInv (Nat.factorial n % q) q
  let terms := coalition.map fun i =>
    let i' := min i n
    let w := (invFac * (lagrangeIntList n cU i' % (q : ℤ)).toNat) % q
    let ws := scaleResidues q w (padResidues d q (shares.getD i' []))
    let rNew := rNewFlats.getD i' []
    (List.range n').map fun j => shamirShareWord d q k' ws rNew j
  terms.foldl (fun acc t => (acc.zip t).map fun p => addResidues q p.1 p.2)
    (List.replicate n' (List.replicate d 0))

/-- End-to-end proactive multi-epoch Shamir threshold BFV decryption pipeline. -/
@[expose] def shamirBfvEpochDecryptResidues (d t q k n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (s r0Flat : List ℕ) (deltas : List (List ℕ))
    (e_sm : List (List ℤ)) : List ℕ :=
  let shares := shamirFHEEpochSharesResidues d q k n s r0Flat deltas
  shamirBfvDecryptResidues d t q n coalition ct (shamirPartialsZip d q n 1 ct shares e_sm)

/-- End-to-end proactive multi-epoch Shamir threshold BGV decryption pipeline. -/
@[expose] def shamirBgvEpochDecryptResidues (d t q k n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (s r0Flat : List ℕ) (deltas : List (List ℕ))
    (e_sm : List (List ℤ)) : List ℕ :=
  let shares := shamirFHEEpochSharesResidues d q k n s r0Flat deltas
  shamirBgvDecryptResidues d t q n coalition ct (shamirPartialsZip d q n (t : ℤ) ct shares e_sm)

/-- End-to-end dynamic-committee `(k, n) → (k', n')` Shamir re-sharing and BFV decryption
pipeline. -/
@[expose] def shamirBfvReshareDecryptResidues (d t q k n k' n' : ℕ)
    (coalition coalition' : List ℕ) (ct : List ℕ × List ℕ) (s r0Flat : List ℕ)
    (rNewFlats : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let init := (List.range n).map (shamirShareWord d q k (padResidues d q s) r0Flat)
  let newShares := shamirReshareResidues d q n k' n' coalition rNewFlats init
  shamirBfvDecryptResidues d t q n' coalition' ct (shamirPartialsZip d q n' 1 ct newShares e_sm)

/-- End-to-end dynamic-committee `(k, n) → (k', n')` Shamir re-sharing and BGV decryption
pipeline. -/
@[expose] def shamirBgvReshareDecryptResidues (d t q k n k' n' : ℕ)
    (coalition coalition' : List ℕ) (ct : List ℕ × List ℕ) (s r0Flat : List ℕ)
    (rNewFlats : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let init := (List.range n).map (shamirShareWord d q k (padResidues d q s) r0Flat)
  let newShares := shamirReshareResidues d q n k' n' coalition rNewFlats init
  shamirBgvDecryptResidues d t q n' coalition' ct
    (shamirPartialsZip d q n' (t : ℤ) ct newShares e_sm)

/-! ### 2. Shared Private Helpers -/

private theorem natCast_modInv_factorial_eq_inv {n q : ℕ} [Fact q.Prime] :
    ((BinaryGcd.modInv (Nat.factorial n % q) q : ℕ) : ZMod q) =
      (Nat.factorial n : ZMod q)⁻¹ := by
  have hdvd_iff := Nat.Prime.dvd_factorial (n := n) (Fact.out : q.Prime)
  by_cases hlt : n < q
  · rw [BinaryGcd.natCast_modInv_eq_inv_of_prime Fact.out
      (Nat.pos_of_ne_zero fun h0 => not_le_of_gt hlt (hdvd_iff.mp (Nat.dvd_of_mod_eq_zero h0)))
      (Nat.mod_lt _ (Fact.out : q.Prime).pos), ZMod.natCast_mod]
  · have hdvd := hdvd_iff.mpr (not_lt.mp hlt)
    rw [Nat.mod_eq_zero_of_dvd hdvd, BinaryGcd.modInv, Function.iterate_fixed
      (by simp [BinaryGcd.modInvStep, BinaryGcd.modInvInit]),
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, inv_zero]
    simp [BinaryGcd.modInvInit]

private theorem shamirShareWord_zero_secret_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (rsFlat : List ℕ) (i : Fin n) :
    shamirShareWord d q k (List.replicate d 0) rsFlat i.val =
      polyResidues (shamirShare hkn hnq (decodeShamirRand d q k rsFlat hkn hnq) 0 i).coeffs := by
  have hz : decodePolyResidues d q (List.replicate d 0) = 0 := by
    ext j
    simp [decodePolyResidues, List.getD_eq_getElem?_getD]
  simpa only [hz] using shamirShareWord_eq (d := d) hkn hnq (List.replicate d 0) rsFlat i

private theorem shamirShareWord_poly_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ) (i : Fin n) :
    shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val =
      polyResidues (shamirShare hkn hnq (decodeShamirRand d q k rsFlat hkn hnq) s i).coeffs := by
  simpa only [decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs] using
    shamirShareWord_eq (d := d) hkn hnq (polyResidues s.coeffs) rsFlat i

private theorem initShares_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ) :
    (List.range n).map (shamirShareWord d q k (padResidues d q (polyResidues s.coeffs)) r0Flat) =
      List.ofFn fun i : Fin n =>
        polyResidues (shamirShare hkn hnq (decodeShamirRand d q k r0Flat hkn hnq) s i).coeffs := by
  rw [padResidues_polyResidues]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact shamirShareWord_poly_eq hkn hnq s r0Flat ⟨i, hin⟩

private theorem addResidues_le_of_le {q : ℕ} {a b : List ℕ}
    (ha : ∀ v ∈ a, v ≤ q) (hb : ∀ v ∈ b, v ≤ q) :
    ∀ v ∈ addResidues q a b, v ≤ q := fun _ hv => by
  obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.mp hv
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [Nat.le_zero.mp (ha u (List.of_mem_zip huw).1),
      Nat.le_zero.mp (hb w (List.of_mem_zip huw).2)]
  · exact (Nat.mod_lt _ hq).le

private theorem shamirShareWord_len_le {d q k : ℕ} (s rsFlat : List ℕ) (i : ℕ) :
    (shamirShareWord d q k s rsFlat i).length = d ∧
      ∀ v ∈ shamirShareWord d q k s rsFlat i, v ≤ q := by
  refine ⟨by simp [shamirShareWord], fun _ hv => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  have hlt := Polynomial.evalCoeffListMod_lt q (i + 1)
    (s.getD j 0 :: (List.range k).map fun m => rsFlat.getD (m * d + j) 0)
  omega

private theorem polyVec_enc_le {m d q : ℕ} {acc : List (List ℕ)}
    (hacc : acc.length = m ∧ ∀ p ∈ acc, p.length = d ∧ ∀ v ∈ p, v ≤ q) :
    (encPolyVecResidues acc).length ≤ m * (2 * (d * (2 * (encNat q).length + 1)) + 1) := by
  refine length_encList_le_mul (encList encNat) hacc.1.le fun p hp => ?_
  have ⟨hlen, hbd⟩ := hacc.2 p hp
  exact length_encList_le_mul encNat hlen.le fun v hv => length_encNat_mono (hbd v hv)

private theorem foldl_addVec_eq_sum {d q n' : ℕ} [NeZero q]
    (l : List (Fin n' → Negacyclic (ZMod q) d)) (init : Fin n' → Negacyclic (ZMod q) d := 0) :
    (l.map fun f => List.ofFn fun j => polyResidues (f j).coeffs).foldl
        (fun acc t => (acc.zip t).map fun p => addResidues q p.1 p.2)
        (List.ofFn fun j => polyResidues (init j).coeffs) =
      List.ofFn fun j => polyResidues ((init + l.sum) j).coeffs := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, List.sum_cons, ← add_assoc, ← ih (init + x)]
    refine congrArg (fun a => List.foldl _ a _) (List.ext_getElem (by simp) fun _ _ _ => ?_)
    simp [addResidues_polyResidues]

private theorem shamirReshareTerm_zero {d q k' n' : ℕ} (w : ℕ) :
    (List.range n').map (fun j =>
      shamirShareWord d q k' (scaleResidues q w (padResidues d q [])) [] j) =
      List.replicate n' (List.replicate d 0) :=
  List.ext_getElem (by simp) fun j _ _ =>
    List.ext_getElem (by simp [shamirShareWord]) fun coord hc _ => by
      have hc' : coord < d := by simpa [shamirShareWord] using hc
      have hfold : ∀ k : ℕ,
          (List.replicate k 0).foldr (fun a acc => (a + (j + 1) * acc) % max q 1) 0 = 0 :=
        fun k => Nat.recOn k rfl fun _ ih => by simp [List.replicate_succ, ih]
      simp [shamirShareWord, scaleResidues, padResidues, Polynomial.evalCoeffListMod,
        List.map_const', List.getD_eq_getElem?_getD, hc', hfold k']

/-! ### 3. Exact Semantic Equivalences -/

/-- `shamirFHERefreshResidues` agrees with `ThresholdFHE.shamirFHERefresh` on canonical residue
lists under `[Fact q.Prime]`, `k < n`, and `n < q` (including `d = 0`). -/
theorem shamirFHERefreshResidues_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (rRefFlat : List ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) :
    shamirFHERefreshResidues d q k n rRefFlat (List.ofFn fun i => polyResidues (shares i).coeffs) =
      List.ofFn fun i =>
        polyResidues (shamirFHERefresh hkn hnq
          (decodeShamirRand d q k rRefFlat hkn hnq) shares i).coeffs := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  dsimp only [shamirFHERefreshResidues]
  simp only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn,
    padResidues_polyResidues]
  rw [shamirShareWord_zero_secret_eq hkn hnq rRefFlat ⟨i, hin⟩, addResidues_polyResidues]
  refine congrArg polyResidues (by
    ext j
    simp [shamirFHERefresh, shamirShare, Shamir.refreshShare])

/-- `shamirFHEEpochSharesResidues` agrees with `ThresholdFHE.shamirFHEEpochShares` at the final
epoch `Fin.last deltas.length` under `[Fact q.Prime]`, `k < n`, and `n < q` (including `d = 0`
and `deltas = []`). -/
theorem shamirFHEEpochSharesResidues_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ)
    (deltas : List (List ℕ)) :
    shamirFHEEpochSharesResidues d q k n (polyResidues s.coeffs) r0Flat deltas =
      List.ofFn fun i =>
        polyResidues (shamirFHEEpochShares hkn hnq
          (decodeShamirRand d q k r0Flat hkn hnq)
          (fun t : Fin deltas.length => decodeShamirRand d q k (deltas.getD t.val []) hkn hnq)
          s (Fin.last deltas.length) i).coeffs := by
  induction deltas using List.reverseRecOn with
  | nil =>
    dsimp only [shamirFHEEpochSharesResidues, List.foldl_nil]
    rw [initShares_eq hkn hnq s r0Flat]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hin : i < n := by simpa using hi
    simp only [List.getElem_ofFn, shamirFHEEpochShares, shamirShare, Negacyclic.coeffs_ofCoeffs,
      Shamir.epochShares, Shamir.epochRandomness, Fin.val_last, List.length_nil, Nat.not_lt_zero,
      Finset.filter_false, Finset.sum_empty, add_zero]
  | append_singleton ds rRef ih =>
    dsimp only [shamirFHEEpochSharesResidues] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      shamirFHERefreshResidues_eq hkn hnq rRef]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hin : i < n := by simpa using hi
    simp only [List.getElem_ofFn]
    have hsucc := congrFun (shamirFHEEpochShares_succ hkn hnq
      (decodeShamirRand d q k r0Flat hkn hnq)
      (fun t : Fin (ds ++ [rRef]).length =>
        decodeShamirRand d q k ((ds ++ [rRef]).getD t.val []) hkn hnq)
      s ⟨ds.length, by simp⟩) ⟨i, hin⟩
    have hcast : (⟨ds.length, by simp⟩ : Fin (ds ++ [rRef]).length).succ =
        Fin.last (ds ++ [rRef]).length := Fin.ext (by simp)
    rw [hcast] at hsucc
    rw [hsucc]
    refine congrArg (fun x : Negacyclic (ZMod q) d => polyResidues x.coeffs) ?_
    have hlast : decodeShamirRand d q k ((ds ++ [rRef]).getD ds.length []) hkn hnq =
        decodeShamirRand d q k rRef hkn hnq := by
      simp [List.getD_eq_getElem?_getD]
    have hprev : shamirFHEEpochShares hkn hnq (decodeShamirRand d q k r0Flat hkn hnq)
          (fun t : Fin (ds ++ [rRef]).length =>
            decodeShamirRand d q k ((ds ++ [rRef]).getD t.val []) hkn hnq)
          s (⟨ds.length, by simp⟩ : Fin (ds ++ [rRef]).length).castSucc =
        shamirFHEEpochShares hkn hnq (decodeShamirRand d q k r0Flat hkn hnq)
          (fun t : Fin ds.length => decodeShamirRand d q k (ds.getD t.val []) hkn hnq)
          s (Fin.last ds.length) := by
      funext p
      ext j
      simp only [shamirFHEEpochShares, Shamir.epochShares, Shamir.epochRandomness]
      refine congrArg (fun r => Shamir.share (Shamir.zmodShamirParams hkn hnq) r (s.coeffs j) p)
        (congrArg (decodeShamirRand d q k r0Flat hkn hnq j + ·) ?_)
      refine (Finset.sum_bij (fun (t : Fin ds.length) _ => (⟨t.val, by
          have := t.isLt
          simp⟩ : Fin (ds ++ [rRef]).length)) ?_ ?_ ?_ ?_).symm
      · intro t _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
      · intro a _ b _ h
        exact Fin.ext (congrArg (Fin.val (n := (ds ++ [rRef]).length)) h)
      · intro u hu
        have hlt : u.val < ds.length := (Finset.mem_filter.mp hu).2
        exact ⟨⟨u.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
      · intro t _
        simp [List.getD_eq_getElem?_getD, t.isLt]
    rw [hlast, hprev]

/-- `shamirReshareResidues` collapses to `List.replicate n' (List.replicate d 0)` with no primality,
degree, or modulus guard whenever `n' = 0`, `d = 0`, `q ≤ 1`, or every capped coalition index lies
past `shares.length` and either `k' = 0` or it lies past `rNewFlats.length`. -/
theorem shamirReshareResidues_eq_zero {d q n k' n' : ℕ} {coalition : List ℕ}
    {rNewFlats shares : List (List ℕ)}
    (h : n' = 0 ∨ d = 0 ∨ q ≤ 1 ∨
      ∀ i ∈ coalition, shares.length ≤ min i n ∧ (k' = 0 ∨ rNewFlats.length ≤ min i n)) :
    shamirReshareResidues d q n k' n' coalition rNewFlats shares =
      List.replicate n' (List.replicate d 0) := by
  dsimp only [shamirReshareResidues]
  have hfold : ∀ ls : List (List (List ℕ)),
      (∀ t ∈ ls, t = List.replicate n' (List.replicate d 0)) →
      ls.foldl (fun acc t => (acc.zip t).map fun p => addResidues q p.1 p.2)
        (List.replicate n' (List.replicate d 0)) = List.replicate n' (List.replicate d 0) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      rfl
    | cons t ts ih =>
      intro hls
      rw [List.foldl_cons, hls t (by simp),
        show ((List.replicate n' (List.replicate d 0)).zip
            (List.replicate n' (List.replicate d 0))).map
            (fun p => addResidues q p.1 p.2) = List.replicate n' (List.replicate d 0) from
          List.ext_getElem (by simp) fun _ _ _ => by simp [addResidues_replicate_zero]]
      exact ih fun u hu => hls u (List.mem_cons_of_mem _ hu)
  refine hfold _ fun _ ht => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  rcases h with rfl | rfl | hq1 | hoob
  · rfl
  · exact List.ext_getElem (by simp) fun _ _ _ => by simp [shamirShareWord]
  · refine List.ext_getElem (by simp) fun j _ _ => List.ext_getElem (by simp [shamirShareWord])
      fun c _ _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, shamirShareWord]
    have hlt := Polynomial.evalCoeffListMod_lt q (j + 1)
      ((scaleResidues q (BinaryGcd.modInv (Nat.factorial n % q) q *
          (lagrangeIntList n (coalition.map fun u => min u n) (min i n) % (q : ℤ)).toNat % q)
        (padResidues d q (shares.getD (min i n) []))).getD c 0 ::
        (List.range k').map fun m => (rNewFlats.getD (min i n) []).getD (m * d + c) 0)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hoob i hi).1, Option.getD_none]
    rcases (hoob i hi).2 with rfl | hr
    · exact List.ext_getElem (by simp) fun j _ _ =>
        List.ext_getElem (by simp [shamirShareWord]) fun c hc _ => by
          have hc' : c < d := by simpa [shamirShareWord] using hc
          simp [shamirShareWord, scaleResidues, padResidues, Polynomial.evalCoeffListMod,
            List.getD_eq_getElem?_getD, hc']
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr, Option.getD_none]
      exact shamirReshareTerm_zero _

/-- `shamirReshareResidues` agrees with `ThresholdFHE.shamirReshare` on canonical residue lists
under `[Fact q.Prime]`, `k' < n'`, and `n' < q`, with `hnodup`/`hbound` gated on
`d ≠ 0 → S.Nonempty →` and `hS` gated on `d ≠ 0 →` (including `d = 0`, `S = ∅`, `n = 0`, and
`q ≤ n`). -/
theorem shamirReshareResidues_eq {d q n k' n' : ℕ} [Fact q.Prime]
    (hkn' : k' < n') (hnq' : n' < q) {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (rNewFlats : Fin n → List ℕ) (shares : Fin n → Negacyclic (ZMod q) d) :
    shamirReshareResidues d q n k' n' coalition
        (List.ofFn rNewFlats) (List.ofFn fun i => polyResidues (shares i).coeffs) =
      List.ofFn fun j =>
        polyResidues (shamirReshare hkn' hnq' S
          (fun i => decodeShamirRand d q k' (rNewFlats i) hkn' hnq') shares j).coeffs := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  by_cases hd : d = 0
  · exact hd ▸ by simp [shamirReshareResidues_eq_zero (Or.inr (Or.inl rfl)), polyResidues]
  · by_cases hne : S.Nonempty
    · let cFin : List (Fin n) := coalition.attach.map fun x => ⟨x.val, hbound hd hne _ x.property⟩
      let termFn (i : Fin n) (j : Fin n') := shamirShare hkn' hnq'
        (decodeShamirRand d q k' (rNewFlats i) hkn' hnq')
        (((Nat.factorial n : ZMod q)⁻¹ * (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q)) •
          shares i) j
      have hcEq : cFin.map Fin.val = coalition := by simp [cFin]
      have hcU : coalition.map (min · n) = coalition := (List.map_congr_left (g := id) fun j hj =>
        Nat.min_eq_left (hbound hd hne j hj).le).trans (List.map_id coalition)
      have hcFin_nd : cFin.Nodup := (List.nodup_map_iff_inj_on
        (List.nodup_attach.mpr (hnodup hd hne))).mpr fun _ _ _ _ h => Subtype.ext (Fin.ext_iff.mp h)
      have hcFin_eq : cFin.toFinset = S := Finset.ext fun i => by
        simpa [cFin, hS hd i] using ⟨fun ⟨_, ha, he⟩ => he ▸ ha, fun hi => ⟨i.val, hi, rfl⟩⟩
      dsimp only [shamirReshareResidues]
      rw [← List.ofFn_const (n := n'), ← polyResidues_zero (q := q) (d := d)]
      refine (congrArg (List.foldl _ _)
        (a₂ := (cFin.map termFn).map fun f => List.ofFn fun j => polyResidues (f j).coeffs) (by
          rw [List.map_map (l := cFin), ← hcEq, List.map_map (l := cFin), hcEq]
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, hcU, termFn, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, Nat.min_eq_left i.isLt.le, i.isLt, ↓reduceDIte, Option.getD_some,
            padResidues_polyResidues, scaleResidues_polyResidues, ← Negacyclic.coeffs_smul]
          rw [ZMod.natCast_mod, Nat.cast_mul, natCast_modInv_factorial_eq_inv,
            ← lagrangeIntList_eq (hnodup hd hne) (hbound hd hne) (hS hd) i,
            ← Int.cast_natCast (R := ZMod q) (lagrangeIntList n coalition i.val % (q : ℤ)).toNat,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne q))),
            ZMod.intCast_mod]
          exact List.ext_getElem (by simp) fun j hj _ => by
            simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using
              shamirShareWord_poly_eq hkn' hnq' _ _ ⟨j, by simpa using hj⟩)).trans
        ((foldl_addVec_eq_sum _ (init := 0)).trans (by
          rw [zero_add]
          exact List.ext_getElem (by simp) fun j hj _ => by
            simpa only [List.getElem_ofFn, shamirReshare, ← Finset.sum_apply, termFn] using
              congrArg (fun p : Negacyclic (ZMod q) d => polyResidues p.coeffs)
                (congrFun ((List.sum_toFinset termFn hcFin_nd).symm.trans (by rw [hcFin_eq]))
                  ⟨j, by simpa using hj⟩)))
    · rw [shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inr fun i hi => by
        simp [le_min (not_lt.mp fun hlt => hne ⟨⟨i, hlt⟩, (hS hd ⟨i, hlt⟩).mpr hi⟩) le_rfl])))]
      simp [shamirReshare, Finset.not_nonempty_iff_eq_empty.mp hne, polyResidues_zero]

private theorem shamirReshareResidues_length {d q n k' n' : ℕ} (coalition : List ℕ)
    (rNewFlats shares : List (List ℕ)) :
    (shamirReshareResidues d q n k' n' coalition rNewFlats shares).length = n' := by
  have hgen : ∀ (acc : List (List ℕ)) (ls : List (List (List ℕ))),
      acc.length = n' → (∀ t ∈ ls, t.length = n') →
      (ls.foldl (fun a t => (a.zip t).map fun p => addResidues q p.1 p.2) acc).length = n' :=
    fun acc ls => by
      induction ls generalizing acc with
      | nil => exact fun h _ => h
      | cons t ts ih =>
        exact fun h hls =>
          ih _ (by simp [h, hls t (by simp)]) fun u hu => hls u (List.mem_cons_of_mem _ hu)
  exact hgen _ _ (by simp) fun _ ht => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    simp

/-- `shamirBfvEpochDecryptResidues` agrees with `shamirBfvDecrypt` over `shamirFHEEpochShares` at
`Fin.last deltas.length`, with no modulus guard beyond `[Fact q.Prime]`, `k < n`, `n < q`. -/
theorem shamirBfvEpochDecryptResidues_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → 1 < t → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ)
    (deltas : List (List ℕ)) (e_sm : Fin n → Negacyclic ℤ d) :
    let shares := shamirFHEEpochShares hkn hnq (decodeShamirRand d q k r0Flat hkn hnq)
      (fun u : Fin deltas.length => decodeShamirRand d q k (deltas.getD u.val []) hkn hnq)
      s (Fin.last deltas.length)
    shamirBfvEpochDecryptResidues d t q k n coalition (ctResidues ct)
        (polyResidues s.coeffs) r0Flat deltas (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ct
        (fun i => shamirPartial n 1 ct (shares i) (e_sm i))).coeffs := by
  intro shares
  dsimp only [shamirBfvEpochDecryptResidues]
  rw [shamirFHEEpochSharesResidues_eq hkn hnq s r0Flat deltas,
    shamirPartialsZip_eq 1 (fun _ _ _ => (Fact.out : q.Prime).pos) ct shares e_sm]
  exact shamirBfvDecryptResidues_eq hcop
    (fun hd ht _ hne => hnodup hd ht hne)
    (fun hd ht _ hne => hbound hd ht hne)
    (fun hd ht _ => hS hd ht) ct _

/-- `shamirBgvEpochDecryptResidues` agrees with `shamirBgvDecrypt` over `shamirFHEEpochShares` at
`Fin.last deltas.length`, gating coalition guards on `d ≠ 0 → t ≠ 1 →`. -/
theorem shamirBgvEpochDecryptResidues_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ)
    (deltas : List (List ℕ)) (e_sm : Fin n → Negacyclic ℤ d) :
    let shares := shamirFHEEpochShares hkn hnq (decodeShamirRand d q k r0Flat hkn hnq)
      (fun u : Fin deltas.length => decodeShamirRand d q k (deltas.getD u.val []) hkn hnq)
      s (Fin.last deltas.length)
    shamirBgvEpochDecryptResidues d t q k n coalition (ctResidues ct)
        (polyResidues s.coeffs) r0Flat deltas (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ct
        (fun i => shamirPartial n (t : ℤ) ct (shares i) (e_sm i))).coeffs := by
  intro shares
  dsimp only [shamirBgvEpochDecryptResidues]
  rw [shamirFHEEpochSharesResidues_eq hkn hnq s r0Flat deltas,
    shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => (Fact.out : q.Prime).pos) ct shares e_sm]
  exact shamirBgvDecryptResidues_eq hcop
    (fun _ _ _ => (Fact.out : q.Prime).pos)
    (fun hd ht _ hne => hnodup hd ht hne)
    (fun hd ht _ hne => hbound hd ht hne)
    (fun hd ht _ => hS hd ht) ct _

/-- `shamirBfvReshareDecryptResidues` agrees with `shamirBfvDecrypt` over `shamirReshare` of
`shamirShare`, gating new-committee coalition guards on `d ≠ 0 → 1 < t →` and old-committee
guards on `d ≠ 0 → 1 < t → S'.Nonempty →`. -/
theorem shamirBfvReshareDecryptResidues_eq {d t q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    {coalition coalition' : List ℕ} {S : Finset (Fin n)} {S' : Finset (Fin n')}
    (hnodup : d ≠ 0 → 1 < t → S'.Nonempty → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → S'.Nonempty → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → S'.Nonempty → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (hnodup' : d ≠ 0 → 1 < t → S'.Nonempty → coalition'.Nodup)
    (hbound' : d ≠ 0 → 1 < t → S'.Nonempty → ∀ i ∈ coalition', i < n')
    (hS' : d ≠ 0 → 1 < t → ∀ i : Fin n', i ∈ S' ↔ i.val ∈ coalition')
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ)
    (rNewFlats : Fin n → List ℕ) (e_sm : Fin n' → Negacyclic ℤ d) :
    let newShares := shamirReshare hkn' hnq' S
      (fun i => decodeShamirRand d q k' (rNewFlats i) hkn' hnq')
      (shamirShare hkn hnq (decodeShamirRand d q k r0Flat hkn hnq) s)
    shamirBfvReshareDecryptResidues d t q k n k' n' coalition coalition' (ctResidues ct)
        (polyResidues s.coeffs) r0Flat (List.ofFn rNewFlats)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop' S' ct
        (fun j => shamirPartial n' 1 ct (newShares j) (e_sm j))).coeffs := by
  intro newShares
  by_cases hsmall : d = 0 ∨ t ≤ 1
  · have hsmall' : d = 0 ∨ q ≤ 1 ∨ t ≤ 1 := hsmall.imp_right Or.inr
    rw [shamirBfvReshareDecryptResidues, shamirBfvDecryptResidues_eq_zero hsmall',
      ← shamirBfvDecryptResidues_eq_zero (q := q) (n := n') (coalition := coalition')
        (ct := ctResidues ct) (partials := List.ofFn fun j =>
          polyResidues (shamirPartial n' 1 ct (newShares j) (e_sm j)).coeffs) hsmall']
    exact shamirBfvDecryptResidues_eq hcop'
      (fun hd ht _ _ => by rcases hsmall with rfl | _ <;> omega)
      (fun hd ht _ _ => by rcases hsmall with rfl | _ <;> omega)
      (fun hd ht _ => by rcases hsmall with rfl | _ <;> omega) ct _
  · push Not at hsmall
    rcases hsmall with ⟨hd, ht1⟩
    by_cases hne' : S'.Nonempty
    · dsimp only [shamirBfvReshareDecryptResidues]
      rw [initShares_eq hkn hnq s r0Flat,
        shamirReshareResidues_eq hkn' hnq' (fun _ hne => hnodup hd ht1 hne' hne)
          (fun _ hne => hbound hd ht1 hne' hne) (fun _ => hS hd ht1 hne') rNewFlats,
        shamirPartialsZip_eq 1 (fun _ _ _ => (Fact.out : q.Prime).pos) ct newShares e_sm]
      exact shamirBfvDecryptResidues_eq hcop' (fun _ _ _ hne => hnodup' hd ht1 hne)
        (fun _ _ _ hne => hbound' hd ht1 hne) (fun _ _ _ => hS' hd ht1) ct _
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne'
      have hres := shamirBfvDecryptResidues_eq hcop'
        (fun _ _ _ h => absurd h Finset.not_nonempty_empty)
        (fun _ _ _ h => absurd h Finset.not_nonempty_empty) (fun _ _ _ => hS' hd ht1) ct
        (fun j => shamirPartial n' 1 ct (newShares j) (e_sm j))
      have h_empty := lagrangeSumResidues_empty_eq (d := d) (q := q) (hS' hd ht1)
        (partials := List.ofFn fun i =>
          polyResidues (shamirPartial n' 1 ct (newShares i) (e_sm i)).coeffs) (by simp)
      rw [shamirBfvReshareDecryptResidues, shamirBfvDecryptResidues, shamirCombineResidues,
        lagrangeSumResidues_empty_eq (hS' hd ht1)
          (by simp [shamirPartialsZip, shamirReshareResidues_length])]
      simpa only [shamirBfvDecryptResidues, shamirCombineResidues, h_empty] using hres

/-- `shamirBgvReshareDecryptResidues` agrees with `shamirBgvDecrypt` over `shamirReshare` of
`shamirShare`, gating new-committee coalition guards on `d ≠ 0 → t ≠ 1 →` and old-committee
guards on `d ≠ 0 → t ≠ 1 → S'.Nonempty →`. -/
theorem shamirBgvReshareDecryptResidues_eq {d t q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    {coalition coalition' : List ℕ} {S : Finset (Fin n)} {S' : Finset (Fin n')}
    (hnodup : d ≠ 0 → t ≠ 1 → S'.Nonempty → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S'.Nonempty → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → S'.Nonempty → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (hnodup' : d ≠ 0 → t ≠ 1 → S'.Nonempty → coalition'.Nodup)
    (hbound' : d ≠ 0 → t ≠ 1 → S'.Nonempty → ∀ i ∈ coalition', i < n')
    (hS' : d ≠ 0 → t ≠ 1 → ∀ i : Fin n', i ∈ S' ↔ i.val ∈ coalition')
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (r0Flat : List ℕ)
    (rNewFlats : Fin n → List ℕ) (e_sm : Fin n' → Negacyclic ℤ d) :
    let newShares := shamirReshare hkn' hnq' S
      (fun i => decodeShamirRand d q k' (rNewFlats i) hkn' hnq')
      (shamirShare hkn hnq (decodeShamirRand d q k r0Flat hkn hnq) s)
    shamirBgvReshareDecryptResidues d t q k n k' n' coalition coalition' (ctResidues ct)
        (polyResidues s.coeffs) r0Flat (List.ofFn rNewFlats)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop' S' ct
        (fun j => shamirPartial n' (t : ℤ) ct (newShares j) (e_sm j))).coeffs := by
  intro newShares
  by_cases hsmall : d = 0 ∨ t = 1
  · have hsmall' : d = 0 ∨ q = 1 ∨ t = 1 := hsmall.imp_right Or.inr
    rw [shamirBgvReshareDecryptResidues, shamirBgvDecryptResidues_eq_zero hsmall',
      ← shamirBgvDecryptResidues_eq_zero (q := q) (n := n') (coalition := coalition')
        (ct := ctResidues ct) (partials := List.ofFn fun j =>
          polyResidues (shamirPartial n' (t : ℤ) ct (newShares j) (e_sm j)).coeffs) hsmall']
    exact shamirBgvDecryptResidues_eq hcop' (fun _ _ _ => (Fact.out : q.Prime).pos)
      (fun hd ht _ _ => by rcases hsmall with rfl | rfl <;> contradiction)
      (fun hd ht _ _ => by rcases hsmall with rfl | rfl <;> contradiction)
      (fun hd ht _ => by rcases hsmall with rfl | rfl <;> contradiction) ct _
  · push Not at hsmall
    rcases hsmall with ⟨hd, ht⟩
    by_cases hne' : S'.Nonempty
    · dsimp only [shamirBgvReshareDecryptResidues]
      rw [initShares_eq hkn hnq s r0Flat,
        shamirReshareResidues_eq hkn' hnq' (fun _ hne => hnodup hd ht hne' hne)
          (fun _ hne => hbound hd ht hne' hne) (fun _ => hS hd ht hne') rNewFlats,
        shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => (Fact.out : q.Prime).pos) ct newShares e_sm]
      exact shamirBgvDecryptResidues_eq hcop' (fun _ _ _ => (Fact.out : q.Prime).pos)
        (fun _ _ _ hne => hnodup' hd ht hne) (fun _ _ _ hne => hbound' hd ht hne)
        (fun _ _ _ => hS' hd ht) ct _
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne'
      have hres := shamirBgvDecryptResidues_eq hcop' (fun _ _ _ => (Fact.out : q.Prime).pos)
        (fun _ _ _ h => absurd h Finset.not_nonempty_empty)
        (fun _ _ _ h => absurd h Finset.not_nonempty_empty) (fun _ _ _ => hS' hd ht) ct
        (fun j => shamirPartial n' (t : ℤ) ct (newShares j) (e_sm j))
      have h_empty := lagrangeSumResidues_empty_eq (d := d) (q := q) (hS' hd ht)
        (partials := List.ofFn fun i =>
          polyResidues (shamirPartial n' (t : ℤ) ct (newShares i) (e_sm i)).coeffs) (by simp)
      rw [shamirBgvReshareDecryptResidues, shamirBgvDecryptResidues, shamirCombineResidues,
        lagrangeSumResidues_empty_eq (hS' hd ht)
          (by simp [shamirPartialsZip, shamirReshareResidues_length])]
      simpa only [shamirBgvDecryptResidues, shamirCombineResidues, h_empty] using hres

/-! ### 4. End-to-End Exact Plaintext Recovery Corollaries -/

private theorem polyResidues_mod_one {d : ℕ} (m : Negacyclic (ZMod 1) d) :
    List.replicate d 0 = polyResidues m.coeffs :=
  List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
    simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]

private theorem two_le_of_coprime_ne_one {t q n : ℕ} [Fact q.Prime]
    (hcop : Nat.Coprime (Nat.factorial n) t) (ht1 : t ≠ 1) (hle : q ≤ n) : 2 ≤ t := by
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have h1 : n.factorial = 1 := Nat.coprime_zero_right _ |>.mp hcop
    have : n ≤ 1 := by
      by_contra hn
      have hge2 : 2 ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_dvd_factorial (show 2 ≤ n by omega))
      omega
    have := (Fact.out : q.Prime).two_le
    omega
  · omega

private theorem bfv_lt_of_coprime_of_bound {t q n B_e B_sm c : ℕ} [Fact q.Prime]
    (ht : 1 < t) (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + c * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) : n < q := by
  by_contra hle
  have hqd : q ∣ Nat.factorial n := (Nat.Prime.dvd_factorial Fact.out).mpr (not_lt.mp hle)
  have hntd : ¬ t ∣ q := fun hd =>
    not_le_of_gt ht ((hcop.symm.eq_one_of_dvd (Nat.dvd_trans hd hqd)) ▸ le_rfl)
  have hmod_pos : 1 ≤ q % t := Nat.pos_of_ne_zero fun h0 => hntd (Nat.dvd_of_mod_eq_zero h0)
  have hfac_ge : q ≤ Nat.factorial n ^ 2 :=
    (not_lt.mp hle).trans ((Nat.self_le_factorial n).trans (by nlinarith))
  have hterm : q ≤ (q % t) * (Nat.factorial n ^ 2 * (t - 1)) :=
    hfac_ge.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ hmod_pos))
  omega

private theorem shamirBfv_correct_of_eq {d t q n B_e B_sm c : ℕ} [Fact q.Prime] [NeZero t]
    (hcop : Nat.Coprime (Nat.factorial n) t) {coalition : List ℕ} {ct : List ℕ × List ℕ}
    {shares : List (List ℕ)} {m : Negacyclic (ZMod t) d} {lhs : List ℕ}
    (hlhs : t = 1 → lhs = shamirBfvDecryptResidues d t q n coalition ct shares)
    (hrest : 1 < t → n < q → lhs = polyResidues m.coeffs)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + c * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    lhs = polyResidues m.coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [hlhs rfl, shamirBfvDecryptResidues_eq_zero (Or.inr (Or.inr le_rfl))]
    exact polyResidues_mod_one m
  · have ht : 1 < t := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne t, ht1⟩
    exact hrest ht (bfv_lt_of_coprime_of_bound ht hcop hq)

private theorem shamirBgvDecryptResidues_eq_of_dvd {d t q n B_v B_sm : ℕ} [Fact q.Prime]
    (hcop : Nat.Coprime (Nat.factorial n) t) (ht : 2 ≤ t)
    (hle : q ≤ n) {coalition : List ℕ} {S : Finset (Fin n)} (hS_ne : S.Nonempty)
    (hnodup : coalition.Nodup) (hbound : ∀ i ∈ coalition, i < n)
    (hS : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (shares : List (List ℕ)) (hsh : shares.length = n) (e_sm : Fin n → Negacyclic ℤ d)
    (hmod : castPoly (q := t) v = m)
    (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    shamirBgvDecryptResidues d t q n coalition (ctResidues ct)
        (shamirPartialsZip d q n (t : ℤ) (ctResidues ct) shares
          (List.ofFn fun i => List.ofFn (e_sm i).coeffs)) =
      polyResidues m.coeffs := by
  have hqd : q ∣ Nat.factorial n := (Nat.Prime.dvd_factorial Fact.out).mpr hle
  have hmod0 : Nat.factorial n % q = 0 := Nat.mod_eq_zero_of_dvd hqd
  have hfac_ge : q ≤ Nat.factorial n ^ 2 :=
    hle.trans ((Nat.self_le_factorial n).trans (by nlinarith))
  have hcard_pos : 1 ≤ S.card := S.card_pos.mpr hS_ne
  have hBv : B_v = 0 := by
    by_contra h0
    have : q ≤ Nat.factorial n ^ 2 * B_v := hfac_ge.trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hBsm : B_sm = 0 := by
    by_contra h0
    have htb : 1 ≤ t * B_sm := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h0)
    have : q ≤ S.card * Nat.factorial n ^ 2 * t * B_sm := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hcard_pos hfac_ge) htb
      nlinarith
    omega
  have hv0 : v = 0 := by
    ext j
    exact abs_nonpos_iff.mp (by simpa [hBv] using hv j)
  have hm0 : m = 0 := by
    rw [← hmod, hv0]
    simp [castPoly]
  have he0 : ∀ i ∈ S, e_sm i = 0 := fun i hi => by
    ext j
    exact abs_nonpos_iff.mp (by simpa [hBsm] using hsm i hi j)
  have hzip : shamirPartialsZip d q n (t : ℤ) (ctResidues ct) shares
      (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      shamirPartialsZip d q n (t : ℤ) (ctResidues ct)
        (List.ofFn fun _ : Fin n => polyResidues (0 : Negacyclic (ZMod q) d).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) := by
    have hpad : ∀ m : ℕ, padResidues d q (List.replicate m 0) = List.replicate d 0 := fun m =>
      List.ext_getElem (by simp [padResidues]) fun k _ _ => by
        by_cases hkm : k < m
        · simp [padResidues, List.getD_eq_getElem?_getD, hkm]
        · simp [padResidues, List.getD_eq_getElem?_getD, hkm]
    refine List.ext_getElem (by simp [shamirPartialsZip, hsh]) fun i hi _ => ?_
    simp only [shamirPartialsZip, List.getElem_map, List.getElem_zip, shamirPartialResidues,
      hmod0, partialScaledResidues, scaleResidues, hsh, List.length_ofFn, Nat.zero_mul,
      Nat.zero_mod, List.map_const', hpad, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.getElem_ofFn]
  rw [hzip, shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => (Fact.out : q.Prime).pos) ct _ e_sm,
    shamirBgvDecryptResidues_eq hcop (fun _ _ _ => (Fact.out : q.Prime).pos)
      (fun _ _ _ _ => hnodup) (fun _ _ _ _ => hbound) (fun _ _ _ => hS) ct _, hm0]
  have hcomb : shamirCombine S ct (fun i => shamirPartial n (t : ℤ) ct 0 (e_sm i)) = 0 := by
    have hfn : (Nat.factorial n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    have hsum : (∑ i ∈ S, (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q) •
        shamirPartial n (t : ℤ) ct 0 (e_sm i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [shamirPartial, partialScaled, hfn, he0 i hi]
    simp [shamirCombine, combine, hfn, hsum]
  simp [shamirBgvDecrypt, hcomb, BGV.decrypt, Ciphertext.phase, centerLiftPoly, mapPoly,
    polyResidues, Function.comp_def]

/-- Exact plaintext recovery for native proactive multi-epoch Shamir BFV decryption. -/
theorem shamirBfvEpochDecryptResidues_correct {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t]
    (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcard : k + 1 ≤ S.card)
    (hnodup : d ≠ 0 → 1 < t → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (err : Negacyclic ℤ d) (r0Flat : List ℕ) (deltas : List (List ℕ))
    (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + err))
    (he : ∀ j : Fin d, |err.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    shamirBfvEpochDecryptResidues d t q k n coalition (ctResidues ct)
        (polyResidues s.coeffs) r0Flat deltas (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  have hkn : k < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hcard.trans (by simpa using S.card_le_univ))
  refine shamirBfv_correct_of_eq hcop (fun _ => rfl) (fun _ hnq => ?_) hq
  rw [shamirBfvEpochDecryptResidues_eq hkn hnq hcop (fun hd ht _ => hnodup hd ht)
    (fun hd ht _ => hbound hd ht) hS ct s r0Flat deltas e_sm,
    shamirBfvDecrypt_epoch_correct hkn hnq hcop _ _ s (Fin.last deltas.length) S hcard ct m err
      e_sm hphase he hsm hq]

/-- Exact plaintext recovery for native proactive multi-epoch Shamir BGV decryption. -/
theorem shamirBgvEpochDecryptResidues_correct {d t q k n B_v B_sm : ℕ} [Fact q.Prime]
    (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcard : k + 1 ≤ S.card)
    (hnodup : d ≠ 0 → t ≠ 1 → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (r0Flat : List ℕ) (deltas : List (List ℕ))
    (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    shamirBgvEpochDecryptResidues d t q k n coalition (ctResidues ct)
        (polyResidues s.coeffs) r0Flat deltas (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  have hkn : k < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hcard.trans (by simpa using S.card_le_univ))
  by_cases hd : d = 0
  · subst hd
    simp [shamirBgvEpochDecryptResidues, shamirBgvDecryptResidues_eq_zero (Or.inl rfl),
      polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      rw [shamirBgvEpochDecryptResidues,
        shamirBgvDecryptResidues_eq_zero (Or.inr (Or.inr rfl))]
      exact polyResidues_mod_one m
    · by_cases hnq : n < q
      · rw [shamirBgvEpochDecryptResidues_eq hkn hnq hcop (fun hd ht _ => hnodup hd ht)
          (fun hd ht _ => hbound hd ht) hS ct s r0Flat deltas e_sm,
          shamirBgvDecrypt_epoch_correct hkn hnq hcop _ _ s (Fin.last deltas.length) S hcard ct v m
            e_sm hphase hmod hv hsm hq]
      · have hsh : (shamirFHEEpochSharesResidues d q k n (polyResidues s.coeffs) r0Flat
            deltas).length = n := by
          dsimp only [shamirFHEEpochSharesResidues]
          induction deltas using List.reverseRecOn with
          | nil => simp
          | append_singleton ds rRef _ =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp only [shamirFHERefreshResidues, List.length_map, List.length_zip,
              List.length_range, List.length_append, List.length_replicate]
            omega
        exact shamirBgvDecryptResidues_eq_of_dvd hcop
          (two_le_of_coprime_ne_one hcop ht1 (not_lt.mp hnq)) (not_lt.mp hnq)
          (Finset.card_pos.mp (by omega)) (hnodup hd ht1) (hbound hd ht1) (hS hd ht1) ct v m _
          hsh e_sm hmod hv hsm hq

/-- Exact plaintext recovery for native dynamic-committee `(k, n) → (k', n')` Shamir BFV
re-sharing and decryption. -/
theorem shamirBfvReshareDecryptResidues_correct {d t q k n k' n' B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t]
    (hnq : n < q) (hcop' : Nat.Coprime (Nat.factorial n') t)
    {coalition coalition' : List ℕ} {S : Finset (Fin n)} {S' : Finset (Fin n')}
    (hcard : k + 1 ≤ S.card) (hcard' : k' + 1 ≤ S'.card)
    (hnodup : d ≠ 0 → 1 < t → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (hnodup' : d ≠ 0 → 1 < t → coalition'.Nodup)
    (hbound' : d ≠ 0 → 1 < t → ∀ i ∈ coalition', i < n')
    (hS' : d ≠ 0 → 1 < t → ∀ i : Fin n', i ∈ S' ↔ i.val ∈ coalition')
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (err : Negacyclic ℤ d) (r0Flat : List ℕ) (rNewFlats : Fin n → List ℕ)
    (e_sm : Fin n' → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + err))
    (he : ∀ j : Fin d, |err.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S', ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (Nat.factorial n' ^ 2 * B_e + S'.card * Nat.factorial n' ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n' ^ 2 * (t - 1))) < q) :
    shamirBfvReshareDecryptResidues d t q k n k' n' coalition coalition' (ctResidues ct)
        (polyResidues s.coeffs) r0Flat (List.ofFn rNewFlats)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  have hkn : k < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hcard.trans (by simpa using S.card_le_univ))
  have hkn' : k' < n' :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k') (hcard'.trans (by simpa using S'.card_le_univ))
  refine shamirBfv_correct_of_eq hcop' (fun _ => rfl) (fun _ hnq' => ?_) hq
  rw [shamirBfvReshareDecryptResidues_eq hkn hnq hkn' hnq' hcop'
    (fun hd ht _ _ => hnodup hd ht) (fun hd ht _ _ => hbound hd ht) (fun hd ht _ => hS hd ht)
    (fun hd ht _ => hnodup' hd ht) (fun hd ht _ => hbound' hd ht) hS' ct s r0Flat rNewFlats e_sm,
    shamirBfvDecrypt_reshare_correct hkn hnq hkn' hnq' hcop' S hcard _ _ s S' hcard' ct m err
      e_sm hphase he hsm hq]

/-- Exact plaintext recovery for native dynamic-committee `(k, n) → (k', n')` Shamir BGV
re-sharing and decryption. -/
theorem shamirBgvReshareDecryptResidues_correct {d t q k n k' n' B_v B_sm : ℕ} [Fact q.Prime]
    (hnq : n < q) (hcop' : Nat.Coprime (Nat.factorial n') t)
    {coalition coalition' : List ℕ} {S : Finset (Fin n)} {S' : Finset (Fin n')}
    (hcard : k + 1 ≤ S.card) (hcard' : k' + 1 ≤ S'.card)
    (hnodup : d ≠ 0 → t ≠ 1 → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (hnodup' : d ≠ 0 → t ≠ 1 → coalition'.Nodup)
    (hbound' : d ≠ 0 → t ≠ 1 → ∀ i ∈ coalition', i < n')
    (hS' : d ≠ 0 → t ≠ 1 → ∀ i : Fin n', i ∈ S' ↔ i.val ∈ coalition')
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (r0Flat : List ℕ) (rNewFlats : Fin n → List ℕ)
    (e_sm : Fin n' → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S', ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n' ^ 2 * B_v + S'.card * Nat.factorial n' ^ 2 * t * B_sm) < q) :
    shamirBgvReshareDecryptResidues d t q k n k' n' coalition coalition' (ctResidues ct)
        (polyResidues s.coeffs) r0Flat (List.ofFn rNewFlats)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  have hkn : k < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hcard.trans (by simpa using S.card_le_univ))
  have hkn' : k' < n' :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k') (hcard'.trans (by simpa using S'.card_le_univ))
  by_cases hd : d = 0
  · subst hd
    simp [shamirBgvReshareDecryptResidues, shamirBgvDecryptResidues_eq_zero (Or.inl rfl),
      polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      rw [shamirBgvReshareDecryptResidues,
        shamirBgvDecryptResidues_eq_zero (Or.inr (Or.inr rfl))]
      exact polyResidues_mod_one m
    · by_cases hnq' : n' < q
      · rw [shamirBgvReshareDecryptResidues_eq hkn hnq hkn' hnq' hcop'
          (fun hd ht _ _ => hnodup hd ht) (fun hd ht _ _ => hbound hd ht) (fun hd ht _ => hS hd ht)
          (fun hd ht _ => hnodup' hd ht) (fun hd ht _ => hbound' hd ht) hS' ct s r0Flat rNewFlats
          e_sm,
          shamirBgvDecrypt_reshare_correct hkn hnq hkn' hnq' hcop' S hcard _ _ s S' hcard' ct v m
            e_sm hphase hmod hv hsm hq]
      · exact shamirBgvDecryptResidues_eq_of_dvd hcop'
          (two_le_of_coprime_ne_one hcop' ht1 (not_lt.mp hnq')) (not_lt.mp hnq')
          (Finset.card_pos.mp (by omega)) (hnodup' hd ht1) (hbound' hd ht1) (hS' hd ht1) ct v m _
          (shamirReshareResidues_length _ _ _) e_sm hmod hv hsm hq

/-! ### 5. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

attribute [local fun_prop] ComputableInPolyTime.binary_factorial
  ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.binary_modInv'

/-- `shamirFHERefreshResidues` is computable in uniform polynomial time with unary `d, k, n` and
binary `q`, `rRefFlat`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_shamirFHERefreshResidues {α : Type} {enc : α ↪ List Bool}
    {d q k n : α → ℕ} {rRefFlat : α → List ℕ} {shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hr : ComputableInPolyTime rRefFlat enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirFHERefreshResidues (d x) (q x) (k x) (n x) (rRefFlat x) (shares x))
      enc encPolyVecResidues := by
  unfold shamirFHERefreshResidues
  realize_ppt

private theorem polyVec_size_bound {α : Type} {enc : α ↪ List Bool} {d q m : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hm : ComputableInPolyTime m enc encUnary) :
    PolyBounded (fun x => (enc x).length)
      (fun x => m x * (2 * (d x * (2 * (encNat (q x)).length + 1)) + 1)) := by
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa [encUnary_apply] using hd.polyBounded_length
  have hmB : PolyBounded (fun x => (enc x).length) m := by
    simpa [encUnary_apply] using hm.polyBounded_length
  growth_poly [hdB, hmB, hq.polyBounded_length]

/-- `shamirFHEEpochSharesResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `q`, `s`, `r0Flat`, and `deltas` (epoch count `deltas.length` is derived). -/
@[fun_prop]
theorem computableInPolyTime_shamirFHEEpochSharesResidues {α : Type} {enc : α ↪ List Bool}
    {d q k n : α → ℕ} {s r0Flat : α → List ℕ} {deltas : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr0 : ComputableInPolyTime r0Flat enc (encList encNat))
    (hδ : ComputableInPolyTime deltas enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirFHEEpochSharesResidues (d x) (q x) (k x) (n x) (s x) (r0Flat x) (deltas x))
      enc encPolyVecResidues := by
  have hsize := polyVec_size_bound hd hq hn
  let P := (ℕ × ℕ) × (ℕ × ℕ)
  let encP : P ↪ List Bool := encProd (encProd encUnary encNat) (encProd encUnary encUnary)
  have hpar : ComputableInPolyTime (fun x => ((d x, q x), (k x, n x))) enc encP := by
    realize_ppt
  have hstep : ComputableInPolyTime
      (fun p : (P × List (List ℕ)) × List ℕ =>
        shamirFHERefreshResidues p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2 p.1.2)
      (encProd (encProd encP encPolyVecResidues) (encList encNat)) encPolyVecResidues := by
    realize_ppt
  exact ComputableInPolyTime.foldlWith_inv (encP := encP) (encA := encList encNat)
    (encB := encPolyVecResidues)
    (step := fun p acc rRef => shamirFHERefreshResidues p.1.1 p.1.2 p.2.1 p.2.2 rRef acc)
    hpar hδ
    (by realize_ppt : ComputableInPolyTime
      (fun x => (List.range (n x)).map
        (shamirShareWord (d x) (q x) (k x) (padResidues (d x) (q x) (s x)) (r0Flat x)))
      enc encPolyVecResidues)
    hstep
    (fun x acc => acc.length = n x ∧ ∀ p ∈ acc, p.length = d x ∧ ∀ v ∈ p, v ≤ q x)
    (fun x => ⟨by simp, fun _ hp => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact shamirShareWord_len_le _ _ i⟩)
    (fun x acc rRef _ ⟨hlen, hbd⟩ =>
      ⟨by simp [shamirFHERefreshResidues, hlen], fun _ hp => by
        obtain ⟨⟨i, sh⟩, hish, rfl⟩ := List.mem_map.mp hp
        have hsh_bd : ∀ v ∈ padResidues (d x) (q x) sh, v ≤ q x := by
          have hmem := (List.of_mem_zip hish).2
          rcases List.mem_append.mp hmem with h1 | h2
          · intro v hv
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
            rcases Nat.eq_zero_or_pos (q x) with hqz | hqp
            · rw [hqz, Nat.mod_zero]
              by_cases hj : j < sh.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hqz ▸ (hbd sh h1).2 sh[j] (List.getElem_mem hj)
              · simp [List.getD_eq_getElem?_getD, not_lt.mp hj]
            · exact (Nat.mod_lt _ hqp).le
          · rw [List.eq_of_mem_replicate h2]
            intro v hv
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
            simp
        have ⟨hwl, hwb⟩ := shamirShareWord_len_le (d := d x) (q := q x) (k := k x)
          (List.replicate (d x) 0) rRef i
        exact ⟨by simp [addResidues, padResidues, hwl], addResidues_le_of_le hsh_bd hwb⟩⟩)
    hsize (fun _ _ hinv => polyVec_enc_le hinv)

/-- `shamirReshareResidues` is computable in uniform polynomial time with unary `d, n, k', n'` and
binary `q`, `coalition`, `rNewFlats`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_shamirReshareResidues {α : Type} {enc : α ↪ List Bool}
    {d q n k' n' : α → ℕ} {coalition : α → List ℕ}
    {rNewFlats shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk' : ComputableInPolyTime k' enc encUnary)
    (hn' : ComputableInPolyTime n' enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hr : ComputableInPolyTime rNewFlats enc encPolyVecResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirReshareResidues (d x) (q x) (n x) (k' x) (n' x)
        (coalition x) (rNewFlats x) (shares x))
      enc encPolyVecResidues := by
  have hinv := ComputableInPolyTime.binary_modInv'
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_factorial.comp hn) hq) hq
  have hwL := computableInPolyTime_lagrangeWeightCapped
    (hn.comp (ComputableInPolyTime.fst enc encNat))
    (hq.comp (ComputableInPolyTime.fst enc encNat))
    (hc.comp (ComputableInPolyTime.fst enc encNat))
    (ComputableInPolyTime.snd enc encNat)
  have hw : ComputableInPolyTime
      (fun p : α × ℕ => (BinaryGcd.modInv (Nat.factorial (n p.1) % q p.1) (q p.1) *
        (lagrangeIntList (n p.1) ((coalition p.1).map fun j => min j (n p.1))
          (min p.2 (n p.1)) % (q p.1 : ℤ)).toNat) % q p.1)
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (hinv.comp (ComputableInPolyTime.fst enc encNat)) hwL)
      (hq.comp (ComputableInPolyTime.fst enc encNat))
  have hterms := ComputableInPolyTime.mapWith
    (by
      have _ : ComputableInPolyTime (fun p : α × ℕ => min p.2 (n p.1))
          (encProd enc encNat) encUnary :=
        (ComputableInPolyTime.binary_min_unary' (hn.comp (ComputableInPolyTime.fst enc encNat))
          (ComputableInPolyTime.snd enc encNat)).of_enc_eq fun _ => by
            rw [Nat.min_comm]
            rfl
      realize_ppt : ComputableInPolyTime (fun p : α × ℕ =>
      let i' := min p.2 (n p.1)
      let w := (BinaryGcd.modInv (Nat.factorial (n p.1) % q p.1) (q p.1) *
        (lagrangeIntList (n p.1) ((coalition p.1).map fun j => min j (n p.1))
          i' % (q p.1 : ℤ)).toNat) % q p.1
      let ws := scaleResidues (q p.1) w (padResidues (d p.1) (q p.1) ((shares p.1).getD i' []))
      (List.range (n' p.1)).map fun j =>
        shamirShareWord (d p.1) (q p.1) (k' p.1) ws ((rNewFlats p.1).getD i' []) j)
      (encProd enc encNat) encPolyVecResidues)
    (ComputableInPolyTime.id' (encIn := enc)) hc
  have hsize := polyVec_size_bound hd hq hn'
  exact ComputableInPolyTime.foldlWith_inv (encP := encNat) (encA := encPolyVecResidues)
    (encB := encPolyVecResidues)
    (step := fun q acc t => (acc.zip t).map fun p => addResidues q p.1 p.2) hq hterms
    (by realize_ppt) (by realize_ppt)
    (fun x acc => acc.length = n' x ∧ ∀ p ∈ acc, p.length = d x ∧ ∀ v ∈ p, v ≤ q x)
    (fun _ => ⟨by simp, fun _ hp => by
      rw [List.eq_of_mem_replicate hp]
      exact ⟨by simp, fun _ hv => by simp [List.eq_of_mem_replicate hv]⟩⟩)
    (fun x acc t ht ⟨hlen, hbd⟩ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      refine ⟨by simp [hlen], fun _ hp => ?_⟩
      obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip huw).2
      exact ⟨by simp [addResidues, (hbd u (List.of_mem_zip huw).1).1,
        (shamirShareWord_len_le _ _ j).1],
        addResidues_le_of_le (hbd u (List.of_mem_zip huw).1).2 (shamirShareWord_len_le _ _ j).2⟩)
    hsize (fun _ _ hinv => polyVec_enc_le hinv)

/-- `shamirBfvEpochDecryptResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `t`, `q`, `coalition`, `ct`, `s`, `r0Flat`, `deltas`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvEpochDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {s r0Flat : α → List ℕ} {deltas : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr0 : ComputableInPolyTime r0Flat enc (encList encNat))
    (hδ : ComputableInPolyTime deltas enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBfvEpochDecryptResidues (d x) (t x) (q x) (k x) (n x) (coalition x)
        (ct x) (s x) (r0Flat x) (deltas x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirBfvEpochDecryptResidues
  realize_ppt

/-- `shamirBgvEpochDecryptResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `t`, `q`, `coalition`, `ct`, `s`, `r0Flat`, `deltas`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBgvEpochDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {s r0Flat : α → List ℕ} {deltas : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr0 : ComputableInPolyTime r0Flat enc (encList encNat))
    (hδ : ComputableInPolyTime deltas enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBgvEpochDecryptResidues (d x) (t x) (q x) (k x) (n x) (coalition x)
        (ct x) (s x) (r0Flat x) (deltas x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirBgvEpochDecryptResidues
  realize_ppt

/-- `shamirBfvReshareDecryptResidues` is computable in uniform polynomial time with unary
`d, k, n, k', n'` and binary `t`, `q`, `coalition`, `coalition'`, `ct`, `s`, `r0Flat`,
`rNewFlats`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvReshareDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n k' n' : α → ℕ} {coalition coalition' : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {s r0Flat : α → List ℕ} {rNewFlats : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hk' : ComputableInPolyTime k' enc encUnary)
    (hn' : ComputableInPolyTime n' enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hc' : ComputableInPolyTime coalition' enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr0 : ComputableInPolyTime r0Flat enc (encList encNat))
    (hrNew : ComputableInPolyTime rNewFlats enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBfvReshareDecryptResidues (d x) (t x) (q x) (k x) (n x) (k' x) (n' x)
        (coalition x) (coalition' x) (ct x) (s x) (r0Flat x) (rNewFlats x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirBfvReshareDecryptResidues
  realize_ppt

/-- `shamirBgvReshareDecryptResidues` is computable in uniform polynomial time with unary
`d, k, n, k', n'` and binary `t`, `q`, `coalition`, `coalition'`, `ct`, `s`, `r0Flat`,
`rNewFlats`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBgvReshareDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n k' n' : α → ℕ} {coalition coalition' : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {s r0Flat : α → List ℕ} {rNewFlats : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hk' : ComputableInPolyTime k' enc encUnary)
    (hn' : ComputableInPolyTime n' enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hc' : ComputableInPolyTime coalition' enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr0 : ComputableInPolyTime r0Flat enc (encList encNat))
    (hrNew : ComputableInPolyTime rNewFlats enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBgvReshareDecryptResidues (d x) (t x) (q x) (k x) (n x) (k' x) (n' x)
        (coalition x) (coalition' x) (ct x) (s x) (r0Flat x) (rNewFlats x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirBgvReshareDecryptResidues
  realize_ppt

/-! ### 6. Concrete Active, Boundary, and Separation Witnesses -/

private theorem ne_of_getD0 {l r : List ℕ} (h : l.getD 0 0 ≠ r.getD 0 0) : l ≠ r :=
  fun heq => h (congrArg (fun x => x.getD 0 0) heq)

private theorem ne_of_head_getD0 {l r : List (List ℕ)}
    (h : (l.getD 0 []).getD 0 0 ≠ (r.getD 0 []).getD 0 0) : l ≠ r :=
  fun heq => h (congrArg (fun x => (x.getD 0 []).getD 0 0) heq)

-- Shared witness fixture for proactive refresh (`E = 2, q = 17, n = 3, k = 1, d = 2`) and
-- dynamic-committee reshare (`(k = 1, n = 3) → (k' = 2, n' = 4), q = 17`).
private def wS17 : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![2, 5]
private def wR0 : List ℕ := [3, 4]
private def wSh0L : List (List ℕ) := [[5, 9], [8, 13], [11, 0]]
private def wDeltas : List (List ℕ) := [[2, 1], [5, 3]]
private def wRNew : Fin 3 → List ℕ := ![[1, 2, 3, 4], [2, 0, 1, 3], [0, 3, 2, 1]]

-- Active `E = 2` proactive refresh and `(k=1, n=3) → (k'=2, n'=4)` reshare witnesses (`q = 17`).
private example :
    let refLit := shamirFHERefreshResidues 2 17 1 3 wDeltas[0] wSh0L
    let epLit := shamirFHEEpochSharesResidues 2 17 1 3 (polyResidues wS17.coeffs) wR0 wDeltas
    let rsLit := shamirReshareResidues 2 17 3 2 4 [0, 2] (List.ofFn wRNew) wSh0L
    refLit = [[7, 10], [12, 15], [0, 3]] ∧
    epLit = [[12, 13], [5, 4], [15, 12]] ∧
    rsLit = [[8, 15], [7, 1], [16, 14], [1, 3]] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let sh0 : Fin 3 → Negacyclic (ZMod 17) 2 :=
      shamirShare (k := 1) (n := 3) (by decide) (by decide)
        (decodeShamirRand 2 17 1 wR0 (n := 3) (by decide) (by decide)) wS17
    List.ofFn (fun i => polyResidues (shamirFHERefresh (k := 1) (n := 3) (by decide) (by decide)
      (decodeShamirRand 2 17 1 wDeltas[0] (n := 3) (by decide) (by decide)) sh0 i).coeffs) =
        [[7, 10], [12, 15], [0, 3]] ∧
    List.ofFn (fun i => polyResidues (shamirFHEEpochShares (k := 1) (n := 3) (by decide) (by decide)
      (decodeShamirRand 2 17 1 wR0 (n := 3) (by decide) (by decide))
      (fun u : Fin wDeltas.length => decodeShamirRand 2 17 1 (wDeltas.getD u.val [])
        (n := 3) (by decide) (by decide)) wS17 (Fin.last wDeltas.length) i).coeffs) =
        [[12, 13], [5, 4], [15, 12]] ∧
    List.ofFn (fun j => polyResidues (shamirReshare (n := 3) (k' := 2) (n' := 4)
      (by decide) (by decide) {0, 2}
      (fun i => decodeShamirRand 2 17 2 (wRNew i) (n := 4) (by decide) (by decide)) sh0 j).coeffs) =
        [[8, 15], [7, 1], [16, 14], [1, 3]] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro sh0
  have hsh0 : List.ofFn (fun i => polyResidues (sh0 i).coeffs) = wSh0L :=
    (initShares_eq (d := 2) (q := 17) (k := 1) (n := 3) (by decide) (by decide) wS17 wR0).symm.trans
      (by decide +kernel)
  refine ⟨?_, ?_, ?_⟩
  · rw [← shamirFHERefreshResidues_eq (k := 1) (n := 3) (by decide) (by decide) wDeltas[0] sh0,
      hsh0]
    decide +kernel
  · rw [← shamirFHEEpochSharesResidues_eq (k := 1) (n := 3) (by decide) (by decide)
      wS17 wR0 wDeltas]
    decide +kernel
  · rw [← shamirReshareResidues_eq (coalition := [0, 2]) (S := {0, 2}) (k' := 2) (n' := 4)
      (by decide) (by decide) (fun _ _ => by decide) (fun _ _ => by decide)
      (fun _ i => by fin_cases i <;> decide) wRNew sh0, hsh0]
    decide +kernel

-- Active end-to-end exact plaintext recovery for proactive multi-epoch BFV/BGV (`E = 2`,
-- `n = 3, k = 1, S = {0, 2}, d = 2, t = 5, q = 4621`, nonzero `e_sm`) recovering `m = [1, 3]`.
private example :
    haveI : Fact (Nat.Prime 4621) := ⟨by norm_num⟩
    let s : Negacyclic (ZMod 4621) 2 := Negacyclic.ofCoeffs ![2, 5]
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 3]
    let a : Negacyclic (ZMod 4621) 2 := Negacyclic.ofCoeffs ![7, 11]
    let bBfv := a * s + castPoly ((BFV.delta 4621 5 : ℤ) • BFV.plainLift m)
    let ctBfv : Ciphertext 2 4621 := ⟨a, bBfv⟩
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -2]
    let ctBgv : Ciphertext 2 4621 := ⟨a, a * s + castPoly v⟩
    let e1 : Fin 3 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], 0, 0]
    let eL : List (List ℤ) := List.ofFn fun i => List.ofFn (e1 i).coeffs
    shamirBfvEpochDecryptResidues 2 5 4621 1 3 [0, 2] (ctResidues ctBfv)
        (polyResidues s.coeffs) wR0 wDeltas eL = [1, 3] ∧
    shamirBgvEpochDecryptResidues 2 5 4621 1 3 [0, 2] (ctResidues ctBgv)
        (polyResidues s.coeffs) wR0 wDeltas eL = [1, 3] := by
  let : Fact (Nat.Prime 4621) := ⟨by norm_num⟩
  intro s m a bBfv ctBfv v ctBgv e1 eL
  have h1 := shamirBfvEpochDecryptResidues_correct (d := 2) (t := 5) (q := 4621)
    (k := 1) (n := 3) (B_e := 0) (B_sm := 1) (coalition := [0, 2]) (S := {0, 2})
    (by decide) (by decide)
    (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ i => by fin_cases i <;> decide) ctBfv s m 0 wR0 wDeltas e1
    (by simp [ctBfv, bBfv, Ciphertext.phase]) (fun _ => by simp)
    (fun i _ j => by fin_cases i <;> fin_cases j <;> decide) (by decide)
  have h2 := shamirBgvEpochDecryptResidues_correct (d := 2) (t := 5) (q := 4621)
    (k := 1) (n := 3) (B_v := 2) (B_sm := 1) (coalition := [0, 2]) (S := {0, 2})
    (by decide) (by decide)
    (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ i => by fin_cases i <;> decide) ctBgv s v m wR0 wDeltas e1
    (by simp [ctBgv, Ciphertext.phase]) (by
      ext j
      fin_cases j <;> decide)
    (fun j => by fin_cases j <;> decide)
    (fun i _ j => by fin_cases i <;> fin_cases j <;> decide) (by decide)
  exact ⟨h1.trans (by decide +kernel), h2.trans (by decide +kernel)⟩

-- Active end-to-end exact plaintext recovery for dynamic-committee `(k=1, n=3) → (k'=2, n'=4)`
-- BFV/BGV re-sharing (`S = {0, 2}, S' = {0, 1, 3}, d = 2, t = 5, q = 21911`, nonzero `e_sm`).
private example :
    haveI : Fact (Nat.Prime 21911) := ⟨by norm_num⟩
    let s : Negacyclic (ZMod 21911) 2 := Negacyclic.ofCoeffs ![2, 5]
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 3]
    let a : Negacyclic (ZMod 21911) 2 := Negacyclic.ofCoeffs ![7, 11]
    let bBfv := a * s + castPoly ((BFV.delta 21911 5 : ℤ) • BFV.plainLift m)
    let ctBfv : Ciphertext 2 21911 := ⟨a, bBfv⟩
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -2]
    let ctBgv : Ciphertext 2 21911 := ⟨a, a * s + castPoly v⟩
    let e1 : Fin 4 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], 0, 0, 0]
    let eL : List (List ℤ) := List.ofFn fun i => List.ofFn (e1 i).coeffs
    shamirBfvReshareDecryptResidues 2 5 21911 1 3 2 4 [0, 2] [0, 1, 3] (ctResidues ctBfv)
        (polyResidues s.coeffs) wR0 (List.ofFn wRNew) eL = [1, 3] ∧
    shamirBgvReshareDecryptResidues 2 5 21911 1 3 2 4 [0, 2] [0, 1, 3] (ctResidues ctBgv)
        (polyResidues s.coeffs) wR0 (List.ofFn wRNew) eL = [1, 3] := by
  let : Fact (Nat.Prime 21911) := ⟨by norm_num⟩
  intro s m a bBfv ctBfv v ctBgv e1 eL
  have h1 := shamirBfvReshareDecryptResidues_correct (d := 2) (t := 5) (q := 21911)
    (k := 1) (n := 3) (k' := 2) (n' := 4) (B_e := 0) (B_sm := 1)
    (coalition := [0, 2]) (coalition' := [0, 1, 3]) (S := {0, 2}) (S' := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide)
    ctBfv s m 0 wR0 wRNew e1 (by simp [ctBfv, bBfv, Ciphertext.phase]) (fun _ => by simp)
    (fun i _ j => by fin_cases i <;> fin_cases j <;> decide) (by decide)
  have h2 := shamirBgvReshareDecryptResidues_correct (d := 2) (t := 5) (q := 21911)
    (k := 1) (n := 3) (k' := 2) (n' := 4) (B_v := 2) (B_sm := 1)
    (coalition := [0, 2]) (coalition' := [0, 1, 3]) (S := {0, 2}) (S' := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide)
    ctBgv s v m wR0 wRNew e1 (by simp [ctBgv, Ciphertext.phase])
    (by
      ext j
      fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
    (fun i _ j => by fin_cases i <;> fin_cases j <;> decide) (by decide)
  exact ⟨h1.trans (by decide +kernel), h2.trans (by decide +kernel)⟩

-- Boundary witnesses linked via `shamirReshareResidues_eq_zero` and `*_eq` (`d = 0`, `q = 0`,
-- `q = 1`, `k' = 0`, out-of-bounds `shares`/`rNewFlats`, `deltas = []`, `coalition = []`,
-- `n' = 0`, `q = n = 3`, `t = 0` BFV, `t = 1` BGV, and `S' = ∅` with malformed old coalition
-- `[0, 0, 99]`).
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    shamirReshareResidues 0 17 3 2 4 [0, 2] (List.ofFn wRNew) wSh0L = [[], [], [], []] ∧
    shamirReshareResidues 2 0 3 1 2 [0] [[2, 1]] [[1, 0]] = [[0, 0], [0, 0]] ∧
    shamirReshareResidues 2 1 3 1 2 [0] [[2, 1]] [[1, 0]] = [[0, 0], [0, 0]] ∧
    shamirReshareResidues 2 17 3 0 2 [0] [[2, 1]] [] = [[0, 0], [0, 0]] ∧
    shamirReshareResidues 2 17 3 1 2 [99] [[2, 1]] [[1, 0]] = [[0, 0], [0, 0]] ∧
    shamirReshareResidues 2 17 3 2 4 [] (List.ofFn wRNew) [[1, 0], [2, 0], [3, 0]] =
      List.replicate 4 [0, 0] ∧
    shamirReshareResidues 2 17 3 0 0 [0, 2] (List.ofFn wRNew) [[1, 0], [2, 0], [3, 0]] = [] ∧
    shamirReshareResidues 2 3 3 1 2 [0, 2] (List.ofFn wRNew) [[1, 0], [0, 1], [1, 2]] =
      [[1, 2], [2, 1]] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨shamirReshareResidues_eq_zero (Or.inr (Or.inl rfl)),
    shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inl (by decide)))),
    shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inl (by decide)))),
    shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inr fun _ hi => by simp_all))),
    shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inr fun _ hi => by simp_all))),
    shamirReshareResidues_eq_zero (Or.inr (Or.inr (Or.inr fun _ hi => by simp at hi))),
    shamirReshareResidues_eq_zero (Or.inl rfl), ?_⟩
  let sh3 : Fin 3 → Negacyclic (ZMod 3) 2 :=
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 2]]
  have hsh3 : List.ofFn (fun i => polyResidues (sh3 i).coeffs) = [[1, 0], [0, 1], [1, 2]] := by
    decide +kernel
  have hval : shamirReshareResidues 2 3 3 1 2 [0, 2] (List.ofFn wRNew) [[1, 0], [0, 1], [1, 2]] =
      [[1, 2], [2, 1]] := by decide +kernel
  have _ := hsh3 ▸ shamirReshareResidues_eq (d := 2) (q := 3) (n := 3) (k' := 1) (n' := 2)
    (coalition := [0, 2]) (S := {0, 2}) (by decide) (by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ i => by fin_cases i <;> decide) wRNew sh3
  exact hval

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    shamirFHERefreshResidues 0 17 1 3 wDeltas[0] [[], [], []] = [[], [], []] ∧
    shamirFHEEpochSharesResidues 2 17 1 3 (polyResidues wS17.coeffs) wR0 [] = wSh0L ∧
    shamirBfvEpochDecryptResidues 0 5 17 1 3 [0, 2] ([], [])
        (polyResidues (0 : Negacyclic (ZMod 17) 0).coeffs) wR0 wDeltas [[], [], []] = [] ∧
    shamirBfvEpochDecryptResidues 2 0 17 1 3 [99] ([1, 0], [2, 0])
        (polyResidues wS17.coeffs) wR0 wDeltas [[], [], []] = [0, 0] ∧
    shamirBgvReshareDecryptResidues 2 1 17 1 3 2 4 [99] [99] ([1, 0], [2, 0])
        (polyResidues wS17.coeffs) wR0 (List.ofFn wRNew) [[], [], [], []] = [0, 0] ∧
    shamirBfvReshareDecryptResidues 2 5 17 1 3 2 4 [0, 0, 99] [99] ([1, 0], [2, 0])
        (polyResidues wS17.coeffs) wR0 (List.ofFn wRNew) [[], [], [], []] = [4, 0] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨by decide +kernel, by decide +kernel,
    shamirBfvDecryptResidues_eq_zero (Or.inl rfl),
    shamirBfvDecryptResidues_eq_zero (Or.inr (Or.inr (by decide))),
    shamirBgvDecryptResidues_eq_zero (Or.inr (Or.inr rfl)), ?_⟩
  let ct : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![2, 0]⟩
  have hct : ctResidues ct = ([1, 0], [2, 0]) := by decide +kernel
  have he : shamirBfvReshareDecryptResidues 2 5 17 1 3 2 4 [0, 0, 99] [99] (ctResidues ct)
      (polyResidues wS17.coeffs) wR0 (List.ofFn wRNew)
      (List.ofFn fun (_ : Fin 4) => List.ofFn (0 : Negacyclic ℤ 2).coeffs) =
      polyResidues (shamirBfvDecrypt 5 (by decide : Nat.Coprime (Nat.factorial 4) 5) ∅ ct
        (fun j => shamirPartial 4 1 ct
          (shamirReshare (n := 3) (k' := 2) (n' := 4) (by decide) (by decide) ∅
            (fun i => decodeShamirRand 2 17 2 (wRNew i) (n := 4) (by decide) (by decide))
            (shamirShare (k := 1) (n := 3) (by decide) (by decide)
              (decodeShamirRand 2 17 1 wR0 (n := 3) (by decide) (by decide)) wS17) j) 0)).coeffs :=
    shamirBfvReshareDecryptResidues_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ h => absurd h Finset.not_nonempty_empty)
      (fun _ _ h => absurd h Finset.not_nonempty_empty)
      (fun _ _ h => absurd h Finset.not_nonempty_empty)
      (fun _ _ h => absurd h Finset.not_nonempty_empty)
      (fun _ _ h => absurd h Finset.not_nonempty_empty)
      (fun _ _ i => by fin_cases i <;> decide) ct wS17 wR0 wRNew (fun _ => 0)
  have hs17 : polyResidues wS17.coeffs = [2, 5] := by decide +kernel
  rw [hct, hs17] at he
  rw [hs17]
  refine he.trans ?_
  have hdec : (shamirBfvDecrypt 5 (by decide : Nat.Coprime (Nat.factorial 4) 5) ∅ ct
      (fun j => shamirPartial 4 1 ct
        (shamirReshare (n := 3) (k' := 2) (n' := 4) (by decide) (by decide) ∅
          (fun i => decodeShamirRand 2 17 2 (wRNew i) (n := 4) (by decide) (by decide))
          (shamirShare (k := 1) (n := 3) (by decide) (by decide)
            (decodeShamirRand 2 17 1 wR0 (n := 3) (by decide) (by decide)) wS17) j) 0)) =
      Negacyclic.ofCoeffs ![4, 0] := by
    ext j
    fin_cases j
    · simp only [shamirBfvDecrypt, shamirCombine, combine, Ciphertext.phase, Finset.sum_empty,
        sub_zero, BFV.decrypt, ct, ZMod.modulusSwitch, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, zero_mul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (((Nat.factorial 4 ^ 2 : ℕ) : ZMod 17) * 2) = (13 : ZMod 17) by decide,
        show (13 : ZMod 17).valMinAbs = -4 by decide,
        show (round (((5 : ℕ) : ℚ) / ((17 : ℕ) : ℚ) * ((-4 : ℤ) : ℚ)) : ℤ) = -1 by norm_num,
        show ((ZMod.unitOfCoprime (Nat.factorial 4 ^ 2)
          (Nat.Coprime.pow_left 2 (by decide : Nat.Coprime (Nat.factorial 4) 5)))⁻¹ :
          (ZMod 5)ˣ) = 1 from inv_eq_one.mpr (Units.ext (by decide))]
      decide
    · simp [shamirBfvDecrypt, shamirCombine, combine, Ciphertext.phase, BFV.decrypt, ct,
        ZMod.modulusSwitch]
  rw [hdec]
  decide +kernel

-- Isolated `≠` input-sensitivity and coalition-guard separations (`deltas`, `r0Flat`, `rNewFlats`,
-- `coalition`, `coalition'`, `s`, `ct`, `e_sm`, `hnodup`, `hbound`, `hS`).
private example :
    shamirFHEEpochSharesResidues 2 17 1 3 [2, 5] wR0 wDeltas ≠
      shamirFHEEpochSharesResidues 2 17 1 3 [2, 5] wR0 [] ∧
    shamirFHEEpochSharesResidues 2 17 1 3 [2, 5] wR0 wDeltas ≠
      shamirFHEEpochSharesResidues 2 17 1 3 [2, 5] [0, 0] wDeltas ∧
    shamirReshareResidues 2 17 3 2 4 [0, 2] (List.ofFn wRNew) wSh0L ≠
      shamirReshareResidues 2 17 3 2 4 [0, 2] [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] wSh0L ∧
    shamirReshareResidues 2 17 3 2 4 [0, 2] (List.ofFn wRNew) wSh0L ≠
      shamirReshareResidues 2 17 3 2 4 [0, 1] (List.ofFn wRNew) wSh0L ∧
    shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[0, 0], [1, 0], [0, 0]] ≠
      shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 1] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[0, 0], [1, 0], [0, 0]] ∧
    shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[0, 0], [0, 0], [0, 0]] ≠
      shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [3, 5] wR0 wDeltas [[0, 0], [0, 0], [0, 0]] ∧
    shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[0, 0], [0, 0], [0, 0]] ≠
      shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [4, 1])
        [2, 5] wR0 wDeltas [[0, 0], [0, 0], [0, 0]] ∧
    shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[0, 0], [0, 0], [0, 0]] ≠
      shamirBgvEpochDecryptResidues 2 5 17 1 3 [0, 2] ([1, 0], [3, 1])
        [2, 5] wR0 wDeltas [[1, 0], [0, 0], [0, 0]] ∧
    shamirBgvReshareDecryptResidues 2 5 17 1 3 2 4 [0, 2] [0, 1, 3] ([1, 0], [3, 1])
        [2, 5] wR0 (List.ofFn wRNew) [[0, 0], [0, 0], [1, 0], [0, 0]] ≠
      shamirBgvReshareDecryptResidues 2 5 17 1 3 2 4 [0, 2] [0, 2, 3] ([1, 0], [3, 1])
        [2, 5] wR0 (List.ofFn wRNew) [[0, 0], [0, 0], [1, 0], [0, 0]] :=
  ⟨ne_of_head_getD0 (by decide +kernel), ne_of_head_getD0 (by decide +kernel),
   ne_of_head_getD0 (by decide +kernel), ne_of_head_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel)⟩

private example : -- Isolated `hnodup`, `hbound`, `hS` separations on `shamirReshareResidues_eq`
    let rhs := shamirReshareResidues 2 17 3 2 4 [0, 2] (List.ofFn wRNew) wSh0L
    shamirReshareResidues 2 17 3 2 4 [0, 0, 2] (List.ofFn wRNew) wSh0L ≠ rhs ∧
    shamirReshareResidues 2 17 3 2 4 [0, 2, 3] (List.ofFn wRNew) wSh0L ≠ rhs ∧
    shamirReshareResidues 2 17 3 2 4 [0, 1, 2] (List.ofFn wRNew) wSh0L ≠ rhs :=
  ⟨ne_of_head_getD0 (by decide +kernel), ne_of_head_getD0 (by decide +kernel),
   ne_of_head_getD0 (by decide +kernel)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
