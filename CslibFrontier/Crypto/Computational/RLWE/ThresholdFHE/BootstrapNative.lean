/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirBootstrap
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for One-Round Threshold RLWE Bootstrapping

Full-input uniform polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the additive `n`-of-`n` and
Shamir `(k + 1)`-of-`n` one-round collective bootstrapping (modulus refresh `q → Q`) operations in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBootstrap.lean`, reusing
`ThresholdFHE.refreshShare1Residues`, `ThresholdFHE.bfvRefreshShare1Residues`,
`ThresholdFHE.partialScaledResidues`, `ThresholdFHE.combineResidues`,
`ThresholdFHE.shamirPartialResidues`, `ThresholdFHE.shamirCombineResidues`,
`ThresholdRSA.lagrangeIntList`, `BFV.bfvDecryptResidues`, `BGV.bgvDecryptResidues`,
`BinaryGcd.modInv`, `BSGS/Native.encIntPolyList`, `addResidues`, `subResidues`, `scaleResidues`,
`padResidues`, and `valMinAbsResidue` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Shamir1979], [Shoup2000Threshold]):

1. **Additive `n`-of-`n` refresh (`refreshShare0Residues`, `refreshCombineResidues`,
   `bfvRefreshShare0Residues`, `bfvRefreshCombineResidues`)**: masks `partialScaledResidues` by
   signed integer polynomials `u_i` or `BFV.delta q t • plainLift u_i`, combines mod-`q` shares
   via `valMinAbsResidue` or `BFV.bfvDecryptResidues`, and folds mod-`Q` shares.
2. **Shamir `(k + 1)`-of-`n` refresh (`shamirRefreshShare0Residues`, `shamirRefreshShare1Residues`,
   `shamirRefreshCombineResidues`, `shamirBfvRefreshShare0Residues`,
   `shamirBfvRefreshShare1Residues`, `shamirBfvRefreshCombineResidues`)**: scales party secret
   shares by `n! % q` / `n! % Q`, caps binary coalition lookups and `lagrangeIntList` arguments with
   `min · n`, and delegates directly to `refreshShare0Residues`, `refreshShare1Residues`,
   `bfvRefreshShare1Residues`, `shamirCombineResidues`, and `BFV.bfvDecryptResidues`.
3. **End-to-end refresh-and-decrypt pipelines (`additiveRefreshDecryptResidues`,
   `additiveBfvRefreshDecryptResidues`, `shamirRefreshDecryptResidues`,
   `shamirBfvRefreshDecryptResidues`)**: zip per-party shares linearly using `List.zip`, execute
   one-round refresh `q → Q`, decrypt modulo `t` via `BGV.bgvDecryptResidues` or
   `BFV.bfvDecryptResidues`, and invert `(n!)^2` modulo `t` in the Shamir pipelines (using `1` when
   `t = 0`, where `Nat.Coprime (n!) 0` forces `n! = 1`).

## Scope

Reuses `encCtResidues`, `encPolyVecResidues`, `encIntPolyList`, `encList encNat`,
`encList encIntBin`, and `encUnary` directly, adding `RefreshShares` / `encRefreshShares` and
`BfvRefreshShares` / `encBfvRefreshShares` for the five-field per-party share bundles. Only ring
degree `d` uses unary `encUnary` in the additive definitions, and only `d` and party count `n` use
unary `encUnary` in the Shamir definitions. Moduli `t, q, Q`, scale `η`, coalition indices (via
`min i n`), keys, masks, smudging errors, and ciphertexts remain binary. All definitions are
computable. Sufficient agreement guards:

* `refreshShare0Residues_eq`, `bfvRefreshShare0Residues_eq`, `shamirRefreshShare0Residues_eq`,
  `shamirBfvRefreshShare0Residues_eq`: `d ≠ 0 → 0 < q`.
* `shamirRefreshShare1Residues_eq`, `shamirBfvRefreshShare1Residues_eq`: `d ≠ 0 → 0 < Q`.
* `refreshCombineResidues_eq`: `d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q`,
  `d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`.
* `bfvRefreshCombineResidues_eq`: `d ≠ 0 → 1 < n → 0 < Q` (all `t, q`).
* `shamirRefreshCombineResidues_eq`: `d ≠ 0 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q`,
  `d ≠ 0 → (1 < S.card ∨ (S.card = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`, coalition guards `d ≠ 0 → Q ≠ 1`
  (`S.Nonempty` on `hnodup`/`hbound`).
* `shamirBfvRefreshCombineResidues_eq`: `d ≠ 0 → 1 < S.card → 0 < Q` (all `t, q`), coalition guards
  `d ≠ 0 → Q ≠ 1` (`S.Nonempty` on `hnodup`/`hbound`).
* `additiveRefreshDecryptResidues_eq`: `d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q`,
  `d ≠ 0 → t ≠ 1 → 0 < Q`. `additiveBfvRefreshDecryptResidues_eq`: no modulus guards.
* `shamirRefreshDecryptResidues_eq`: `Nat.Coprime (n!) t`, `d ≠ 0 → t ≠ 1 → 0 < Q`,
  `d ≠ 0 → t ≠ 1 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q`, coalition guards `d ≠ 0 → t ≠ 1 → 1 < Q`
  (`S.Nonempty` on `hnodup`/`hbound`).
* `shamirBfvRefreshDecryptResidues_eq`: `Nat.Coprime (n!) t`, coalition guards
  `d ≠ 0 → 1 < t → 1 < Q` (`S.Nonempty` on `hnodup`/`hbound`, no modulus guards).

Noise bounds, `PMF` smudging simulation, and computational RLWE assumptions belong to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBootstrap.lean`. Registered under
`threshold-bootstrap-native` in the results registry.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.RefreshShares`, `Cslib.Crypto.RLWE.ThresholdFHE.encRefreshShares`,
  `Cslib.Crypto.RLWE.ThresholdFHE.BfvRefreshShares`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encBfvRefreshShares`: binary-encoded five-field party-share
  bundles for integer-masked and plaintext-masked refresh pipelines.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshCombineResidues`: additive one-round refresh ops.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshCombineResidues`: Shamir one-round refresh ops.
* `Cslib.Crypto.RLWE.ThresholdFHE.additiveRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBfvRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshDecryptResidues`: refresh-and-decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare1Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare1Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveRefreshDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBfvRefreshDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshDecryptResidues_eq`: semantic agreement theorems.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_refreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_refreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_bfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_bfvRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirRefreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvRefreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_additiveRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_additiveBfvRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirRefreshDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvRefreshDecryptResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT 2012,
  LNCS 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology –
  CRYPTO 2018, LNCS 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], Advances in Cryptology –
  EUROCRYPT 2000, LNCS 1807, pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.ThresholdRSA Turing.MultiTapeTM

/-! ### 1. Party-Share Input Bundles and Native Refresh Definitions -/

/-- Binary-encoded per-party secret shares, integer masks, and smudging errors for `η`-scaled
one-round collective bootstrapping pipelines. -/
@[ext] structure RefreshShares where
  /-- Source-modulus secret-key shares `s_i` modulo `q`. -/
  sShares : List (List ℕ)
  /-- Target-modulus secret-key shares `s'_i` modulo `Q`. -/
  sPrimeShares : List (List ℕ)
  /-- Signed integer masking polynomials `u_i`. -/
  u : List (List ℤ)
  /-- Signed mod-`q` smudging error polynomials `e₀_i`. -/
  e0 : List (List ℤ)
  /-- Signed mod-`Q` smudging error polynomials `e₁_i`. -/
  e1 : List (List ℤ)
  deriving DecidableEq

/-- Binary encoding of `RefreshShares` via `enc_structure`. -/
enc_structure encRefreshShares : RefreshShares where
  sShares : encPolyVecResidues, sPrimeShares : encPolyVecResidues,
  u : encIntPolyList, e0 : encIntPolyList, e1 : encIntPolyList

/-- Binary-encoded per-party secret shares, plaintext masks modulo `t`, and smudging errors for BFV
one-round collective bootstrapping pipelines. -/
@[ext] structure BfvRefreshShares where
  /-- Source-modulus secret-key shares `s_i` modulo `q`. -/
  sShares : List (List ℕ)
  /-- Target-modulus secret-key shares `s'_i` modulo `Q`. -/
  sPrimeShares : List (List ℕ)
  /-- Plaintext masking polynomials `u_i` modulo `t`. -/
  u : List (List ℕ)
  /-- Signed mod-`q` smudging error polynomials `e₀_i`. -/
  e0 : List (List ℤ)
  /-- Signed mod-`Q` smudging error polynomials `e₁_i`. -/
  e1 : List (List ℤ)
  deriving DecidableEq

/-- Binary encoding of `BfvRefreshShares` via `enc_structure`. -/
enc_structure encBfvRefreshShares : BfvRefreshShares where
  sShares : encPolyVecResidues, sPrimeShares : encPolyVecResidues,
  u : encPolyVecResidues, e0 : encIntPolyList, e1 : encIntPolyList

/-- Native residue-list realization of `refreshShare0`, subtracting signed integer mask `u_i`
modulo `q` from `partialScaledResidues d q η ct s_i e₀_i`. -/
@[expose] def refreshShare0Residues (d q η : ℕ) (ct : List ℕ × List ℕ) (s_i : List ℕ)
    (u_i e₀_i : List ℤ) : List ℕ :=
  let uRes := u_i.map (fun c => (c % (q : ℤ)).toNat) ++ List.replicate (d - u_i.length) 0
  subResidues q (partialScaledResidues d q (η : ℤ) ct s_i e₀_i) uRes

/-- Native residue-list realization of `refreshCombine`, center-lifting `combineResidues` from `q`
via `valMinAbsResidue` and adding the folded mod-`Q` shares. -/
@[expose] def refreshCombineResidues (d q Q : ℕ) (ct : List ℕ × List ℕ) (a' : List ℕ)
    (h₀ h₁ : List (List ℕ)) : List ℕ × List ℕ :=
  let lifted := (combineResidues d q ct h₀).map fun r => (valMinAbsResidue q r % (Q : ℤ)).toNat
  (padResidues d Q a', addResidues Q lifted (h₁.foldl (addResidues Q) (List.replicate d 0)))

/-- Native residue-list realization of `bfvRefreshShare0`, scaling `u_i mod t` by `q / t` and
delegating to `refreshShare0Residues d q 1`. -/
@[expose] def bfvRefreshShare0Residues (d t q : ℕ) (ct : List ℕ × List ℕ) (s_i u_i : List ℕ)
    (e₀_i : List ℤ) : List ℕ :=
  refreshShare0Residues d q 1 ct s_i (u_i.map fun r => ((q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)) e₀_i

/-- Native residue-list realization of `bfvRefreshCombine`, decrypting the mod-`q` combination via
`bfvDecryptResidues`, re-encoding by `Q / t`, and adding the folded mod-`Q` shares. -/
@[expose] def bfvRefreshCombineResidues (d t q Q : ℕ) (ct : List ℕ × List ℕ) (a' : List ℕ)
    (h₀ h₁ : List (List ℕ)) : List ℕ × List ℕ :=
  let mRes := (bfvDecryptResidues d t q ct h₀).map fun r => ((Q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
  let mQ := mRes.map (fun c => (c % (Q : ℤ)).toNat) ++ List.replicate (d - mRes.length) 0
  (padResidues d Q a', addResidues Q mQ (h₁.foldl (addResidues Q) (List.replicate d 0)))

/-- Native residue-list realization of `shamirRefreshShare0`, scaling `s_i` by `n! % q` and
delegating to `refreshShare0Residues`. -/
@[expose] def shamirRefreshShare0Residues (d q n η : ℕ) (ct : List ℕ × List ℕ) (s_i : List ℕ)
    (u_i e₀_i : List ℤ) : List ℕ :=
  refreshShare0Residues d q η ct (scaleResidues q (Nat.factorial n % q) s_i) u_i e₀_i

/-- Native residue-list realization of `shamirRefreshShare1`, scaling `s'_i` by `n! % Q` and
delegating to `refreshShare1Residues`. -/
@[expose] def shamirRefreshShare1Residues (d Q n η : ℕ) (a' s'_i : List ℕ)
    (u_i e₁_i : List ℤ) : List ℕ :=
  refreshShare1Residues d Q η a' (scaleResidues Q (Nat.factorial n % Q) s'_i) u_i e₁_i

/-- Native residue-list realization of `shamirRefreshCombine`, capping coalition indices with
`min · n` so only `d` and `n` use unary encodings. -/
@[expose] def shamirRefreshCombineResidues (d q Q n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (a' : List ℕ) (h₀ h₁ : List (List ℕ)) : List ℕ × List ℕ :=
  let cU := coalition.map fun j => min j n
  let mask := scaleResidues Q (Nat.factorial n ^ 2 % Q) (padResidues d Q a')
  let lifted := (shamirCombineResidues d q n coalition ct h₀).map fun r =>
    (valMinAbsResidue q r % (Q : ℤ)).toNat
  let weighted1 := coalition.map fun i =>
    let w := (lagrangeIntList n cU (min i n) % (Q : ℤ)).toNat
    scaleResidues Q w (padResidues d Q (h₁.getD (min i n) []))
  (mask, addResidues Q lifted (weighted1.foldl (addResidues Q) (List.replicate d 0)))

/-- Native residue-list realization of `shamirBfvRefreshShare0`, scaling `u_i mod t` by `q / t`
and delegating to `shamirRefreshShare0Residues d q n 1`. -/
@[expose] def shamirBfvRefreshShare0Residues (d t q n : ℕ) (ct : List ℕ × List ℕ)
    (s_i u_i : List ℕ) (e₀_i : List ℤ) : List ℕ :=
  shamirRefreshShare0Residues d q n 1 ct s_i
    (u_i.map fun r => ((q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)) e₀_i

/-- Native residue-list realization of `shamirBfvRefreshShare1`, scaling `s'_i` by `n! % Q` and
delegating to `bfvRefreshShare1Residues`. -/
@[expose] def shamirBfvRefreshShare1Residues (d t Q n : ℕ) (a' s'_i u_i : List ℕ)
    (e₁_i : List ℤ) : List ℕ :=
  bfvRefreshShare1Residues d t Q a' (scaleResidues Q (Nat.factorial n % Q) s'_i) u_i e₁_i

/-- Native residue-list realization of `shamirBfvRefreshCombine`, decrypting the mod-`q` Shamir
combination via `BFV.bfvDecryptResidues`, re-encoding by `Q / t`, and adding the
integer-Lagrange combination of `h₁`. -/
@[expose] def shamirBfvRefreshCombineResidues (d t q Q n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (a' : List ℕ) (h₀ h₁ : List (List ℕ)) : List ℕ × List ℕ :=
  let cU := coalition.map fun j => min j n
  let mask := scaleResidues Q (Nat.factorial n ^ 2 % Q) (padResidues d Q a')
  let m := BFV.bfvDecryptResidues d t q (List.replicate d 0)
    (List.replicate d 0, shamirCombineResidues d q n coalition ct h₀)
  let mRes := m.map fun r => ((Q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
  let mQ := mRes.map (fun c => (c % (Q : ℤ)).toNat) ++ List.replicate (d - mRes.length) 0
  let weighted1 := coalition.map fun i =>
    let w := (lagrangeIntList n cU (min i n) % (Q : ℤ)).toNat
    scaleResidues Q w (padResidues d Q (h₁.getD (min i n) []))
  (mask, addResidues Q mQ (weighted1.foldl (addResidues Q) (List.replicate d 0)))

/-- End-to-end native additive BGV one-round refresh-and-decrypt pipeline: zips party shares
linearly, runs `refreshShare0Residues` / `refreshShare1Residues` / `refreshCombineResidues` at
`η = t`, and decrypts under `s'` via `BGV.bgvDecryptResidues`. -/
@[expose] def additiveRefreshDecryptResidues (d t q Q : ℕ) (ct : List ℕ × List ℕ)
    (a' s' : List ℕ) (inp : RefreshShares) : List ℕ :=
  let h0 := (inp.sShares.zip (inp.u.zip inp.e0)).map fun (s, u, e) =>
    refreshShare0Residues d q t ct s u e
  let h1 := (inp.sPrimeShares.zip (inp.u.zip inp.e1)).map fun (s, u, e) =>
    refreshShare1Residues d Q t a' s u e
  BGV.bgvDecryptResidues d t Q s' (refreshCombineResidues d q Q ct a' h0 h1)

/-- End-to-end native additive BFV one-round refresh-and-decrypt pipeline: zips party shares
linearly, runs `bfvRefreshShare0Residues` / `bfvRefreshShare1Residues` /
`bfvRefreshCombineResidues`, and decrypts under `s'` via `BFV.bfvDecryptResidues`. -/
@[expose] def additiveBfvRefreshDecryptResidues (d t q Q : ℕ) (ct : List ℕ × List ℕ)
    (a' s' : List ℕ) (inp : BfvRefreshShares) : List ℕ :=
  let h0 := (inp.sShares.zip (inp.u.zip inp.e0)).map fun (s, u, e) =>
    bfvRefreshShare0Residues d t q ct s u e
  let h1 := (inp.sPrimeShares.zip (inp.u.zip inp.e1)).map fun (s, u, e) =>
    bfvRefreshShare1Residues d t Q a' s u e
  BFV.bfvDecryptResidues d t Q s' (bfvRefreshCombineResidues d t q Q ct a' h0 h1)

/-- End-to-end native Shamir BGV one-round refresh-and-decrypt pipeline: zips party shares
linearly, runs `shamirRefreshShare0Residues` / `shamirRefreshShare1Residues` /
`shamirRefreshCombineResidues` at `η = t`, decrypts via `BGV.bgvDecryptResidues`, and scales by
`(n! ^ 2)⁻¹` modulo `t` (using `1` when `t = 0`). -/
@[expose] def shamirRefreshDecryptResidues (d t q Q n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (a' s' : List ℕ) (inp : RefreshShares) : List ℕ :=
  let h0 := (inp.sShares.zip (inp.u.zip inp.e0)).map fun (s, u, e) =>
    shamirRefreshShare0Residues d q n t ct s u e
  let h1 := (inp.sPrimeShares.zip (inp.u.zip inp.e1)).map fun (s, u, e) =>
    shamirRefreshShare1Residues d Q n t a' s u e
  let inv := if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial n ^ 2 % t) t
  scaleResidues t inv
    (BGV.bgvDecryptResidues d t Q s' (shamirRefreshCombineResidues d q Q n coalition ct a' h0 h1))

/-- End-to-end native Shamir BFV one-round refresh-and-decrypt pipeline: zips party shares
linearly, runs `shamirBfvRefreshShare0Residues` / `shamirBfvRefreshShare1Residues` /
`shamirBfvRefreshCombineResidues`, decrypts via `BFV.bfvDecryptResidues`, and scales by
`(n! ^ 2)⁻¹` modulo `t` (using `1` when `t = 0`). -/
@[expose] def shamirBfvRefreshDecryptResidues (d t q Q n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (a' s' : List ℕ) (inp : BfvRefreshShares) : List ℕ :=
  let h0 := (inp.sShares.zip (inp.u.zip inp.e0)).map fun (s, u, e) =>
    shamirBfvRefreshShare0Residues d t q n ct s u e
  let h1 := (inp.sPrimeShares.zip (inp.u.zip inp.e1)).map fun (s, u, e) =>
    shamirBfvRefreshShare1Residues d t Q n a' s u e
  let inv := if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial n ^ 2 % t) t
  scaleResidues t inv
    (BFV.bfvDecryptResidues d t Q s'
      (shamirBfvRefreshCombineResidues d t q Q n coalition ct a' h0 h1))

/-! ### 2. Private Semantic Helpers -/

private theorem ctRes_eq {d q : ℕ} (ct : Ciphertext d q) :
    (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs) = ctResidues ct := rfl

private theorem foldl_addResidues_d0 (Q : ℕ) (l : List (List ℕ)) :
    l.foldl (addResidues Q) [] = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simpa [addResidues] using ih

private theorem scaleResidues_one_eq (c : ℕ) (l : List ℕ) :
    scaleResidues 1 c l = List.replicate l.length 0 :=
  List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues, Nat.mod_one]

private theorem addResidues_one_eq (xs ys : List ℕ) :
    addResidues 1 xs ys = List.replicate (min xs.length ys.length) 0 :=
  List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues, Nat.mod_one]

private theorem padResidues_one_eq (d : ℕ) (l : List ℕ) :
    padResidues d 1 l = List.replicate d 0 :=
  List.ext_getElem (by simp [padResidues]) fun _ _ _ => by simp [padResidues, Nat.mod_one]

private theorem polyResidues_zmod_one {d : ℕ} (p : Negacyclic (ZMod 1) d) :
    polyResidues p.coeffs = List.replicate d 0 :=
  List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
    simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]

private theorem bfvDecryptResidues_deg (d t q : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) :
    (BFV.bfvDecryptResidues d t q s ct).length = d := by
  simp [BFV.bfvDecryptResidues, subResidues, padResidues, negacyclicMulResidues]

private theorem thresholdBfvDecryptResidues_q0 (d t : ℕ) (ct : List ℕ × List ℕ)
    (h₀ : List (List ℕ)) : bfvDecryptResidues d t 0 ct h₀ = List.replicate d 0 :=
  BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide)) _ _

private theorem bfvDeltaRes_replicate_zero (d t Q : ℕ) :
    let m := (List.replicate d 0).map fun r => ((Q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
    m.map (fun c => (c % (Q : ℤ)).toNat) ++ List.replicate (d - m.length) 0 = List.replicate d 0 :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem length_combineResidues {d q : ℕ} (ct : List ℕ × List ℕ) {h₀ : List (List ℕ)}
    (hh₀ : ∀ x ∈ h₀, x.length = d) :
    (combineResidues d q ct h₀).length = d := by
  simp [combineResidues, subResidues, padResidues,
    length_foldl_addResidues q d h₀ (List.replicate d 0) (List.length_replicate ..) hh₀]

private theorem length_shamirCombineResidues {d q n : ℕ} (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (h₀ : List (List ℕ)) :
    (shamirCombineResidues d q n coalition ct h₀).length = d :=
  length_combineResidues _ fun x hx => by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    simp [scaleResidues, padResidues]

private theorem zmod0_natCast_val (k : ℕ) : ((k : ℕ) : ZMod 0).val = k := Int.natAbs_natCast k

private theorem mask_d0_q1_eq {d Q n : ℕ} (h : d = 0 ∨ Q = 1) (a' : Negacyclic (ZMod Q) d) :
    scaleResidues Q (Nat.factorial n ^ 2 % Q) (padResidues d Q (polyResidues a'.coeffs)) =
      polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a').coeffs := by
  rcases h with rfl | rfl
  · simp [scaleResidues, padResidues, polyResidues]
  · rw [scaleResidues_one_eq, padResidues_one_eq, List.length_replicate, polyResidues_zmod_one]

private theorem shamirRefreshCombineResidues_q1_eq {d q n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (ct : Ciphertext d q) (a' : Negacyclic (ZMod 1) d)
    (h₀ h₁ : List (List ℕ))
    (f₀ : Fin n → Negacyclic (ZMod q) d) (f₁ : Fin n → Negacyclic (ZMod 1) d) :
    shamirRefreshCombineResidues d q 1 n coalition (ctResidues ct) (polyResidues a'.coeffs) h₀ h₁ =
      ctResidues (shamirRefreshCombine S ct a' f₀ f₁) := by
  simp only [shamirRefreshCombineResidues, shamirRefreshCombine, ctResidues]
  refine Prod.ext (mask_d0_q1_eq (Or.inr rfl) a') ?_
  rw [addResidues_one_eq, polyResidues_zmod_one, List.length_map,
    length_shamirCombineResidues coalition _ h₀]
  have hlen2 : ((coalition.map fun i =>
      scaleResidues 1
        ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) % ((1 : ℕ) : ℤ)).toNat)
        (padResidues d 1 (h₁.getD (min i n) []))).foldl
      (addResidues 1) (List.replicate d 0)).length = d := by
    rw [foldl_addResidues_replicate_zero d 1
      (coalition.map fun i =>
        scaleResidues 1
          ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) % ((1 : ℕ) : ℤ)).toNat)
          (padResidues d 1 (h₁.getD (min i n) []))) fun l hl => by
        rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
        rw [scaleResidues_one_eq, padResidues_one_eq, List.length_replicate]]
    simp
  rw [hlen2, Nat.min_self]
  exact (polyResidues_zmod_one _).symm

private theorem foldl_addResidues_eq_ofFn {d Q n : ℕ} (hQ : 0 < Q)
    (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    (List.ofFn fun i => polyResidues (h₁ i).coeffs).foldl (addResidues Q) (List.replicate d 0) =
      polyResidues (∑ i : Fin n, h₁ i).coeffs := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h := foldl_addResidues_eq (List.ofFn h₁) (fun _ _ => hQ) 0
  rw [show polyResidues (0 : Negacyclic (ZMod Q) d).coeffs = List.replicate d 0 from
    polyResidues_zero] at h
  simpa only [List.map_ofFn, Function.comp_def, zero_add, List.sum_ofFn] using h

private theorem bfvDeltaRes_eq {d t Q : ℕ} (hQ : d ≠ 0 → 0 < Q) (m : Negacyclic (ZMod t) d) :
    let mRes := (polyResidues m.coeffs).map fun r => ((Q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
    mRes.map (fun c => (c % (Q : ℤ)).toNat) ++ List.replicate (d - mRes.length) 0 =
      polyResidues (castPoly (q := Q) ((BFV.delta Q t : ℤ) • BFV.plainLift m)).coeffs := by
  simpa only [bfvDeltaMap_eq, List.length_ofFn, Nat.sub_self, List.replicate_zero,
    List.append_nil] using intResidues_castPoly hQ ((BFV.delta Q t : ℤ) • BFV.plainLift m)

private theorem bfvDeltaZero_eq {d t : ℕ} (l : List ℕ) (hl : l.length = d) :
    let mRes := l.map fun r => ((0 / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
    mRes.map (fun c => (c % (0 : ℤ)).toNat) ++ List.replicate (d - mRes.length) 0 =
      List.replicate d 0 := List.ext_getElem (by simp [hl]) fun _ _ _ => by simp [hl]

private theorem liftModQ_eq_corner {d q Q : ℕ} (h : q = 0 ∧ Q = 2 ∨ Q = 0 ∧ q ≤ 2)
    (p : Negacyclic (ZMod q) d) :
    (polyResidues p.coeffs).map (fun r => (valMinAbsResidue q r % (Q : ℤ)).toNat) =
      polyResidues (castPoly (q := Q) (centerLiftPoly p)).coeffs := by
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [polyResidues] using hi
  simp only [List.getElem_map, polyResidues, List.getElem_ofFn, coeffs_mapPoly, Int.coe_castRingHom,
    coeffs_centerLiftPoly]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hqle⟩
  · change ((((p.coeffs ⟨i, hid⟩).val : ℤ) % 2).toNat) =
      ((p.coeffs ⟨i, hid⟩).valMinAbs : ZMod 2).val
    have hmod : ((p.coeffs ⟨i, hid⟩).val : ℤ) % 2 = (p.coeffs ⟨i, hid⟩).valMinAbs % 2 := by
      have hv : (p.coeffs ⟨i, hid⟩).val = (p.coeffs ⟨i, hid⟩).valMinAbs.natAbs := by
        rw [ZMod.valMinAbs_def_zero]
        rfl
      rw [hv]
      rcases Int.natAbs_eq (p.coeffs ⟨i, hid⟩).valMinAbs with he | he <;> omega
    have hval : (((p.coeffs ⟨i, hid⟩).valMinAbs : ZMod 2).val : ℤ) =
        (p.coeffs ⟨i, hid⟩).valMinAbs % 2 := by
      simpa using ZMod.val_intCast (p.coeffs ⟨i, hid⟩).valMinAbs (n := 2)
    omega
  · match q, hqle, p with
    | 0, _, p =>
      simp only [valMinAbsResidue, ZMod.valMinAbs_def_zero, Nat.cast_zero, Int.emod_zero]
      rfl
    | 1, _, p =>
      simp [Subsingleton.elim (p.coeffs ⟨i, hid⟩) (0 : ZMod 1), valMinAbsResidue]
    | 2, _, p =>
      have hv : (p.coeffs ⟨i, hid⟩).val = 0 ∨ (p.coeffs ⟨i, hid⟩).val = 1 := by
        have := (p.coeffs ⟨i, hid⟩).val_lt
        omega
      rcases hv with hv | hv <;> simp [valMinAbsResidue, ZMod.valMinAbs_def_pos, hv]

private theorem liftModQ_eq {d q Q : ℕ} (hq : d ≠ 0 → 0 < q) (hQ : d ≠ 0 → 0 < Q)
    (p : Negacyclic (ZMod q) d) :
    (polyResidues p.coeffs).map (fun r => (valMinAbsResidue q r % (Q : ℤ)).toNat) =
      polyResidues (castPoly (q := Q) (centerLiftPoly p)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [polyResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    have hmap : (polyResidues p.coeffs).map (fun r => (valMinAbsResidue q r % (Q : ℤ)).toNat) =
        (List.ofFn (centerLiftPoly p).coeffs).map fun c => (c % (Q : ℤ)).toNat :=
      List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
        simp only [List.getElem_map, polyResidues, List.getElem_ofFn, coeffs_centerLiftPoly,
          valMinAbsResidue_val]
    exact hmap.trans (intResidues_castPoly hQ (centerLiftPoly p))

private theorem ctMaskScale_eq {d Q n : ℕ} (a' : Negacyclic (ZMod Q) d) :
    scaleResidues Q (Nat.factorial n ^ 2 % Q) (padResidues d Q (polyResidues a'.coeffs)) =
      polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a').coeffs := by
  cases Q with
  | zero =>
    refine List.ext_getElem (by simp [scaleResidues, padResidues, polyResidues]) fun j hj _ => ?_
    have hjd : j < d := by simpa [scaleResidues, padResidues, polyResidues] using hj
    simp only [scaleResidues, padResidues, polyResidues, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjd, ↓reduceDIte, Option.getD_some,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Nat.mod_zero, ZMod.val_mul,
      List.getElem_ofFn, zmod0_natCast_val]
  | succ Q' =>
    have : NeZero (Q' + 1) := ⟨Nat.succ_ne_zero Q'⟩
    rw [padResidues_polyResidues, scaleResidues_polyResidues, ZMod.natCast_mod,
      Negacyclic.coeffs_smul]

private theorem lagrangeSumResidues_card1_eq {d Q n : ℕ} {coalition : List ℕ} {i0 : Fin n}
    (hnd : coalition.Nodup) (hb : ∀ i ∈ coalition, i < n)
    (hSm : ∀ i : Fin n, i ∈ ({i0} : Finset (Fin n)) ↔ i.val ∈ coalition)
    (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    ((coalition.map fun i =>
      scaleResidues Q
        ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) % (Q : ℤ)).toNat)
        (padResidues d Q ((List.ofFn fun j => polyResidues (h₁ j).coeffs).getD (min i n) [])))
      ).foldl (addResidues Q) (List.replicate d 0) =
      polyResidues (∑ i ∈ ({i0} : Finset (Fin n)),
        (Protocols.ThresholdRSA.lagrangeInt n {i0} i : ZMod Q) • h₁ i).coeffs := by
  have hmem : i0.val ∈ coalition := (hSm i0).mp (Finset.mem_singleton_self i0)
  have hceq : coalition = [i0.val] := by
    have hsub : ∀ x ∈ coalition, x = i0.val := fun x hx =>
      congrArg Fin.val (Finset.mem_singleton.mp ((hSm ⟨x, hb x hx⟩).mpr hx))
    rcases coalition with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hmem
    · exact congrArg (· :: []) (List.mem_singleton.mp hmem).symm
    · simp [hsub a (by simp), hsub b (by simp)] at hnd
  have hL : Protocols.ThresholdRSA.lagrangeInt n {i0} i0 = (Nat.factorial n : ℤ) := by
    simp [Protocols.ThresholdRSA.lagrangeInt, Protocols.ThresholdRSA.lagrangeNum,
      Protocols.ThresholdRSA.lagrangeDenom]
  have hlag : lagrangeIntList n [i0.val] i0.val = (Nat.factorial n : ℤ) := by
    rw [← hceq, lagrangeIntList_eq hnd hb hSm i0, hL]
  have hw : ((Nat.factorial n : ℤ) % (Q : ℤ)).toNat = Nat.factorial n % Q := by
    cases Q with
    | zero => simp
    | succ Q' => rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [hceq]
  simp only [List.map_cons, List.map_nil, Nat.min_eq_left i0.isLt.le, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i0.isLt, ↓reduceDIte, Option.getD_some, padResidues_polyResidues, hlag, hw,
    List.foldl_cons, List.foldl_nil, Finset.sum_singleton, hL, Int.cast_natCast]
  cases Q with
  | zero =>
    exact List.ext_getElem (by simp [addResidues, scaleResidues, polyResidues]) fun _ _ _ => by
      simp [addResidues, scaleResidues, polyResidues, Negacyclic.coeffs_smul, ZMod.val_mul]
  | succ Q' =>
    have : NeZero (Q' + 1) := ⟨Nat.succ_ne_zero Q'⟩
    rw [scaleResidues_polyResidues, ZMod.natCast_mod,
      ← polyResidues_zero (d := d) (q := Q' + 1), addResidues_polyResidues, zero_add]
    exact congrArg (fun k => polyResidues (((Nat.factorial n : ℕ) : ZMod (Q' + 1)) • (h₁ k).coeffs))
      (Fin.ext rfl)

private theorem lagrangeSumResidues_map_eq {d Q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hQ : 0 < Q) (hnd : coalition.Nodup) (hb : ∀ i ∈ coalition, i < n)
    (hSm : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    (coalition.map fun i =>
      scaleResidues Q ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) %
        (Q : ℤ)).toNat)
        (padResidues d Q ((List.ofFn fun j => polyResidues (h₁ j).coeffs).getD (min i n) []))) =
      ((coalition.attach.map fun x => (⟨x.val, hb x.val x.property⟩ : Fin n)).map
        fun i => (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod Q) • h₁ i).map
        fun p => polyResidues p.coeffs := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hcU : coalition.map (fun j => min j n) = coalition :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp [Nat.min_eq_left (hb _ (List.getElem_mem (by simpa using hj))).le]
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hlt : idx < coalition.length := by simpa using hidx
  have hi_lt : coalition[idx] < n := hb _ (List.getElem_mem hlt)
  simp only [List.getElem_map, List.getElem_attach, hcU, Nat.min_eq_left hi_lt.le,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi_lt, ↓reduceDIte, Option.getD_some,
    padResidues_polyResidues, scaleResidues_polyResidues]
  have hcast : (((lagrangeIntList n coalition coalition[idx] % (Q : ℤ)).toNat : ℕ) : ZMod Q) =
      (Protocols.ThresholdRSA.lagrangeInt n S ⟨coalition[idx], hi_lt⟩ : ZMod Q) := by
    rw [← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne Q))),
      show ((lagrangeIntList n coalition coalition[idx] % (Q : ℤ) : ℤ) : ZMod Q) =
        (lagrangeIntList n coalition coalition[idx] : ZMod Q) by
        rw [Int.emod_def]
        push_cast
        simp,
      lagrangeIntList_eq hnd hb hSm ⟨coalition[idx], hi_lt⟩]
  rw [hcast]
  rfl

private theorem foldl_lagrange_empty_eq {d Q n : ℕ} {coalition : List ℕ}
    (hS : ∀ i : Fin n, i ∈ (∅ : Finset (Fin n)) ↔ i.val ∈ coalition)
    {h : List (List ℕ)} (hh : h.length = n) :
    (coalition.map fun i =>
      scaleResidues Q
        ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) % (Q : ℤ)).toNat)
        (padResidues d Q (h.getD (min i n) []))).foldl
      (addResidues Q) (List.replicate d 0) = List.replicate d 0 :=
  foldl_addResidues_replicate_zero d Q _ fun l hl => by
    rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
    have hge : n ≤ i := not_lt.mp fun hlt => by simpa using (hS ⟨i, hlt⟩).mpr hi
    simp only [Nat.min_eq_right hge, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none hh.le]
    exact List.ext_getElem (by simp [scaleResidues, padResidues]) fun _ _ _ => by
      simp [scaleResidues, padResidues]

private theorem lagrangeSumResidues_eq {d Q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hQ : d ≠ 0 → 1 < S.card → 0 < Q)
    (hnodup : d ≠ 0 → Q ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → Q ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → Q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    ((coalition.map fun i =>
      scaleResidues Q
        ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) % (Q : ℤ)).toNat)
        (padResidues d Q ((List.ofFn fun j => polyResidues (h₁ j).coeffs).getD (min i n) [])))
      ).foldl (addResidues Q) (List.replicate d 0) =
      polyResidues
        (∑ i ∈ S, (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod Q) • h₁ i).coeffs := by
  by_cases hd : d = 0
  · subst hd
    exact (foldl_addResidues_d0 Q _).trans (by simp [polyResidues])
  by_cases hQ1 : Q = 1
  · subst hQ1
    exact (foldl_addResidues_replicate_zero d 1 _ fun l hl => by
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      rw [scaleResidues_one_eq, padResidues_one_eq, List.length_replicate]).trans
      (polyResidues_zmod_one _).symm
  by_cases hne : S.Nonempty
  · have hSm := hS hd hQ1
    have hnd := hnodup hd hQ1 hne
    have hb := hbound hd hQ1 hne
    by_cases hcard1 : S.card = 1
    · obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact lagrangeSumResidues_card1_eq hnd hb hSm h₁
    have hpos : 0 < Q := hQ hd (by
      have := hne.card_pos
      omega)
    let cFin : List (Fin n) := coalition.attach.map fun x => ⟨x.val, hb x.val x.property⟩
    let wPart (i : Fin n) : Negacyclic (ZMod Q) d :=
      (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod Q) • h₁ i
    rw [lagrangeSumResidues_map_eq hpos hnd hb hSm h₁,
      show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod Q) d).coeffs from by
        rw [Negacyclic.coeffs_zero, polyResidues_zero],
      foldl_addResidues_eq (cFin.map wPart) (fun _ _ => hpos) 0, zero_add]
    have hcFin_nd : cFin.Nodup :=
      (List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)).mpr fun _ _ _ _ h =>
        Subtype.ext (congrArg Fin.val h)
    have hcFin_eq : cFin.toFinset = S := by
      ext i
      simp only [cFin, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, he⟩ => (hSm i).mpr (he ▸ ha),
        fun hi => ⟨i.val, (hSm i).mp hi, Fin.ext rfl⟩⟩
    exact congrArg (fun p => polyResidues p.coeffs)
      ((List.sum_toFinset wPart hcFin_nd).symm.trans (by rw [hcFin_eq]))
  have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  subst hE
  rw [foldl_lagrange_empty_eq (hS hd hQ1) List.length_ofFn, Finset.sum_empty,
    Negacyclic.coeffs_zero, polyResidues_zero]

/-! ### 3. Exact Semantic Equivalences -/

/-- `refreshShare0Residues` agrees with `refreshShare0` on canonical residue lists whenever
`d ≠ 0 → 0 < q` (unconditional in `η`). -/
theorem refreshShare0Residues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q) (η : ℕ)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (u_i e₀_i : Negacyclic ℤ d) :
    refreshShare0Residues d q η (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (refreshShare0 η ct s_i u_i e₀_i).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [refreshShare0Residues, subResidues, partialScaledResidues, addResidues, polyResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    dsimp only [refreshShare0Residues, refreshShare0]
    rw [partialScaledResidues_eq (η : ℤ) (fun _ _ => hq hd) ct s_i e₀_i,
      show (List.ofFn u_i.coeffs).map (fun c => (c % (q : ℤ)).toNat) ++
          List.replicate (d - (List.ofFn u_i.coeffs).length) 0 =
        polyResidues (castPoly (q := q) u_i).coeffs by
        simpa only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil] using
          intResidues_castPoly hq u_i,
      subResidues_polyResidues, ← Negacyclic.coeffs_sub]

private theorem addResidues_zero_replicate_left {d : ℕ} (p : Negacyclic (ZMod 0) d) :
    addResidues 0 (List.replicate d 0) (polyResidues p.coeffs) = polyResidues p.coeffs :=
  List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
    simp [addResidues, polyResidues]

private theorem addResidues_zero_replicate_right {d : ℕ} (p : Negacyclic (ZMod 0) d) :
    addResidues 0 (polyResidues p.coeffs) (List.replicate d 0) = polyResidues p.coeffs :=
  List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
    simp [addResidues, polyResidues]

private theorem refreshCombineResidues_q0_eq {d q Q n : ℕ}
    (hq : d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q)
    (hd : d ≠ 0) (hQ1 : Q ≠ 1) (hcorner : Q = 0 ∨ q = 0 ∧ Q ≠ 0)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    refreshCombineResidues d q Q (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (refreshCombine ct a' h₀ h₁) := by
  simp only [refreshCombineResidues, refreshCombine, ctResidues]
  refine Prod.ext (padResidues_polyResidues a'.coeffs) ?_
  rcases hcorner with rfl | ⟨rfl, hQ0⟩
  · by_cases hn0 : n = 0
    · subst hn0
      have hqle : q ≤ 2 := not_lt.mp fun hgt => absurd (hQ hd (Or.inr (Or.inr hgt))) (by decide)
      simp only [combineResidues, List.ofFn_zero, List.foldl_nil, padResidues_polyResidues,
        subResidues_polyResidues_replicate_zero, liftModQ_eq_corner (Or.inr ⟨rfl, hqle⟩) ct.body,
        addResidues_zero_replicate_right, combine, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, add_zero]
    · have hn1 : n = 1 :=
        have := not_lt.mp fun hgt => absurd (hQ hd (Or.inl hgt)) (by decide)
        by omega
      subst hn1
      have hq1 : q = 1 :=
        by_contra fun hne => absurd (hQ hd (Or.inr (Or.inl ⟨rfl, hne⟩))) (by decide)
      subst hq1
      have hcomb0 : combineResidues d 1 (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs)
          (List.ofFn fun i => polyResidues (h₀ i).coeffs) = List.replicate d 0 := by
        have hlen := length_combineResidues (d := d) (q := 1)
          (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs)
          (h₀ := List.ofFn fun i => polyResidues (h₀ i).coeffs) (fun x hx => by
            rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
            simp [polyResidues])
        refine List.ext_getElem ?_ fun _ _ _ => by simp [combineResidues, subResidues]
        simpa [List.ofFn_succ, List.ofFn_zero] using hlen
      rw [hcomb0]
      have hz : combine Finset.univ ct h₀ = 0 := by
        ext j
        exact Subsingleton.elim _ 0
      have hc0 : castPoly (q := 0) (centerLiftPoly (0 : Negacyclic (ZMod 1) d)) = 0 := by
        ext j
        simp [centerLiftPoly]
      simp only [List.map_replicate, valMinAbsResidue, List.ofFn_succ, List.ofFn_zero,
        List.foldl_cons, List.foldl_nil, hz, hc0, zero_add]
      norm_num
      rw [addResidues_zero_replicate_left, addResidues_zero_replicate_left]
  · have hQ2 : Q = 2 := by_contra fun hne => Nat.lt_irrefl 0 (hq hd (by omega) (Or.inr (by omega)))
    subst hQ2
    have hn0 : n = 0 := by_contra fun hne => Nat.lt_irrefl 0 (hq hd (by decide) (Or.inl hne))
    subst hn0
    simp only [combineResidues, List.ofFn_zero, List.foldl_nil, padResidues_polyResidues,
      subResidues_polyResidues_replicate_zero, combine, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, add_zero]
    rw [liftModQ_eq_corner (Or.inl ⟨rfl, rfl⟩) ct.body,
      show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod 2) d).coeffs from
        polyResidues_zero.symm,
      addResidues_polyResidues, ← Negacyclic.coeffs_add, add_zero]

/-- `refreshCombineResidues` agrees with `refreshCombine` on canonical residue lists whenever
`d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and
`d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`. -/
theorem refreshCombineResidues_eq {d q Q n : ℕ}
    (hq : d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    refreshCombineResidues d q Q (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (refreshCombine ct a' h₀ h₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [refreshCombineResidues, ctResidues, padResidues, addResidues, polyResidues,
      foldl_addResidues_d0]
  · by_cases hQ1 : Q = 1
    · subst hQ1
      simp only [refreshCombineResidues, refreshCombine, ctResidues]
      refine Prod.ext ((padResidues_one_eq d _).trans (polyResidues_zmod_one a').symm) ?_
      rw [addResidues_one_eq, polyResidues_zmod_one, List.length_map,
        length_combineResidues _ (fun x hx => by
          rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
          simp [polyResidues]),
        foldl_addResidues_replicate_zero d 1 _ (fun l hl => by
          rcases List.mem_ofFn.mp hl with ⟨_, rfl⟩
          exact polyResidues_zmod_one _),
        List.length_replicate, Nat.min_self]
      exact (polyResidues_zmod_one _).symm
    · by_cases hcorner : Q = 0 ∨ q = 0 ∧ Q ≠ 0
      · exact refreshCombineResidues_q0_eq hq hQ hd hQ1 hcorner ct a' h₀ h₁
      · have hQpos : 0 < Q := by omega
        have hqpos : 0 < q := by omega
        have : NeZero Q := ⟨hQpos.ne'⟩
        simp only [refreshCombineResidues, refreshCombine, ctResidues]
        refine Prod.ext (padResidues_polyResidues a'.coeffs) ?_
        rw [ctRes_eq ct, combineResidues_eq (fun _ _ => hqpos) ct h₀,
          liftModQ_eq (fun _ => hqpos) (fun _ => hQpos),
          foldl_addResidues_eq_ofFn hQpos h₁, addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `bfvRefreshShare0Residues` agrees with `bfvRefreshShare0` on canonical residue lists whenever
`d ≠ 0 → 0 < q` (unconditional in `t`). -/
theorem bfvRefreshShare0Residues_eq {d t q : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (u_i : Negacyclic (ZMod t) d)
    (e₀_i : Negacyclic ℤ d) :
    bfvRefreshShare0Residues d t q (ctResidues ct) (polyResidues s_i.coeffs)
        (polyResidues u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (bfvRefreshShare0 t ct s_i u_i e₀_i).coeffs := by
  dsimp only [bfvRefreshShare0Residues, bfvRefreshShare0]
  rw [bfvDeltaMap_eq]
  exact refreshShare0Residues_eq hq 1 ct s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- `bfvRefreshCombineResidues` agrees with `bfvRefreshCombine` on canonical residue lists whenever
`d ≠ 0 → 1 < n → 0 < Q` (unconditional in `t` and `q`). -/
theorem bfvRefreshCombineResidues_eq {d t q Q n : ℕ} (hQ : d ≠ 0 → 1 < n → 0 < Q)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    bfvRefreshCombineResidues d t q Q (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (bfvRefreshCombine t ct a' h₀ h₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [bfvRefreshCombineResidues, ctResidues, padResidues, addResidues, polyResidues,
      foldl_addResidues_d0]
  · cases Q with
    | zero =>
      have hn : n ≤ 1 := not_lt.mp fun hgt => absurd (hQ hd hgt) (by decide)
      simp only [bfvRefreshCombineResidues, bfvRefreshCombine, ctResidues]
      have hlen : (bfvDecryptResidues d t q
          (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs)
          (List.ofFn fun i => polyResidues (h₀ i).coeffs)).length = d := by
        rw [ctRes_eq ct, bfvDecryptResidues_eq ct h₀]
        simp [polyResidues]
      refine Prod.ext (padResidues_polyResidues a'.coeffs) ?_
      simp only [Int.natCast_zero]
      rw [bfvDeltaZero_eq _ hlen]
      have hsub : n = 0 ∨ n = 1 := by omega
      rcases hsub with rfl | rfl <;>
        exact List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
          simp [addResidues, polyResidues, BFV.delta]
    | succ Q' =>
      have hQpos : 0 < Q' + 1 := Nat.succ_pos Q'
      have : NeZero (Q' + 1) := ⟨hQpos.ne'⟩
      simp only [bfvRefreshCombineResidues, bfvRefreshCombine, ctResidues]
      refine Prod.ext (padResidues_polyResidues a'.coeffs) ?_
      rw [ctRes_eq ct, bfvDecryptResidues_eq ct h₀, bfvDeltaRes_eq (fun _ => hQpos),
        foldl_addResidues_eq_ofFn hQpos h₁, addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `shamirRefreshShare0Residues` agrees with `shamirRefreshShare0` on canonical residue lists
whenever `d ≠ 0 → 0 < q` (unconditional in `n` and `η`). -/
theorem shamirRefreshShare0Residues_eq {d q n : ℕ} (hq : d ≠ 0 → 0 < q) (η : ℕ)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (u_i e₀_i : Negacyclic ℤ d) :
    shamirRefreshShare0Residues d q n η (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (shamirRefreshShare0 n η ct s_i u_i e₀_i).coeffs := by
  dsimp only [shamirRefreshShare0Residues, shamirRefreshShare0, shamirPartial, refreshShare0]
  rw [scaleResidues_polyResidues, ZMod.natCast_mod]
  exact refreshShare0Residues_eq hq η ct ((Nat.factorial n : ZMod q) • s_i) u_i e₀_i

/-- `shamirRefreshShare1Residues` agrees with `shamirRefreshShare1` on canonical residue lists
whenever `d ≠ 0 → 0 < Q` (unconditional in `n` and `η`). -/
theorem shamirRefreshShare1Residues_eq {d Q n : ℕ} (hQ : d ≠ 0 → 0 < Q) (η : ℕ)
    (a' s'_i : Negacyclic (ZMod Q) d) (u_i e₁_i : Negacyclic ℤ d) :
    shamirRefreshShare1Residues d Q n η (polyResidues a'.coeffs) (polyResidues s'_i.coeffs)
        (List.ofFn u_i.coeffs) (List.ofFn e₁_i.coeffs) =
      polyResidues (shamirRefreshShare1 n η a' s'_i u_i e₁_i).coeffs := by
  dsimp only [shamirRefreshShare1Residues, shamirRefreshShare1, refreshShare1]
  rw [scaleResidues_polyResidues, ZMod.natCast_mod]
  exact refreshShare1Residues_eq hQ η a' ((Nat.factorial n : ZMod Q) • s'_i) u_i e₁_i

private theorem shamirRefreshCombineResidues_q0_empty_eq {d q Q n : ℕ} {coalition : List ℕ}
    (hS : ∀ i : Fin n, i ∈ (∅ : Finset (Fin n)) ↔ i.val ∈ coalition)
    (hcorner : Q = 0 ∧ q ≤ 2 ∨ q = 0 ∧ Q = 2)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    {h₀ h₁ : List (List ℕ)} (hh₀ : h₀.length = n) (hh₁ : h₁.length = n)
    (f₀ : Fin n → Negacyclic (ZMod q) d) (f₁ : Fin n → Negacyclic (ZMod Q) d) :
    shamirRefreshCombineResidues d q Q n coalition (ctResidues ct) (polyResidues a'.coeffs) h₀ h₁ =
      ctResidues (shamirRefreshCombine (∅ : Finset (Fin n)) ct a' f₀ f₁) := by
  simp only [shamirRefreshCombineResidues, shamirCombineResidues, combineResidues,
    shamirRefreshCombine, shamirCombine, combine, ctResidues, Finset.sum_empty, sub_zero, add_zero]
  refine Prod.ext (ctMaskScale_eq a') ?_
  dsimp only
  rw [foldl_lagrange_empty_eq hS hh₀, foldl_lagrange_empty_eq hS hh₁,
    ctMaskScale_eq ct.body, padResidues_polyResidues, subResidues_polyResidues_replicate_zero]
  rcases hcorner with ⟨rfl, hqle⟩ | ⟨rfl, rfl⟩
  · rw [liftModQ_eq_corner (Or.inr ⟨rfl, hqle⟩), addResidues_zero_replicate_right]
  · rw [liftModQ_eq_corner (Or.inl ⟨rfl, rfl⟩),
      show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod 2) d).coeffs from
        polyResidues_zero.symm,
      addResidues_polyResidues, ← Negacyclic.coeffs_add, add_zero]

private theorem shamirRefreshCombineResidues_q0_eq {d q Q n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)}
    (hq : d ≠ 0 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (1 < S.card ∨ (S.card = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q)
    (hnodup : d ≠ 0 → Q ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → Q ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → Q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (hd : d ≠ 0) (hQ1 : Q ≠ 1) (hcorner : Q = 0 ∨ q = 0 ∧ Q ≠ 0)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    shamirRefreshCombineResidues d q Q n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (shamirRefreshCombine S ct a' h₀ h₁) := by
  rcases hcorner with rfl | ⟨rfl, hQ0⟩
  · by_cases hne : S.Nonempty
    · have hc1 : S.card = 1 :=
        have := hne.card_pos
        have := not_lt.mp fun hgt => absurd (hQ hd (Or.inl hgt)) (by decide)
        by omega
      have hq1 : q = 1 := by_contra fun h1 => absurd (hQ hd (Or.inr (Or.inl ⟨hc1, h1⟩))) (by decide)
      subst hq1
      obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hc1
      simp only [shamirRefreshCombineResidues, shamirRefreshCombine, ctResidues]
      refine Prod.ext (ctMaskScale_eq a') ?_
      have hcomb0 : shamirCombineResidues d 1 n coalition (ctResidues ct)
          (List.ofFn fun i => polyResidues (h₀ i).coeffs) = List.replicate d 0 := by
        have hlen := length_shamirCombineResidues (d := d) (q := 1) (n := n) coalition
          (ctResidues ct) (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        exact List.ext_getElem (by simp [hlen]) fun _ _ _ => by
          simp [shamirCombineResidues, combineResidues, subResidues]
      rw [ctRes_eq ct, hcomb0,
        lagrangeSumResidues_card1_eq (hnodup hd hQ1 hne) (hbound hd hQ1 hne) (hS hd hQ1) h₁]
      have hz : shamirCombine {i0} ct h₀ = 0 := by
        ext j
        exact Subsingleton.elim _ 0
      have hc0 : castPoly (q := 0) (centerLiftPoly (0 : Negacyclic (ZMod 1) d)) = 0 := by
        ext j
        simp [centerLiftPoly]
      simp only [List.map_replicate, valMinAbsResidue, hz, hc0, zero_add]
      norm_num
      exact addResidues_zero_replicate_left _
    · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hE
      have hqle : q ≤ 2 := not_lt.mp fun hgt => absurd (hQ hd (Or.inr (Or.inr hgt))) (by decide)
      exact shamirRefreshCombineResidues_q0_empty_eq (hS hd hQ1) (Or.inl ⟨rfl, hqle⟩)
        ct a' List.length_ofFn List.length_ofFn h₀ h₁
  · have hQ2 : Q = 2 := by_contra fun h => Nat.lt_irrefl 0 (hq hd (by omega) (Or.inr (by omega)))
    subst hQ2
    have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
      Nat.lt_irrefl 0 (hq hd (by decide) (Or.inl hne))
    subst hE
    exact shamirRefreshCombineResidues_q0_empty_eq (hS hd hQ1) (Or.inr ⟨rfl, rfl⟩)
      ct a' List.length_ofFn List.length_ofFn h₀ h₁

/-- `shamirRefreshCombineResidues` agrees with `shamirRefreshCombine` on canonical residue lists
whenever `d ≠ 0 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q` and
`d ≠ 0 → (1 < S.card ∨ (S.card = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`, with coalition guards gated on
`d ≠ 0 → Q ≠ 1` (and `S.Nonempty` on `hnodup`/`hbound`). -/
theorem shamirRefreshCombineResidues_eq {d q Q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hq : d ≠ 0 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (1 < S.card ∨ (S.card = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q)
    (hnodup : d ≠ 0 → Q ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → Q ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → Q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    shamirRefreshCombineResidues d q Q n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (shamirRefreshCombine S ct a' h₀ h₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirRefreshCombineResidues, ctResidues, scaleResidues, padResidues, addResidues,
      polyResidues, foldl_addResidues_d0]
  · by_cases hQ1 : Q = 1
    · subst hQ1
      exact shamirRefreshCombineResidues_q1_eq ct a' _ _ h₀ h₁
    · by_cases hcorner : Q = 0 ∨ q = 0 ∧ Q ≠ 0
      · exact shamirRefreshCombineResidues_q0_eq hq hQ hnodup hbound hS hd hQ1 hcorner ct a' h₀ h₁
      · have hQpos : 0 < Q := by omega
        have hqpos : 0 < q := by omega
        have : NeZero Q := ⟨hQpos.ne'⟩
        simp only [shamirRefreshCombineResidues, shamirRefreshCombine, ctResidues]
        refine Prod.ext (ctMaskScale_eq a') ?_
        rw [ctRes_eq ct, shamirCombineResidues_eq (fun _ _ => hqpos)
            (fun _ _ hne => hnodup hd hQ1 hne) (fun _ _ hne => hbound hd hQ1 hne)
            (fun _ _ => hS hd hQ1) ct h₀,
          liftModQ_eq (fun _ => hqpos) (fun _ => hQpos),
          lagrangeSumResidues_eq (fun _ _ => hQpos) (fun _ _ hne => hnodup hd hQ1 hne)
            (fun _ _ hne => hbound hd hQ1 hne) (fun _ _ => hS hd hQ1),
          addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `shamirBfvRefreshShare0Residues` agrees with `shamirBfvRefreshShare0` on canonical residue
lists whenever `d ≠ 0 → 0 < q` (unconditional in `t` and `n`). -/
theorem shamirBfvRefreshShare0Residues_eq {d t q n : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (u_i : Negacyclic (ZMod t) d)
    (e₀_i : Negacyclic ℤ d) :
    shamirBfvRefreshShare0Residues d t q n (ctResidues ct) (polyResidues s_i.coeffs)
        (polyResidues u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (shamirBfvRefreshShare0 n t ct s_i u_i e₀_i).coeffs := by
  dsimp only [shamirBfvRefreshShare0Residues, shamirBfvRefreshShare0]
  rw [bfvDeltaMap_eq]
  exact shamirRefreshShare0Residues_eq hq 1 ct s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- `shamirBfvRefreshShare1Residues` agrees with `shamirBfvRefreshShare1` on canonical residue
lists whenever `d ≠ 0 → 0 < Q` (unconditional in `t` and `n`). -/
theorem shamirBfvRefreshShare1Residues_eq {d t Q n : ℕ} (hQ : d ≠ 0 → 0 < Q)
    (a' s'_i : Negacyclic (ZMod Q) d) (u_i : Negacyclic (ZMod t) d) (e₁_i : Negacyclic ℤ d) :
    shamirBfvRefreshShare1Residues d t Q n (polyResidues a'.coeffs) (polyResidues s'_i.coeffs)
        (polyResidues u_i.coeffs) (List.ofFn e₁_i.coeffs) =
      polyResidues (shamirBfvRefreshShare1 n t a' s'_i u_i e₁_i).coeffs := by
  dsimp only [shamirBfvRefreshShare1Residues, shamirBfvRefreshShare1, refreshShare1]
  rw [scaleResidues_polyResidues, ZMod.natCast_mod]
  exact bfvRefreshShare1Residues_eq hQ a' ((Nat.factorial n : ZMod Q) • s'_i) u_i e₁_i

private theorem shamirBfvRefreshCombineResidues_q1_eq {d t q n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (ct : Ciphertext d q) (a' : Negacyclic (ZMod 1) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod 1) d) :
    shamirBfvRefreshCombineResidues d t q 1 n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (shamirBfvRefreshCombine t S ct a' h₀ h₁) := by
  simp only [shamirBfvRefreshCombineResidues, shamirBfvRefreshCombine, ctResidues]
  refine Prod.ext (mask_d0_q1_eq (Or.inr rfl) a') ?_
  rw [addResidues_one_eq, polyResidues_zmod_one,
    lagrangeSumResidues_eq (S := S) (fun _ _ => Nat.one_pos) (fun _ hne => absurd rfl hne)
      (fun _ hne => absurd rfl hne) (fun _ hne => absurd rfl hne) h₁,
    polyResidues_zmod_one]
  have hlen1 : ∀ m : List ℕ, m.length = d →
      ((m.map fun r => ((1 / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)).map
        (fun c => (c % ((1 : ℕ) : ℤ)).toNat) ++
        List.replicate (d - (m.map fun r => ((1 / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)).length) 0
      ).length = d := fun _ hm => by simp [hm]
  rw [hlen1 _ (bfvDecryptResidues_deg _ _ _ _ _), List.length_replicate, Nat.min_self]
  exact (polyResidues_zmod_one _).symm

/-- `shamirBfvRefreshCombineResidues` agrees with `shamirBfvRefreshCombine` on canonical residue
lists whenever `d ≠ 0 → 1 < S.card → 0 < Q` (unconditional in `t` and `q`), with coalition guards
gated on `d ≠ 0 → Q ≠ 1` (and `S.Nonempty` on `hnodup`/`hbound`). -/
theorem shamirBfvRefreshCombineResidues_eq {d t q Q n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hQ : d ≠ 0 → 1 < S.card → 0 < Q)
    (hnodup : d ≠ 0 → Q ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → Q ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → Q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    shamirBfvRefreshCombineResidues d t q Q n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      ctResidues (shamirBfvRefreshCombine t S ct a' h₀ h₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBfvRefreshCombineResidues, ctResidues, scaleResidues, padResidues, addResidues,
      polyResidues, foldl_addResidues_d0]
  · by_cases hQ1 : Q = 1
    · subst hQ1
      exact shamirBfvRefreshCombineResidues_q1_eq ct a' h₀ h₁
    · simp only [shamirBfvRefreshCombineResidues, shamirBfvRefreshCombine, ctResidues]
      refine Prod.ext (ctMaskScale_eq a') ?_
      have hm : BFV.bfvDecryptResidues d t q (List.replicate d 0)
            (List.replicate d 0, shamirCombineResidues d q n coalition
              (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs)
              (List.ofFn fun i => polyResidues (h₀ i).coeffs)) =
          polyResidues (BFV.decrypt t 0 ⟨0, shamirCombine S ct h₀⟩).coeffs := by
        cases q with
        | zero =>
          rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide)),
            BFV.decrypt_eq_zero_of_le_one (Or.inl (by decide)),
            Negacyclic.coeffs_zero, polyResidues_zero]
        | succ q' =>
          have hqpos : 0 < q' + 1 := Nat.succ_pos q'
          rw [ctRes_eq ct, shamirCombineResidues_eq (fun _ _ => hqpos)
              (fun _ _ hne => hnodup hd hQ1 hne) (fun _ _ hne => hbound hd hQ1 hne)
              (fun _ _ => hS hd hQ1) ct h₀,
            show (List.replicate d 0, polyResidues (shamirCombine S ct h₀).coeffs) =
              ctResidues (⟨0, shamirCombine S ct h₀⟩ : Ciphertext d (q' + 1)) from
              Prod.ext (by
                dsimp only [ctResidues]
                rw [Negacyclic.coeffs_zero, polyResidues_zero]) rfl,
            show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod (q' + 1)) d).coeffs by
              rw [Negacyclic.coeffs_zero, polyResidues_zero]]
          exact BFV.bfvDecryptResidues_eq 0 ⟨0, shamirCombine S ct h₀⟩
      rw [hm, lagrangeSumResidues_eq hQ hnodup hbound hS]
      cases Q with
      | zero =>
        simp only [Int.natCast_zero]
        rw [bfvDeltaZero_eq _ (by simp [polyResidues] : (polyResidues _).length = d)]
        refine List.ext_getElem (by simp [addResidues, polyResidues]) fun i hi _ => ?_
        have hzero : BFV.delta 0 t = 0 := by simp [BFV.delta]
        simp [addResidues, polyResidues, hzero]
      | succ Q' =>
        have hQpos : 0 < Q' + 1 := Nat.succ_pos Q'
        have : NeZero (Q' + 1) := ⟨hQpos.ne'⟩
        rw [bfvDeltaRes_eq (fun _ => hQpos), addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- Semantic agreement for `additiveRefreshDecryptResidues` against `BGV.decrypt` on
`refreshCombine` whenever `d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and
`d ≠ 0 → t ≠ 1 → 0 < Q`. -/
theorem additiveRefreshDecryptResidues_eq {d t q Q n : ℕ}
    (hq : d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q) (hQ : d ≠ 0 → t ≠ 1 → 0 < Q)
    (ct : Ciphertext d q) (a' s' : Negacyclic (ZMod Q) d)
    (sShares : Fin n → Negacyclic (ZMod q) d) (sPrimeShares : Fin n → Negacyclic (ZMod Q) d)
    (u e₀ e₁ : Fin n → Negacyclic ℤ d) :
    additiveRefreshDecryptResidues d t q Q (ctResidues ct) (polyResidues a'.coeffs)
        (polyResidues s'.coeffs)
        ⟨List.ofFn fun i => polyResidues (sShares i).coeffs,
         List.ofFn fun i => polyResidues (sPrimeShares i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      polyResidues (BGV.decrypt t s' (refreshCombine ct a'
        (fun i => refreshShare0 t ct (sShares i) (u i) (e₀ i))
        (fun i => refreshShare1 t a' (sPrimeShares i) (u i) (e₁ i)))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [additiveRefreshDecryptResidues, BGV.bgvDecryptResidues, refreshCombineResidues,
      padResidues, addResidues, subResidues, polyResidues, foldl_addResidues_d0]
  · by_cases ht : t = 1
    · subst ht
      exact List.ext_getElem (by simp [additiveRefreshDecryptResidues, BGV.bgvDecryptResidues,
        refreshCombineResidues, padResidues, addResidues, subResidues, polyResidues])
        fun _ _ _ => by simp [additiveRefreshDecryptResidues, BGV.bgvDecryptResidues,
          polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    · have hQpos : 0 < Q := hQ hd ht
      have : NeZero Q := ⟨hQpos.ne'⟩
      by_cases hQ1 : Q = 1
      · subst hQ1
        simp only [additiveRefreshDecryptResidues, BGV.bgvDecryptResidues, refreshCombineResidues,
          polyResidues]
        refine List.ext_getElem (by simp [subResidues, padResidues]) fun j hj _ => ?_
        have hjd : j < d := by simpa [subResidues, padResidues] using hj
        have hzero : (BGV.decrypt t s' (refreshCombine ct a'
            (fun i => refreshShare0 t ct (sShares i) (u i) (e₀ i))
            (fun i => refreshShare1 t a' (sPrimeShares i) (u i) (e₁ i)))).coeffs ⟨j, hjd⟩ =
            0 := by
          simp [BGV.decrypt, Ciphertext.phase, Subsingleton.elim _ (0 : ZMod 1)]
        simp [subResidues, padResidues, negacyclicMulResidues, valMinAbsResidue, hzero]
      · dsimp only [additiveRefreshDecryptResidues]
        simp only [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
          refreshShare1Residues_eq (fun _ => hQpos)]
        cases q with
        | zero =>
          have hQ2 : Q = 2 :=
            by_contra fun h => Nat.lt_irrefl 0 (hq hd ht (by omega) (Or.inr (by omega)))
          subst hQ2
          have hn0 : n = 0 := by_contra fun h => Nat.lt_irrefl 0 (hq hd ht (by decide) (Or.inl h))
          subst hn0
          rw [show (List.ofFn fun i : Fin 0 =>
                refreshShare0Residues d 0 t (ctResidues ct) (polyResidues (sShares i).coeffs)
                  (List.ofFn (u i).coeffs) (List.ofFn (e₀ i).coeffs)) =
              List.ofFn fun i : Fin 0 =>
                polyResidues (refreshShare0 t ct (sShares i) (u i) (e₀ i)).coeffs from rfl,
            refreshCombineResidues_eq (fun _ _ h => absurd h (by simp)) (fun _ _ => by decide)]
          exact BGV.bgvDecryptResidues_eq s' _
        | succ q' =>
          have hqpos : 0 < q' + 1 := Nat.succ_pos q'
          simp only [refreshShare0Residues_eq (fun _ => hqpos)]
          rw [refreshCombineResidues_eq (fun _ _ _ => hqpos) (fun _ _ => hQpos)]
          exact BGV.bgvDecryptResidues_eq s' _

/-- Unconditional exact semantic agreement for `additiveBfvRefreshDecryptResidues` against
`BFV.decrypt` on `bfvRefreshCombine` (including `d = 0`, `t = 0`, `t = 1`, `q = 0`, `q = 1`,
`Q = 0`, `Q = 1`, and `n = 0`). -/
theorem additiveBfvRefreshDecryptResidues_eq {d t q Q n : ℕ}
    (ct : Ciphertext d q) (a' s' : Negacyclic (ZMod Q) d)
    (sShares : Fin n → Negacyclic (ZMod q) d) (sPrimeShares : Fin n → Negacyclic (ZMod Q) d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d) :
    additiveBfvRefreshDecryptResidues d t q Q (ctResidues ct) (polyResidues a'.coeffs)
        (polyResidues s'.coeffs)
        ⟨List.ofFn fun i => polyResidues (sShares i).coeffs,
         List.ofFn fun i => polyResidues (sPrimeShares i).coeffs,
         List.ofFn fun i => polyResidues (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      polyResidues (BFV.decrypt t s' (bfvRefreshCombine t ct a'
        (fun i => bfvRefreshShare0 t ct (sShares i) (u i) (e₀ i))
        (fun i => bfvRefreshShare1 t a' (sPrimeShares i) (u i) (e₁ i)))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [additiveBfvRefreshDecryptResidues, BFV.bfvDecryptResidues, bfvRefreshCombineResidues,
      padResidues, addResidues, polyResidues, subResidues, negacyclicMulResidues]
  · by_cases htQ : Q ≤ 1 ∨ t ≤ 1
    · dsimp only [additiveBfvRefreshDecryptResidues]
      rw [BFV.bfvDecryptResidues_eq_replicate_zero htQ, BFV.decrypt_eq_zero_of_le_one htQ,
        Negacyclic.coeffs_zero, polyResidues_zero]
    · have hQpos : 0 < Q := by omega
      have : NeZero Q := ⟨hQpos.ne'⟩
      simp only [additiveBfvRefreshDecryptResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        bfvRefreshShare1Residues_eq (fun _ => hQpos)]
      cases q with
      | zero =>
        simp only [bfvRefreshCombineResidues]
        rw [thresholdBfvDecryptResidues_q0, bfvDeltaRes_replicate_zero,
          foldl_addResidues_eq_ofFn hQpos _,
          ← show polyResidues (0 : Negacyclic (ZMod Q) d).coeffs = List.replicate d 0 from
            polyResidues_zero,
          padResidues_polyResidues, addResidues_polyResidues, ← Negacyclic.coeffs_add]
        have hdec0 := BFV.decrypt_eq_zero_of_le_one (d := d) (t := t) (q := 0) (Or.inl (by decide))
          0 ⟨0, combine Finset.univ ct (fun i => bfvRefreshShare0 t ct (sShares i) (u i) (e₀ i))⟩
        have hct : (polyResidues a'.coeffs,
              polyResidues (0 + ∑ i : Fin n,
                bfvRefreshShare1 t a' (sPrimeShares i) (u i) (e₁ i)).coeffs) =
            ctResidues (bfvRefreshCombine t ct a'
              (fun i => bfvRefreshShare0 t ct (sShares i) (u i) (e₀ i))
              (fun i => bfvRefreshShare1 t a' (sPrimeShares i) (u i) (e₁ i))) := by
          simp [bfvRefreshCombine, bfvDecrypt, hdec0, ctResidues]
        rw [hct]
        exact BFV.bfvDecryptResidues_eq s' _
      | succ q' =>
        simp only [bfvRefreshShare0Residues_eq (fun _ => Nat.succ_pos q')]
        rw [bfvRefreshCombineResidues_eq (fun _ _ => hQpos)]
        exact BFV.bfvDecryptResidues_eq s' _

/-- Semantic agreement for `shamirRefreshDecryptResidues` against `BGV.decrypt` on
`shamirRefreshCombine` (scaled by `(n! ^ 2)⁻¹` modulo `t`), whenever
`d ≠ 0 → t ≠ 1 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q` and `d ≠ 0 → t ≠ 1 → 0 < Q`, with
coalition guards gated on `d ≠ 0 → t ≠ 1 → 1 < Q` (`S.Nonempty` on `hnodup`/`hbound`). -/
theorem shamirRefreshDecryptResidues_eq {d t q Q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : d ≠ 0 → t ≠ 1 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q) (hQ : d ≠ 0 → t ≠ 1 → 0 < Q)
    (hnodup : d ≠ 0 → t ≠ 1 → 1 < Q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → 1 < Q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → 1 < Q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (a' s' : Negacyclic (ZMod Q) d)
    (sShares : Fin n → Negacyclic (ZMod q) d) (sPrimeShares : Fin n → Negacyclic (ZMod Q) d)
    (u e₀ e₁ : Fin n → Negacyclic ℤ d) :
    shamirRefreshDecryptResidues d t q Q n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (polyResidues s'.coeffs)
        ⟨List.ofFn fun i => polyResidues (sShares i).coeffs,
         List.ofFn fun i => polyResidues (sPrimeShares i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      polyResidues
        ((((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
          BGV.decrypt t s' (shamirRefreshCombine S ct a'
            (fun i => shamirRefreshShare0 n t ct (sShares i) (u i) (e₀ i))
            (fun i => shamirRefreshShare1 n t a' (sPrimeShares i) (u i) (e₁ i)))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirRefreshDecryptResidues, scaleResidues, BGV.bgvDecryptResidues,
      shamirRefreshCombineResidues, padResidues, addResidues, subResidues, polyResidues,
      foldl_addResidues_d0]
  · by_cases ht : t = 1
    · subst ht
      dsimp only [shamirRefreshDecryptResidues]
      rw [scaleResidues_one_eq, polyResidues_zmod_one]
      simp [BGV.bgvDecryptResidues, subResidues, padResidues]
    · have hQpos : 0 < Q := hQ hd ht
      have : NeZero Q := ⟨hQpos.ne'⟩
      by_cases hQ1 : Q = 1
      · subst hQ1
        dsimp only [shamirRefreshDecryptResidues]
        rw [shamirRefreshCombineResidues_q1_eq ct a' _ _ _ _, BGV.bgvDecryptResidues_eq s' _]
        exact scaleResidues_inv_factorial_sq hcop _
      · have hQgt1 : 1 < Q := by omega
        dsimp only [shamirRefreshDecryptResidues]
        simp only [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
          shamirRefreshShare1Residues_eq (fun _ => hQpos)]
        cases q with
        | zero =>
          have hQ2 : Q = 2 :=
            by_contra fun h => Nat.lt_irrefl 0 (hq hd ht hQgt1 (Or.inr (by omega)))
          subst hQ2
          have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
            Nat.lt_irrefl 0 (hq hd ht (by decide) (Or.inl hne))
          subst hE
          rw [shamirRefreshCombineResidues_q0_empty_eq (hS hd ht (by decide)) (Or.inr ⟨rfl, rfl⟩)
              ct a' List.length_ofFn List.length_ofFn
              (fun i => shamirRefreshShare0 n t ct (sShares i) (u i) (e₀ i))
              (fun i => shamirRefreshShare1 n t a' (sPrimeShares i) (u i) (e₁ i)),
            BGV.bgvDecryptResidues_eq s' _]
          exact scaleResidues_inv_factorial_sq hcop _
        | succ q' =>
          have hqpos : 0 < q' + 1 := Nat.succ_pos q'
          simp only [shamirRefreshShare0Residues_eq (fun _ => hqpos)]
          rw [shamirRefreshCombineResidues_eq (fun _ _ _ => hqpos) (fun _ _ => hQpos)
              (fun _ _ hne => hnodup hd ht hQgt1 hne) (fun _ _ hne => hbound hd ht hQgt1 hne)
              (fun _ _ => hS hd ht hQgt1), BGV.bgvDecryptResidues_eq s' _]
          exact scaleResidues_inv_factorial_sq hcop _

/-- Exact semantic agreement for `shamirBfvRefreshDecryptResidues` against `BFV.decrypt` on
`shamirBfvRefreshCombine` (scaled by `(n! ^ 2)⁻¹` modulo `t`), with no modulus guards and
coalition guards gated on `d ≠ 0 → 1 < t → 1 < Q`. -/
theorem shamirBfvRefreshDecryptResidues_eq {d t q Q n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : d ≠ 0 → 1 < t → 1 < Q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → 1 < Q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → 1 < Q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (a' s' : Negacyclic (ZMod Q) d)
    (sShares : Fin n → Negacyclic (ZMod q) d) (sPrimeShares : Fin n → Negacyclic (ZMod Q) d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d) :
    shamirBfvRefreshDecryptResidues d t q Q n coalition (ctResidues ct) (polyResidues a'.coeffs)
        (polyResidues s'.coeffs)
        ⟨List.ofFn fun i => polyResidues (sShares i).coeffs,
         List.ofFn fun i => polyResidues (sPrimeShares i).coeffs,
         List.ofFn fun i => polyResidues (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      polyResidues
        ((((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
          BFV.decrypt t s' (shamirBfvRefreshCombine t S ct a'
            (fun i => shamirBfvRefreshShare0 n t ct (sShares i) (u i) (e₀ i))
            (fun i => shamirBfvRefreshShare1 n t a' (sPrimeShares i) (u i) (e₁ i)))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBfvRefreshDecryptResidues, scaleResidues, BFV.bfvDecryptResidues,
      shamirBfvRefreshCombineResidues, padResidues, addResidues, polyResidues, subResidues,
      negacyclicMulResidues]
  · by_cases htQ : Q ≤ 1 ∨ t ≤ 1
    · dsimp only [shamirBfvRefreshDecryptResidues]
      rw [BFV.bfvDecryptResidues_eq_replicate_zero htQ, BFV.decrypt_eq_zero_of_le_one htQ,
        smul_zero, Negacyclic.coeffs_zero, polyResidues_zero, scaleResidues]
      simp
    · have ht1 : 1 < t := by omega
      have hQgt1 : 1 < Q := by omega
      have hQpos : 0 < Q := by omega
      have : NeZero Q := ⟨hQpos.ne'⟩
      simp only [shamirBfvRefreshDecryptResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        shamirBfvRefreshShare1Residues_eq (fun _ => hQpos)]
      cases q with
      | zero =>
        simp only [shamirBfvRefreshCombineResidues]
        rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)),
          bfvDeltaRes_replicate_zero,
          lagrangeSumResidues_eq (fun _ _ => hQpos) (fun _ _ hne => hnodup hd ht1 hQgt1 hne)
            (fun _ _ hne => hbound hd ht1 hQgt1 hne) (fun _ _ => hS hd ht1 hQgt1),
          ← show polyResidues (0 : Negacyclic (ZMod Q) d).coeffs = List.replicate d 0 from
            polyResidues_zero,
          ctMaskScale_eq a', addResidues_polyResidues, ← Negacyclic.coeffs_add]
        have hdec0 := BFV.decrypt_eq_zero_of_le_one (d := d) (t := t) (q := 0)
          (Or.inl (Nat.zero_le 1))
          0 ⟨0, shamirCombine S ct
            (fun i => shamirBfvRefreshShare0 n t ct (sShares i) (u i) (e₀ i))⟩
        have hct : (polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a').coeffs,
              polyResidues (0 + ∑ i ∈ S, (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod Q) •
                shamirBfvRefreshShare1 n t a' (sPrimeShares i) (u i) (e₁ i)).coeffs) =
            ctResidues (shamirBfvRefreshCombine t S ct a'
              (fun i => shamirBfvRefreshShare0 n t ct (sShares i) (u i) (e₀ i))
              (fun i => shamirBfvRefreshShare1 n t a' (sPrimeShares i) (u i) (e₁ i))) := by
          simp [shamirBfvRefreshCombine, hdec0, ctResidues]
        rw [hct, BFV.bfvDecryptResidues_eq s' _]
        exact scaleResidues_inv_factorial_sq hcop _
      | succ q' =>
        simp only [shamirBfvRefreshShare0Residues_eq (fun _ => Nat.succ_pos q')]
        rw [shamirBfvRefreshCombineResidues_eq (fun _ _ => hQpos)
            (fun _ _ hne => hnodup hd ht1 hQgt1 hne) (fun _ _ hne => hbound hd ht1 hQgt1 hne)
            (fun _ _ => hS hd ht1 hQgt1), BFV.bfvDecryptResidues_eq s' _]
        exact scaleResidues_inv_factorial_sq hcop _

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

attribute [local fun_prop] ComputableInPolyTime.binary_factorial
  ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.binary_modInv'

private theorem computableInPolyTime_bfvDeltaMap {α : Type} {enc : α ↪ List Bool}
    {t M : α → ℕ} {l : α → List ℕ} (ht : ComputableInPolyTime t enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).map fun r => ((M x / t x : ℕ) : ℤ) * ((r % t x : ℕ) : ℤ))
      enc (encList encIntBin) :=
  .mapWith (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ =>
    ((M p.1 / t p.1 : ℕ) : ℤ) * ((p.2 % t p.1 : ℕ) : ℤ)) (encProd enc encNat) encIntBin) .id' hl

private theorem computableInPolyTime_liftModQ {α : Type} {enc : α ↪ List Bool}
    {q Q : α → ℕ} {l : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).map fun r => (valMinAbsResidue (q x) r % (Q x : ℤ)).toNat)
      enc (encList encNat) := by
  have hv : ComputableInPolyTime (fun p : α × ℕ => valMinAbsResidue (q p.1) p.2)
      (encProd enc encNat) encIntBin := by realize_ppt
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      (valMinAbsResidue (q p.1) p.2 % (Q p.1 : ℤ)).toNat) (encProd enc encNat) encNat :=
    .comp .intBin_toNat (.intBin_emod' hv (by realize_ppt))
  exact .mapWith hstep .id' hl

private theorem computableInPolyTime_zip3Map {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → List ℕ → β → List ℤ → List ℕ}
    {xs : α → List (List ℕ)} {ys : α → List β} {zs : α → List (List ℤ)}
    (hf : ComputableInPolyTime (fun (x, s, u, e) => f x s u e)
      (encProd enc (encProd (encList encNat) (encProd encB (encList encIntBin)))) (encList encNat))
    (hxs : ComputableInPolyTime xs enc encPolyVecResidues)
    (hys : ComputableInPolyTime ys enc (encList encB))
    (hzs : ComputableInPolyTime zs enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => ((xs x).zip ((ys x).zip (zs x))).map fun (s, u, e) => f x s u e)
      enc encPolyVecResidues :=
  ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
    ((ComputableInPolyTime.zip (encList encNat) (encProd encB (encList encIntBin))).comp
      (hxs.prod ((ComputableInPolyTime.zip encB (encList encIntBin)).comp (hys.prod hzs))))

private theorem computableInPolyTime_lagrangeSumResidues {α : Type} {enc : α ↪ List Bool}
    {d Q n : α → ℕ} {coalition : α → List ℕ} {xs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => ((coalition x).map fun i => scaleResidues (Q x)
        ((lagrangeIntList (n x) ((coalition x).map fun j => min j (n x)) (min i (n x)) %
          (Q x : ℤ)).toNat)
        (padResidues (d x) (Q x) ((xs x).getD (min i (n x)) []))).foldl
        (addResidues (Q x)) (List.replicate (d x) 0))
      enc (encList encNat) := by
  have hmin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 p.1)
      (encProd encUnary encNat) encUnary :=
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.fst encUnary encNat)
      (ComputableInPolyTime.snd encUnary encNat)).of_enc_eq fun p => by rw [Nat.min_comm]
  have hcU := ComputableInPolyTime.mapWith hmin hn hc
  have hiU : ComputableInPolyTime (fun p : α × ℕ => min p.2 (n p.1))
      (encProd enc encNat) encUnary :=
    (ComputableInPolyTime.binary_min_unary' (hn.comp (ComputableInPolyTime.fst enc encNat))
      (ComputableInPolyTime.snd enc encNat)).of_enc_eq fun p => by
      rw [Nat.min_comm]
      rfl
  have hL := computableInPolyTime_lagrangeIntList (hn.comp (ComputableInPolyTime.fst enc encNat))
    (hcU.comp (ComputableInPolyTime.fst enc encNat)) hiU
  have hw : ComputableInPolyTime (fun p : α × ℕ => (lagrangeIntList (n p.1)
      ((coalition p.1).map fun j => min j (n p.1)) (min p.2 (n p.1)) % (Q p.1 : ℤ)).toNat)
      (encProd enc encNat) encNat := .comp .intBin_toNat (.intBin_emod' hL (by realize_ppt))
  have hstep : ComputableInPolyTime (fun p : α × ℕ => scaleResidues (Q p.1)
      ((lagrangeIntList (n p.1) ((coalition p.1).map fun j => min j (n p.1)) (min p.2 (n p.1)) %
        (Q p.1 : ℤ)).toNat)
      (padResidues (d p.1) (Q p.1) ((xs p.1).getD (min p.2 (n p.1)) [])))
      (encProd enc encNat) (encList encNat) := by realize_ppt
  exact computableInPolyTime_foldl_addResidues hd hQ
    (ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hc)

/-- `refreshShare0Residues` is computable in uniform polynomial time with unary `d` and binary
`q, η, ct, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_refreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {ct : α → List ℕ × List ℕ} {s_i : α → List ℕ} {u_i e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encIntBin))
    (he : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => refreshShare0Residues (d x) (q x) (η x) (ct x) (s_i x) (u_i x)
      (e₀_i x)) enc (encList encNat) := by
  have huR := ComputableInPolyTime.intListToRes hd hq hu
  realize_ppt [refreshShare0Residues]

/-- `refreshCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`q, Q, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_refreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q Q : α → ℕ} {ct : α → List ℕ × List ℕ} {a' : α → List ℕ}
    {h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => refreshCombineResidues (d x) (q x) (Q x) (ct x) (a' x) (h₀ x)
      (h₁ x)) enc encCtResidues :=
  (ComputableInPolyTime.padResidues hd hQ ha').prod
    (ComputableInPolyTime.addResidues hQ (computableInPolyTime_liftModQ hq hQ
      (computableInPolyTime_combineResidues hd hq hct hh₀))
      (computableInPolyTime_foldl_addResidues hd hQ hh₁))

/-- `bfvRefreshShare0Residues` is computable in uniform polynomial time with unary `d` and binary
`t, q, ct, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_bfvRefreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct : α → List ℕ × List ℕ} {s_i u_i : α → List ℕ} {e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => bfvRefreshShare0Residues (d x) (t x) (q x) (ct x) (s_i x)
      (u_i x) (e₀_i x)) enc (encList encNat) :=
  computableInPolyTime_refreshShare0Residues hd hq (.const 1) hct hs
    (computableInPolyTime_bfvDeltaMap ht hq hu) he

/-- `bfvRefreshCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`t, q, Q, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_bfvRefreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → List ℕ × List ℕ} {a' : α → List ℕ}
    {h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => bfvRefreshCombineResidues (d x) (t x) (q x) (Q x) (ct x)
      (a' x) (h₀ x) (h₁ x)) enc encCtResidues :=
  (ComputableInPolyTime.padResidues hd hQ ha').prod
    (ComputableInPolyTime.addResidues hQ (ComputableInPolyTime.intListToRes hd hQ
      (computableInPolyTime_bfvDeltaMap ht hQ
        (computableInPolyTime_bfvDecryptResidues hd ht hq hct hh₀)))
      (computableInPolyTime_foldl_addResidues hd hQ hh₁))

/-- `shamirRefreshShare0Residues` is computable in uniform polynomial time with unary `d, n` and
binary `q, η, ct, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRefreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d q n η : α → ℕ} {ct : α → List ℕ × List ℕ} {s_i : α → List ℕ} {u_i e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hη : ComputableInPolyTime η enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encIntBin))
    (he : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => shamirRefreshShare0Residues (d x) (q x) (n x) (η x) (ct x)
      (s_i x) (u_i x) (e₀_i x)) enc (encList encNat) := by
  realize_ppt [shamirRefreshShare0Residues]

/-- `shamirRefreshShare1Residues` is computable in uniform polynomial time with unary `d, n` and
binary `Q, η, a', s'_i, u_i, e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRefreshShare1Residues {α : Type} {enc : α ↪ List Bool}
    {d Q n η : α → ℕ} {a' s'_i : α → List ℕ} {u_i e₁_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hη : ComputableInPolyTime η enc encNat)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s'_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encIntBin))
    (he : ComputableInPolyTime e₁_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => shamirRefreshShare1Residues (d x) (Q x) (n x) (η x) (a' x) (s'_i x) (u_i x)
        (e₁_i x))
      enc (encList encNat) := by realize_ppt [shamirRefreshShare1Residues]

/-- `shamirRefreshCombineResidues` is computable in uniform polynomial time with unary `d, n` and
binary `q, Q, coalition, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRefreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q Q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ} {a' : α → List ℕ}
    {h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => shamirRefreshCombineResidues (d x) (q x) (Q x) (n x)
      (coalition x) (ct x) (a' x) (h₀ x) (h₁ x)) enc encCtResidues := by
  exact (by realize_ppt : ComputableInPolyTime
      (fun x => scaleResidues (Q x) ((n x).factorial ^ 2 % Q x) (padResidues (d x) (Q x) (a' x)))
      enc (encList encNat)).prod
    (ComputableInPolyTime.addResidues hQ
      (computableInPolyTime_liftModQ hq hQ
        (computableInPolyTime_shamirCombineResidues hd hq hn hc hct hh₀))
      (computableInPolyTime_lagrangeSumResidues hd hQ hn hc hh₁))

/-- `shamirBfvRefreshShare0Residues` is computable in uniform polynomial time with unary `d, n` and
binary `t, q, ct, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvRefreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d t q n : α → ℕ} {ct : α → List ℕ × List ℕ} {s_i u_i : α → List ℕ} {e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => shamirBfvRefreshShare0Residues (d x) (t x) (q x) (n x) (ct x)
      (s_i x) (u_i x) (e₀_i x)) enc (encList encNat) :=
  computableInPolyTime_shamirRefreshShare0Residues hd hq hn (.const 1) hct hs
    (computableInPolyTime_bfvDeltaMap ht hq hu) he

/-- `shamirBfvRefreshShare1Residues` is computable in uniform polynomial time with unary `d, n` and
binary `t, Q, a', s'_i, u_i, e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvRefreshShare1Residues {α : Type} {enc : α ↪ List Bool}
    {d t Q n : α → ℕ} {a' s'_i u_i : α → List ℕ} {e₁_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s'_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he : ComputableInPolyTime e₁_i enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => shamirBfvRefreshShare1Residues (d x) (t x) (Q x) (n x) (a' x)
      (s'_i x) (u_i x) (e₁_i x)) enc (encList encNat) := by
  realize_ppt [shamirBfvRefreshShare1Residues]

/-- `shamirBfvRefreshCombineResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t, q, Q, coalition, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvRefreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ} {a' : α → List ℕ}
    {h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => shamirBfvRefreshCombineResidues (d x) (t x) (q x) (Q x) (n x)
      (coalition x) (ct x) (a' x) (h₀ x) (h₁ x)) enc encCtResidues := by
  have hm : ComputableInPolyTime (fun x => BFV.bfvDecryptResidues (d x) (t x) (q x)
      (List.replicate (d x) 0) (List.replicate (d x) 0,
        shamirCombineResidues (d x) (q x) (n x) (coalition x) (ct x) (h₀ x)))
      enc (encList encNat) := by realize_ppt
  exact (by realize_ppt : ComputableInPolyTime
      (fun x => scaleResidues (Q x) ((n x).factorial ^ 2 % Q x) (padResidues (d x) (Q x) (a' x)))
      enc (encList encNat)).prod
    (ComputableInPolyTime.addResidues hQ
      (ComputableInPolyTime.intListToRes hd hQ (computableInPolyTime_bfvDeltaMap ht hQ hm))
      (computableInPolyTime_lagrangeSumResidues hd hQ hn hc hh₁))

/-- `additiveRefreshDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t, q, Q, ct, a', s', inp`. -/
@[fun_prop]
theorem computableInPolyTime_additiveRefreshDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → List ℕ × List ℕ} {a' s' : α → List ℕ}
    {inp : α → RefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encRefreshShares) :
    ComputableInPolyTime (fun x => additiveRefreshDecryptResidues (d x) (t x) (q x) (Q x) (ct x)
      (a' x) (s' x) (inp x)) enc (encList encNat) := by
  have hh0 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e0)
    (f := fun x a b c => refreshShare0Residues (d x) (q x) (t x) (ct x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hh1 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sPrimeShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e1)
    (f := fun x a b c => refreshShare1Residues (d x) (Q x) (t x) (a' x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [additiveRefreshDecryptResidues]

/-- `additiveBfvRefreshDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t, q, Q, ct, a', s', inp`. -/
@[fun_prop]
theorem computableInPolyTime_additiveBfvRefreshDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → List ℕ × List ℕ} {a' s' : α → List ℕ}
    {inp : α → BfvRefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encBfvRefreshShares) :
    ComputableInPolyTime (fun x => additiveBfvRefreshDecryptResidues (d x) (t x) (q x) (Q x)
      (ct x) (a' x) (s' x) (inp x)) enc (encList encNat) := by
  have hh0 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e0)
    (f := fun x a b c => bfvRefreshShare0Residues (d x) (t x) (q x) (ct x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hh1 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sPrimeShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e1)
    (f := fun x a b c => bfvRefreshShare1Residues (d x) (t x) (Q x) (a' x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [additiveBfvRefreshDecryptResidues]

/-- `shamirRefreshDecryptResidues` is computable in uniform polynomial time with unary `d, n` and
binary `t, q, Q, coalition, ct, a', s', inp`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRefreshDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {a' s' : α → List ℕ} {inp : α → RefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encRefreshShares) :
    ComputableInPolyTime (fun x => shamirRefreshDecryptResidues (d x) (t x) (q x) (Q x) (n x)
      (coalition x) (ct x) (a' x) (s' x) (inp x)) enc (encList encNat) := by
  have hh0 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e0)
    (f := fun x a b c => shamirRefreshShare0Residues (d x) (q x) (n x) (t x) (ct x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hh1 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sPrimeShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e1)
    (f := fun x a b c => shamirRefreshShare1Residues (d x) (Q x) (n x) (t x) (a' x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [shamirRefreshDecryptResidues]

/-- `shamirBfvRefreshDecryptResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t, q, Q, coalition, ct, a', s', inp`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvRefreshDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {a' s' : α → List ℕ} {inp : α → BfvRefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (ha' : ComputableInPolyTime a' enc (encList encNat))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encBfvRefreshShares) :
    ComputableInPolyTime (fun x => shamirBfvRefreshDecryptResidues (d x) (t x) (q x) (Q x) (n x)
      (coalition x) (ct x) (a' x) (s' x) (inp x)) enc (encList encNat) := by
  have hh0 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e0)
    (f := fun x a b c => shamirBfvRefreshShare0Residues (d x) (t x) (q x) (n x) (ct x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hh1 := computableInPolyTime_zip3Map (xs := fun x => (inp x).sPrimeShares)
    (ys := fun x => (inp x).u) (zs := fun x => (inp x).e1)
    (f := fun x a b c => shamirBfvRefreshShare1Residues (d x) (t x) (Q x) (n x) (a' x) a b c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [shamirBfvRefreshDecryptResidues]

/-! ### 5. Concrete Active, Boundary, and Separation Witnesses -/

-- Active 3-party additive and 2-of-3 Shamir refresh-and-decrypt witnesses (`d = 2, t = 11, q = 37,
-- Q = 101`, nonzero `ct.mask`, shares, masks `u`, signed smudging errors, and nontrivial
-- `n!^2 % 11 = 3`, `modInv 3 11 = 4 ≠ 1`) pinning exact outputs and linking to `*_eq`.
private example :
    let ct : List ℕ × List ℕ := ([3, 5], [19, 23])
    let inpZ : RefreshShares := ⟨[[1, 2], [3, 1], [2, 4]], [[4, 1], [1, 3], [5, 2]],
      [[1, -1], [0, 2], [-1, 1]], [[1, 0], [-1, 1], [0, -1]], [[0, 1], [1, -1], [-1, 0]]⟩
    let inpB : BfvRefreshShares := ⟨[[1, 2], [3, 1], [2, 4]], [[4, 1], [1, 3], [5, 2]],
      [[2, 3], [4, 1], [0, 5]], [[1, 0], [-1, 1], [0, -1]], [[0, 1], [1, -1], [-1, 0]]⟩
    let ctA : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![19, 23]⟩
    let aA : Negacyclic (ZMod 101) 2 := Negacyclic.ofCoeffs ![7, 11]
    let sA : Negacyclic (ZMod 101) 2 := Negacyclic.ofCoeffs ![2, 3]
    let mk3 {R : Type} [CommRing R] (a b c : R × R) : Fin 3 → Negacyclic R 2 :=
      ![Negacyclic.ofCoeffs ![a.1, a.2], Negacyclic.ofCoeffs ![b.1, b.2],
        Negacyclic.ofCoeffs ![c.1, c.2]]
    let sSh := mk3 (R := ZMod 37) (1, 2) (3, 1) (2, 4)
    let sPSh := mk3 (R := ZMod 101) (4, 1) (1, 3) (5, 2)
    let uZ := mk3 (R := ℤ) (1, -1) (0, 2) (-1, 1)
    let e0 := mk3 (R := ℤ) (1, 0) (-1, 1) (0, -1)
    let e1 := mk3 (R := ℤ) (0, 1) (1, -1) (-1, 0)
    let uB := mk3 (R := ZMod 11) (2, 3) (4, 1) (0, 5)
    let hcop : Nat.Coprime (Nat.factorial 3) 11 := by decide
    let u11 : ZMod 11 := ((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (hcop.pow_left 2))⁻¹ :
      (ZMod 11)ˣ)
    let S02 : Finset (Fin 3) := {0, 2}
    additiveRefreshDecryptResidues 2 11 37 101 ct [7, 11] [2, 3] inpZ = [0, 6] ∧
    additiveBfvRefreshDecryptResidues 2 11 37 101 ct [7, 11] [2, 3] inpB = [2, 3] ∧
    shamirRefreshDecryptResidues 2 11 37 101 3 [0, 2] ct [7, 11] [2, 3] inpZ = [8, 0] ∧
    shamirBfvRefreshDecryptResidues 2 11 37 101 3 [0, 2] ct [7, 11] [2, 3] inpB = [4, 2] ∧
    polyResidues (BGV.decrypt 11 sA (refreshCombine ctA aA
      (fun i => refreshShare0 11 ctA (sSh i) (uZ i) (e0 i))
      (fun i => refreshShare1 11 aA (sPSh i) (uZ i) (e1 i)))).coeffs = [0, 6] ∧
    polyResidues (BFV.decrypt 11 sA (bfvRefreshCombine 11 ctA aA
      (fun i => bfvRefreshShare0 11 ctA (sSh i) (uB i) (e0 i))
      (fun i => bfvRefreshShare1 11 aA (sPSh i) (uB i) (e1 i)))).coeffs = [2, 3] ∧
    polyResidues (u11 • BGV.decrypt 11 sA (shamirRefreshCombine S02 ctA aA
      (fun i => shamirRefreshShare0 3 11 ctA (sSh i) (uZ i) (e0 i))
      (fun i => shamirRefreshShare1 3 11 aA (sPSh i) (uZ i) (e1 i)))).coeffs = [8, 0] ∧
    polyResidues (u11 • BFV.decrypt 11 sA (shamirBfvRefreshCombine 11 S02 ctA aA
      (fun i => shamirBfvRefreshShare0 3 11 ctA (sSh i) (uB i) (e0 i))
      (fun i => shamirBfvRefreshShare1 3 11 aA (sPSh i) (uB i) (e1 i)))).coeffs = [4, 2] := by
  intro ct inpZ inpB ctA aA sA mk3 sSh sPSh uZ e0 e1 uB hcop u11 S02
  have hinv11 : BinaryGcd.modInv (Nat.factorial 3 ^ 2 % 11) 11 = 4 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hn1 : additiveRefreshDecryptResidues 2 11 37 101 ct [7, 11] [2, 3] inpZ = [0, 6] := by
    decide +kernel
  have hn2 : additiveBfvRefreshDecryptResidues 2 11 37 101 ct [7, 11] [2, 3] inpB = [2, 3] := by
    decide +kernel
  have hn3 : shamirRefreshDecryptResidues 2 11 37 101 3 [0, 2] ct [7, 11] [2, 3] inpZ = [8, 0] := by
    simp only [shamirRefreshDecryptResidues, ite_eq_right (by decide : (11 : ℕ) ≠ 0), hinv11]
    decide +kernel
  have hn4 :
      shamirBfvRefreshDecryptResidues 2 11 37 101 3 [0, 2] ct [7, 11] [2, 3] inpB = [4, 2] := by
    simp only [shamirBfvRefreshDecryptResidues, ite_eq_right (by decide : (11 : ℕ) ≠ 0), hinv11]
    decide +kernel
  refine ⟨hn1, hn2, hn3, hn4,
    (additiveRefreshDecryptResidues_eq (fun _ _ _ _ => by decide) (fun _ _ => by decide)
      ctA aA sA sSh sPSh uZ e0 e1).symm.trans hn1,
    (additiveBfvRefreshDecryptResidues_eq ctA aA sA sSh sPSh uB e0 e1).symm.trans hn2,
    (shamirRefreshDecryptResidues_eq (coalition := [0, 2]) (S := S02) hcop
      (fun _ _ _ _ => by decide) (fun _ _ => by decide) (fun _ _ _ _ => by decide)
      (fun _ _ _ _ => by decide) (fun _ _ _ => by decide)
      ctA aA sA sSh sPSh uZ e0 e1).symm.trans hn3,
    (shamirBfvRefreshDecryptResidues_eq (coalition := [0, 2]) (S := S02) hcop
      (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ => by decide)
      ctA aA sA sSh sPSh uB e0 e1).symm.trans hn4⟩

-- Boundary agreements (`d = 0`, `t = 0`, `t = 1`, `q = 0`, `Q = 0`, `Q = 1`, `n = 0`, `n = 1`).
private example :
    let ct10 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let ct15 : Ciphertext 1 5 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]⟩
    let a10 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![(-1 : ZMod 0)]
    let a15 : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![2]
    let z15 : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![3]
    let o15 : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![1]
    let hcop : Nat.Coprime (Nat.factorial 0) 0 := by decide
    let u0 : ZMod 0 := ((ZMod.unitOfCoprime (Nat.factorial 0 ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod 0)ˣ)
    refreshCombineResidues 1 0 1 (ctResidues ct10) [0] [[0]] [[0]] =
      ctResidues (refreshCombine ct10 (0 : Negacyclic (ZMod 1) 1) (fun _ : Fin 1 => 0) fun _ => 0) ∧
    bfvRefreshCombineResidues 1 5 0 0 (ctResidues ct10) (polyResidues a10.coeffs) [[0]] [[0]] =
      ctResidues (bfvRefreshCombine 5 ct10 a10 (fun _ : Fin 1 => 0) fun _ => 0) ∧
    shamirBfvRefreshCombineResidues 1 5 0 0 1 [0] (ctResidues ct10) (polyResidues a10.coeffs)
        [[0]] [[0]] =
      ctResidues (shamirBfvRefreshCombine 5 {0} ct10 a10 (fun _ : Fin 1 => 0) fun _ => 0) ∧
    additiveBfvRefreshDecryptResidues 1 2 0 5 (ctResidues ct10) (polyResidues a15.coeffs)
        (polyResidues z15.coeffs) ⟨[[1]], [[1]], [[0]], [[1]], [[0]]⟩ =
      polyResidues (BFV.decrypt 2 z15 (bfvRefreshCombine 2 ct10 a15
        (fun _ : Fin 1 => bfvRefreshShare0 2 ct10 (Negacyclic.ofCoeffs ![1]) 0
          (Negacyclic.ofCoeffs ![1]))
        (fun _ : Fin 1 => bfvRefreshShare1 2 a15 o15 0 0))).coeffs ∧
    shamirBfvRefreshDecryptResidues 0 0 0 0 0 [] (ctResidues (0 : Ciphertext 0 0)) [] []
        ⟨[], [], [], [], []⟩ =
      polyResidues (u0 • BFV.decrypt 0 (0 : Negacyclic (ZMod 0) 0)
        (shamirBfvRefreshCombine 0 ∅ (0 : Ciphertext 0 0) 0 Fin.elim0 Fin.elim0)).coeffs ∧
    additiveRefreshDecryptResidues 1 1 0 0 (ctResidues ct10) [0] [0] ⟨[], [], [], [], []⟩ =
      polyResidues (BGV.decrypt 1 (0 : Negacyclic (ZMod 0) 1)
        (refreshCombine ct10 (0 : Negacyclic (ZMod 0) 1) Fin.elim0 Fin.elim0)).coeffs ∧
    bfvRefreshCombineResidues 1 0 5 5 (ctResidues ct15) (polyResidues a15.coeffs) [[1]] [[3]] =
      ctResidues (bfvRefreshCombine 0 ct15 a15 (fun _ : Fin 1 => o15) fun _ => z15) := by
  intro ct10 ct15 a10 a15 z15 o15 hcop u0
  have h10 : polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs = [0] := by simp [polyResidues]
  have h11 : polyResidues (0 : Negacyclic (ZMod 1) 1).coeffs = [0] := by simp [polyResidues]
  have hof1 : (List.ofFn fun _ : Fin 1 => ([0] : List ℕ)) = [[0]] := rfl
  refine ⟨?_, ?_, ?_,
    additiveBfvRefreshDecryptResidues_eq ct10 a15 z15 (fun _ : Fin 1 => Negacyclic.ofCoeffs ![1])
      (fun _ => o15) (fun _ => 0) (fun _ => Negacyclic.ofCoeffs ![1]) (fun _ => 0),
    shamirBfvRefreshDecryptResidues_eq (coalition := []) (S := ∅) hcop
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (0 : Ciphertext 0 0) 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0, ?_,
    bfvRefreshCombineResidues_eq (fun _ _ => by decide) ct15 a15 (fun _ : Fin 1 => o15)
      (fun _ => z15)⟩
  · simpa only [hof1, h10, h11] using refreshCombineResidues_eq (fun _ h _ => absurd h (by decide))
      (fun _ _ => by decide) ct10 (0 : Negacyclic (ZMod 1) 1) (fun _ : Fin 1 => 0) (fun _ => 0)
  · simpa only [hof1, h10] using bfvRefreshCombineResidues_eq (fun _ h => absurd h (by decide))
      ct10 a10 (fun _ : Fin 1 => 0) (fun _ => 0)
  · have h := shamirBfvRefreshCombineResidues_eq (t := 5) (n := 1) (coalition := [0]) (S := {0})
      (fun _ h => absurd h (by decide)) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
      (fun _ _ i => by
        fin_cases i
        simp) ct10 a10 (fun _ => 0) (fun _ => 0)
    simp only [h10] at h
    exact (congrArg (fun x => shamirBfvRefreshCombineResidues 1 5 0 0 1 [0]
      (ctResidues ct10) (polyResidues a10.coeffs) x x) hof1).symm.trans h
  · have h := additiveRefreshDecryptResidues_eq (d := 1) (t := 1) (q := 0) (Q := 0) (n := 0)
      (fun _ h _ _ => absurd rfl h) (fun _ h => absurd rfl h)
      ct10 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    simp only [List.ofFn_zero, h10] at h
    rwa [show (fun i : Fin 0 => refreshShare0 1 ct10 i.elim0 i.elim0 i.elim0) = Fin.elim0 from
      funext fun i => i.elim0,
      show (fun i : Fin 0 => refreshShare1 1 (0 : Negacyclic (ZMod 0) 1) i.elim0 i.elim0 i.elim0) =
        Fin.elim0 from funext fun i => i.elim0] at h

-- Concrete `≠` separations for kept `q > 0` and `Q > 0` guards on shares and `Q = 0` combiners.
private example :
    let ct10 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let ct15 : Ciphertext 1 5 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![4]⟩
    let u1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let e1m : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![-1]
    let h1m : Fin 2 → Negacyclic (ZMod 0) 1 :=
      ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![(-1 : ZMod 0)]]
    refreshShare0Residues 1 0 0 (ctResidues ct10) [0] [1] [0] ≠
      polyResidues (refreshShare0 0 ct10 0 u1 0).coeffs ∧
    bfvRefreshShare0Residues 1 0 0 (ctResidues ct10) [0] [0] [-1] ≠
      polyResidues (bfvRefreshShare0 0 ct10 0 0 e1m).coeffs ∧
    shamirRefreshShare0Residues 1 0 1 0 (ctResidues ct10) [0] [1] [0] ≠
      polyResidues (shamirRefreshShare0 1 0 ct10 0 u1 0).coeffs ∧
    shamirRefreshShare1Residues 1 0 1 0 [0] [0] [1] [0] ≠
      polyResidues (shamirRefreshShare1 1 0 (0 : Negacyclic (ZMod 0) 1) 0 u1 0).coeffs ∧
    shamirBfvRefreshShare0Residues 1 0 0 1 (ctResidues ct10) [0] [0] [-1] ≠
      polyResidues (shamirBfvRefreshShare0 1 0 ct10 0 0 e1m).coeffs ∧
    shamirBfvRefreshShare1Residues 1 0 0 1 [0] [0] [0] [-1] ≠
      polyResidues (shamirBfvRefreshShare1 1 0 (0 : Negacyclic (ZMod 0) 1) 0 0 e1m).coeffs ∧
    refreshCombineResidues 1 5 0 (ctResidues ct15) [0] [] [] ≠
      ctResidues (refreshCombine ct15 (0 : Negacyclic (ZMod 0) 1) Fin.elim0 Fin.elim0) ∧
    bfvRefreshCombineResidues 1 2 5 0 (ctResidues ct15) [0] [[0], [0]] [[1], [1]] ≠
      ctResidues (bfvRefreshCombine 2 ct15 (0 : Negacyclic (ZMod 0) 1) (fun _ => 0) h1m) ∧
    shamirRefreshCombineResidues 1 5 0 2 [0, 1] (ctResidues ct15) [0] [[0], [0]] [[1], [1]] ≠
      ctResidues (shamirRefreshCombine ({0, 1} : Finset (Fin 2)) ct15 0 (fun _ => 0) h1m) ∧
    shamirBfvRefreshCombineResidues 1 2 5 0 2 [0, 1] (ctResidues ct15) [0] [[0], [0]] [[1], [1]] ≠
      ctResidues (shamirBfvRefreshCombine 2 ({0, 1} : Finset (Fin 2)) ct15 0 (fun _ => 0) h1m) := by
  intro ct10 ct15 u1 e1m h1m
  have hne : ∀ {α : Type} [DecidableEq α] {x y a b : α}, x = a → y = b → a ≠ b → x ≠ y :=
    fun h1 h2 h => h1 ▸ h2 ▸ h
  have h4 : (4 : ZMod 5).val = 4 := ZMod.val_natCast_of_lt (by decide)
  refine ⟨hne (a := [0]) (b := [1]) (by decide)
      (by simp [refreshShare0, partialScaled, polyResidues, ct10, u1]) (by decide),
    hne (a := [0]) (b := [1]) (by decide)
      (by simp [bfvRefreshShare0, refreshShare0, partialScaled, polyResidues, ct10, e1m])
      (by decide),
    hne (a := [0]) (b := [1]) (by decide)
      (by simp [shamirRefreshShare0, shamirPartial, partialScaled, polyResidues, ct10, u1])
      (by decide),
    hne (a := [0]) (b := [1]) (by decide)
      (by simp [shamirRefreshShare1, polyResidues, u1]) (by decide),
    hne (a := [0]) (b := [1]) (by decide) (by simp [shamirBfvRefreshShare0, shamirRefreshShare0,
      shamirPartial, partialScaled, polyResidues, ct10, e1m]) (by decide),
    hne (a := [0]) (b := [1]) (by decide)
      (by simp [shamirBfvRefreshShare1, shamirRefreshShare1, polyResidues, e1m]) (by decide),
    hne (a := ([0], [0])) (b := ([0], [1])) (by decide) (by simp [refreshCombine, combine,
      ctResidues, polyResidues, ct15, centerLiftPoly, ZMod.valMinAbs, h4]) (by decide),
    hne (a := ([0], [2])) (b := ([0], [0])) (by decide)
      (by simp [bfvRefreshCombine, ctResidues, polyResidues, h1m, BFV.delta, Fin.sum_univ_two])
      (by decide), ?_, ?_⟩
  · refine hne (a := ([0], [5])) (b := ([0], [7])) (by decide) ?_ (by decide)
    simp only [shamirRefreshCombine, shamirCombine, combine, ctResidues, polyResidues, ct15,
      h1m, centerLiftPoly, ZMod.valMinAbs, Protocols.ThresholdRSA.lagrangeInt,
      Protocols.ThresholdRSA.lagrangeNum, Protocols.ThresholdRSA.lagrangeDenom]
    decide +kernel
  · refine hne (a := ([0], [4])) (b := ([0], [6])) (by decide) ?_ (by decide)
    simp only [shamirBfvRefreshCombine, ctResidues, polyResidues, h1m, BFV.delta,
      Protocols.ThresholdRSA.lagrangeInt, Protocols.ThresholdRSA.lagrangeNum,
      Protocols.ThresholdRSA.lagrangeDenom]
    decide +kernel

-- Concrete `≠` separations for kept `q > 0` (`Q = 3`) and BGV pipeline `Q > 0` (`n = 1, S = {0}`,
-- `t = 3`) guards.
private example :
    let ct10m : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![(-1 : ZMod 0)]⟩
    let ct13z : Ciphertext 1 3 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let a10p : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
    let hcop13 : Nat.Coprime (Nat.factorial 1) 3 := by decide
    let sh0 : RefreshShares := ⟨[[0]], [[0]], [[0]], [[0]], [[0]]⟩
    let u3 : ZMod 3 := ((ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) (hcop13.pow_left 2))⁻¹ :
      (ZMod 3)ˣ)
    refreshCombineResidues 1 0 3 (ctResidues ct10m) [0] [] [] ≠
      ctResidues (refreshCombine ct10m (0 : Negacyclic (ZMod 3) 1) Fin.elim0 Fin.elim0) ∧
    shamirRefreshCombineResidues 1 0 3 1 [0] (ctResidues ct10m) [0] [[0]] [[0]] ≠
      ctResidues (shamirRefreshCombine ({0} : Finset (Fin 1)) ct10m
        (0 : Negacyclic (ZMod 3) 1) (fun _ => 0) (fun _ => 0)) ∧
    additiveRefreshDecryptResidues 1 3 0 3 (ctResidues ct10m) [0] [0] ⟨[], [], [], [], []⟩ ≠
      polyResidues (BGV.decrypt 3 (0 : Negacyclic (ZMod 3) 1)
        (refreshCombine ct10m 0 Fin.elim0 Fin.elim0)).coeffs ∧
    shamirRefreshDecryptResidues 1 3 0 3 1 [0] (ctResidues ct10m) [0] [0] sh0 ≠
      polyResidues (u3 • BGV.decrypt 3 (0 : Negacyclic (ZMod 3) 1)
        (shamirRefreshCombine ({0} : Finset (Fin 1)) ct10m 0 (fun _ => 0) (fun _ => 0))).coeffs ∧
    additiveRefreshDecryptResidues 1 3 3 0 (ctResidues ct13z) [1] [1] ⟨[], [], [], [], []⟩ ≠
      polyResidues (BGV.decrypt 3 a10p (refreshCombine ct13z a10p Fin.elim0 Fin.elim0)).coeffs ∧
    shamirRefreshDecryptResidues 1 3 3 0 1 [0] (ctResidues ct13z) [1] [1] sh0 ≠
      polyResidues (u3 • BGV.decrypt 3 a10p
        (shamirRefreshCombine ({0} : Finset (Fin 1)) ct13z a10p (fun _ => 0)
          (fun _ => 0))).coeffs := by
  intro ct10m ct13z a10p hcop13 sh0 u3
  have hne : ∀ {α : Type} [DecidableEq α] {x y a b : α}, x = a → y = b → a ≠ b → x ≠ y :=
    fun h1 h2 h => h1 ▸ h2 ▸ h
  have hm1 : (-1 : ZMod 0).val = 1 := rfl
  have hunit : u3 = 1 := by
    have h1 : ((Nat.factorial 1 ^ 2 : ℕ) : ZMod 3) = 1 := by decide
    have hv := congrArg Units.val (inv_mul_cancel
      (ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) (hcop13.pow_left 2)))
    simpa only [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime, h1, mul_one] using hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hne (a := ([0], [1])) (b := ([0], [2]))
      (by simp [refreshCombineResidues, combineResidues, subResidues, ctResidues,
        polyResidues, ct10m, hm1, valMinAbsResidue, addResidues, padResidues]) ?_ (by decide)
    simp only [refreshCombine, combine, ctResidues, polyResidues, ct10m, centerLiftPoly,
      ZMod.valMinAbs_def_zero]
    decide +kernel
  · refine hne (a := ([0], [1])) (b := ([0], [2]))
      (by simp [shamirRefreshCombineResidues, shamirCombineResidues, combineResidues, subResidues,
        ctResidues, polyResidues, ct10m, hm1, valMinAbsResidue, addResidues, padResidues,
        scaleResidues, lagrangeIntList]) ?_ (by decide)
    simp only [shamirRefreshCombine, shamirCombine, combine, ctResidues, polyResidues, ct10m,
      centerLiftPoly, ZMod.valMinAbs_def_zero]
    decide +kernel
  · refine hne (a := [1]) (b := [2]) ?_ ?_ (by decide)
    · simp only [additiveRefreshDecryptResidues, BGV.bgvDecryptResidues, refreshCombineResidues,
        combineResidues, subResidues, ctResidues, polyResidues, ct10m, valMinAbsResidue,
        addResidues, padResidues, negacyclicMulResidues]
      decide +kernel
    · simp only [BGV.decrypt, Ciphertext.phase, refreshCombine, combine, polyResidues, ct10m,
        centerLiftPoly, ZMod.valMinAbs_def_zero]
      decide +kernel
  · refine hne (a := [1]) (b := [2]) ?_ ?_ (by decide)
    · simp only [shamirRefreshDecryptResidues, BGV.bgvDecryptResidues,
        shamirRefreshCombineResidues, shamirCombineResidues, combineResidues, subResidues,
        ctResidues, polyResidues, ct10m, sh0, valMinAbsResidue, addResidues, padResidues,
        scaleResidues, negacyclicMulResidues, lagrangeIntList]
      decide +kernel
    · simp only [hunit, one_smul, BGV.decrypt, Ciphertext.phase, shamirRefreshCombine,
        shamirCombine, combine, polyResidues, ct10m, centerLiftPoly, ZMod.valMinAbs_def_zero]
      decide +kernel
  · refine hne (a := [0]) (b := [2]) (by decide) ?_ (by decide)
    simp only [BGV.decrypt, Ciphertext.phase, refreshCombine, combine, polyResidues, ct13z, a10p,
      centerLiftPoly, ZMod.valMinAbs_def_zero]
    decide +kernel
  · refine hne (a := [0]) (b := [2]) (by decide) ?_ (by decide)
    simp only [hunit, one_smul, BGV.decrypt, Ciphertext.phase, shamirRefreshCombine, shamirCombine,
      combine, polyResidues, ct13z, a10p, centerLiftPoly, ZMod.valMinAbs_def_zero]
    decide +kernel

end Cslib.Crypto.RLWE.ThresholdFHE
