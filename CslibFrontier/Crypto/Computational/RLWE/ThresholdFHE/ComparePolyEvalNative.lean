/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BFV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGSNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGSNative
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Threshold Collective-RKG Comparison and BSGS Polynomial Evaluation

Full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses composing 1-round `collectivePK`,
2-round collective `RKG`, homomorphic comparison (`BGV.bgvLt`, `BFV.bfvLt`) and Paterson–Stockmeyer
BSGS polynomial evaluation (`BGV.bgvPolyEvalBSGS`, `BFV.bfvPolyEvalBSGS`), and 1-round additive
`n`-of-`n` or Shamir `(k + 1)`-of-`n` decryption (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [PatersonStockmeyer1973], [Shamir1979], [Shoup2000Threshold]).

## Scope

Per-party inputs are bundled in `CollectiveRkgParty` / `CollectiveRkgShares` (encodings
`encCollectiveRkgParty` / `encCollectiveRkgShares`, projection `collectiveRkgSharesResidues`).
`collectiveRkgKeyResidues` reuses `collectivePKResidues`, `rkgRound1ShareResidues`,
`rkgRound2ShareResidues`, and `sumKeySwitchKeysResidues` (with `KeySwitch.kskFamilyResidues` in
proofs). The four additive pipelines reuse `additivePartialsZip` from
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean` on
`shares.parties.map CollectiveRkgParty.secret`; the four Shamir pipelines take a separate
`shamirShares : List (List ℕ)` independent of additive RKG shares (so their `*_eq`
theorems quantify over an independent `sh : Fin n → Negacyclic (ZMod q) d`).

All four BFV equivalences hold unconditionally in `q : ℕ` (`BFV.decrypt` vanishes at `q = 0`).
`collectiveRkgKeyResidues_eq` guards `d ≠ 0 → ℓ ≠ 0 → n ≠ 0 → 0 < q`.
`thresholdRkgBgvLtDecryptResidues_eq` and `shamirRkgBgvLtDecryptResidues_eq` guard
`d ≠ 0 → 3 ≤ t → 0 < q` (at `t = 0`, `BGV.bgvLt` is `⟨0, 1⟩` and partials vanish; at `t = 1`,
`ZMod 1` is subsingleton; at `t = 2, q = 0`, `BGV.bgvLt = 0` and `2 • e_sm = 0` mod `2`).
`thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq` and `shamirRkgBgvPolyEvalBSGSDecryptResidues_eq`
guard `d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q`. Shamir theorems require `Nat.Coprime (Nat.factorial n) t`
and gate coalition well-formedness on `d ≠ 0 → 1 < t → 1 < q` (BFV), `d ≠ 0 → 2 ≤ t → 1 < q`
(BGV `Lt`), or `d ≠ 0 → t ≠ 1 → 1 < q` (BGV `PolyEvalBSGS`), with `hnodup`/`hbound` on `S.Nonempty`.

PPT witnesses encode `d` and `ℓ` in unary (`encUnary`), `t` in unary on `Lt` and binary (`encNat`)
on `PolyEvalBSGS`, `n` in unary on Shamir, and `q`, `η`, `b`, `coalition`, `shares`,
`shamirShares` (`encPolyVecResidues`), ciphertexts, `blocks` (`encIntPolyList`), and `e_sm`
(`encIntPolyList`) in binary. Deterministic correctness, noise bounds, and smudging live in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Compare.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/PolyEvalBSGS.lean`.

Registered in `CslibFrontierResults.Entries.ThresholdComparePolyEvalNative`
(`threshold-compare-polyeval-native`).

## Main definitions

* `CollectiveRkgParty`, `CollectiveRkgShares`, `encCollectiveRkgParty`, `encCollectiveRkgShares`,
  `collectiveRkgSharesResidues`, `collectiveRkgKeyResidues`.
* `thresholdRkgBgvLtDecryptResidues`, `thresholdRkgBfvLtDecryptResidues`,
  `thresholdRkgBgvPolyEvalBSGSDecryptResidues`, `thresholdRkgBfvPolyEvalBSGSDecryptResidues`.
* `shamirRkgBgvLtDecryptResidues`, `shamirRkgBfvLtDecryptResidues`,
  `shamirRkgBgvPolyEvalBSGSDecryptResidues`, `shamirRkgBfvPolyEvalBSGSDecryptResidues`.

## Main results

* `collectiveRkgKeyResidues_eq`, `thresholdRkgBgvLtDecryptResidues_eq`,
  `thresholdRkgBfvLtDecryptResidues_eq`, `thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq`,
  `thresholdRkgBfvPolyEvalBSGSDecryptResidues_eq`, `shamirRkgBgvLtDecryptResidues_eq`,
  `shamirRkgBfvLtDecryptResidues_eq`, `shamirRkgBgvPolyEvalBSGSDecryptResidues_eq`,
  `shamirRkgBfvPolyEvalBSGSDecryptResidues_eq`.
* `computableInPolyTime_collectiveRkgKeyResidues`,
  `computableInPolyTime_thresholdRkgBgvLtDecryptResidues`,
  `computableInPolyTime_thresholdRkgBfvLtDecryptResidues`,
  `computableInPolyTime_thresholdRkgBgvPolyEvalBSGSDecryptResidues`,
  `computableInPolyTime_thresholdRkgBfvPolyEvalBSGSDecryptResidues`,
  `computableInPolyTime_shamirRkgBgvLtDecryptResidues`,
  `computableInPolyTime_shamirRkgBfvLtDecryptResidues`,
  `computableInPolyTime_shamirRkgBgvPolyEvalBSGSDecryptResidues`,
  `computableInPolyTime_shamirRkgBfvPolyEvalBSGSDecryptResidues`.

## References

Background references only.

* [Asharov et al., EUROCRYPT 2012][AsharovJainLopezAltTromerVaikuntanathanWichs2012]
* [Boneh et al., CRYPTO 2018][BonehGennaroGoldfederJainKimRasmussenSahai2018]
* [Brakerski–Gentry–Vaikuntanathan, TOCT 2014][BrakerskiGentryVaikuntanathan2014]
* [Fan–Vercauteren, ePrint 2012/144][FanVercauteren2012]
* [Paterson–Stockmeyer, SIAM J. Comput. 1973][PatersonStockmeyer1973]
* [Shamir, CACM 1979][Shamir1979]
* [Shoup, EUROCRYPT 2000][Shoup2000Threshold]
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS Turing.MultiTapeTM

/-! ### 1. Share Records and Native Pipeline Definitions -/

/-- Single party's collective public-key and 2-round relinearization-key share bundle. -/
@[ext]
structure CollectiveRkgParty where
  /-- Public-key share `pk_i`. -/
  pkShare : List ℕ × List ℕ
  /-- Additive secret-key share `s_i` in canonical residue form modulo `q`. -/
  secret : List ℕ
  /-- Round-1 ephemeral polynomial vector `u_i` (length `ℓ`). -/
  u : List (List ℕ)
  /-- Round-1 mask error vector `e₀_i` (length `ℓ`). -/
  e0 : List (List ℕ)
  /-- Round-1 body error vector `e₁_i` (length `ℓ`). -/
  e1 : List (List ℕ)
  /-- Round-2 ephemeral polynomial vector `r_i` (length `ℓ`). -/
  r : List (List ℕ)
  /-- Round-2 mask error vector `e₂_i` (length `ℓ`). -/
  e2 : List (List ℕ)
  /-- Round-2 body error vector `e₃_i` (length `ℓ`). -/
  e3 : List (List ℕ)
deriving DecidableEq

/-- Binary encoding of `CollectiveRkgParty`. -/
enc_structure encCollectiveRkgParty : CollectiveRkgParty where
  pkShare : encCtResidues, secret : (encList encNat),
    u : encPolyVecResidues, e0 : encPolyVecResidues, e1 : encPolyVecResidues,
    r : encPolyVecResidues, e2 : encPolyVecResidues, e3 : encPolyVecResidues

/-- Full collective public-key and 2-round relinearization-key input bundle. -/
@[ext]
structure CollectiveRkgShares where
  /-- Common CRS mask polynomial `a`. -/
  a : List ℕ
  /-- Per-party share bundles (length `n`). -/
  parties : List CollectiveRkgParty
deriving DecidableEq

/-- Binary encoding of `CollectiveRkgShares`. -/
enc_structure encCollectiveRkgShares : CollectiveRkgShares where
  a : (encList encNat), parties : (encList encCollectiveRkgParty)

/-- Canonical residue-list projection of algebraic collective-PK and 2-round RKG inputs into
`CollectiveRkgShares`. -/
@[expose] def collectiveRkgSharesResidues {d q ℓ n : ℕ}
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) : CollectiveRkgShares where
  a := polyResidues a.coeffs
  parties := List.ofFn fun i =>
    { pkShare := ctResidues (pkShares i)
      secret := polyResidues (s i).coeffs
      u := List.ofFn fun j => polyResidues (u i j).coeffs
      e0 := List.ofFn fun j => polyResidues (e₀ i j).coeffs
      e1 := List.ofFn fun j => polyResidues (e₁ i j).coeffs
      r := List.ofFn fun j => polyResidues (r i j).coeffs
      e2 := List.ofFn fun j => polyResidues (e₂ i j).coeffs
      e3 := List.ofFn fun j => polyResidues (e₃ i j).coeffs }

/-- Native 1-round `collectivePK` plus 2-round collective `RKG` relinearization key builder,
reusing `collectivePKResidues`, `rkgRound1ShareResidues`, `rkgRound2ShareResidues`, and
`sumKeySwitchKeysResidues`. -/
@[expose] def collectiveRkgKeyResidues (d q ℓ η b : ℕ) (shares : CollectiveRkgShares) :
    List (List ℕ × List ℕ) :=
  let pk := collectivePKResidues d q shares.a (shares.parties.map CollectiveRkgParty.pkShare)
  let r1 := shares.parties.map fun p =>
    rkgRound1ShareResidues d q η b pk p.secret p.u p.e0 p.e1
  let h0 := sumKeySwitchKeysResidues d q ℓ r1
  let r2 := shares.parties.map fun p =>
    rkgRound2ShareResidues d q η pk h0 p.secret p.r p.e2 p.e3
  sumKeySwitchKeysResidues d q ℓ r2

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = t`), `BGV.bgvLt`, and
1-round additive `n`-of-`n` `bgvDecrypt` pipeline. -/
@[expose] def thresholdRkgBgvLtDecryptResidues (d t q ℓ b : ℕ) (shares : CollectiveRkgShares)
    (ctA ctB : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ t b shares
  let ct := BGV.bgvLtResidues d t q b ℓ rlk ctA ctB
  bgvDecryptResidues d t q ct
    (additivePartialsZip d q (t : ℤ) ct (shares.parties.map CollectiveRkgParty.secret) e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvLt`, and
1-round additive `n`-of-`n` `bfvDecrypt` pipeline. -/
@[expose] def thresholdRkgBfvLtDecryptResidues (d t q ℓ b : ℕ) (shares : CollectiveRkgShares)
    (ctA ctB : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ct := BFV.bfvLtResidues d t q b ℓ rlk ctA ctB
  bfvDecryptResidues d t q ct
    (additivePartialsZip d q 1 ct (shares.parties.map CollectiveRkgParty.secret) e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = t`),
`BGV.bgvPolyEvalBSGS`, and 1-round additive `n`-of-`n` `bgvDecrypt` pipeline. -/
@[expose] def thresholdRkgBgvPolyEvalBSGSDecryptResidues (d t q ℓ b : ℕ)
    (shares : CollectiveRkgShares) (blocks : List (List ℤ)) (ct : List ℕ × List ℕ)
    (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ t b shares
  let ctOut := BGV.bgvPolyEvalBSGSResidues d q b ℓ rlk blocks ct
  bgvDecryptResidues d t q ctOut
    (additivePartialsZip d q (t : ℤ) ctOut (shares.parties.map CollectiveRkgParty.secret) e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`),
`BFV.bfvPolyEvalBSGS`, and 1-round additive `n`-of-`n` `bfvDecrypt` pipeline. -/
@[expose] def thresholdRkgBfvPolyEvalBSGSDecryptResidues (d t q ℓ b : ℕ)
    (shares : CollectiveRkgShares) (blocks : List (List ℤ)) (ct : List ℕ × List ℕ)
    (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ctOut := BFV.bfvPolyEvalBSGSResidues d t q b ℓ rlk blocks ct
  bfvDecryptResidues d t q ctOut
    (additivePartialsZip d q 1 ctOut (shares.parties.map CollectiveRkgParty.secret) e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = t`), `BGV.bgvLt`, and
1-round Shamir `(k + 1)`-of-`n` `shamirBgvDecrypt` pipeline using independent `shamirShares` for
the decryption partials. -/
@[expose] def shamirRkgBgvLtDecryptResidues (d t q ℓ b n : ℕ) (coalition : List ℕ)
    (shares : CollectiveRkgShares) (shamirShares : List (List ℕ))
    (ctA ctB : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ t b shares
  let ct := BGV.bgvLtResidues d t q b ℓ rlk ctA ctB
  shamirBgvDecryptResidues d t q n coalition ct
    (shamirPartialsZip d q n (t : ℤ) ct shamirShares e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvLt`, and
1-round Shamir `(k + 1)`-of-`n` `shamirBfvDecrypt` pipeline using independent `shamirShares` for
the decryption partials. -/
@[expose] def shamirRkgBfvLtDecryptResidues (d t q ℓ b n : ℕ) (coalition : List ℕ)
    (shares : CollectiveRkgShares) (shamirShares : List (List ℕ))
    (ctA ctB : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ct := BFV.bfvLtResidues d t q b ℓ rlk ctA ctB
  shamirBfvDecryptResidues d t q n coalition ct (shamirPartialsZip d q n 1 ct shamirShares e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = t`),
`BGV.bgvPolyEvalBSGS`, and 1-round Shamir `(k + 1)`-of-`n` `shamirBgvDecrypt` pipeline using
independent `shamirShares` for the decryption partials. -/
@[expose] def shamirRkgBgvPolyEvalBSGSDecryptResidues (d t q ℓ b n : ℕ) (coalition : List ℕ)
    (shares : CollectiveRkgShares) (shamirShares : List (List ℕ))
    (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ t b shares
  let ctOut := BGV.bgvPolyEvalBSGSResidues d q b ℓ rlk blocks ct
  shamirBgvDecryptResidues d t q n coalition ctOut
    (shamirPartialsZip d q n (t : ℤ) ctOut shamirShares e_sm)

/-- Native end-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`),
`BFV.bfvPolyEvalBSGS`, and 1-round Shamir `(k + 1)`-of-`n` `shamirBfvDecrypt` pipeline using
independent `shamirShares` for the decryption partials. -/
@[expose] def shamirRkgBfvPolyEvalBSGSDecryptResidues (d t q ℓ b n : ℕ) (coalition : List ℕ)
    (shares : CollectiveRkgShares) (shamirShares : List (List ℕ))
    (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ctOut := BFV.bfvPolyEvalBSGSResidues d t q b ℓ rlk blocks ct
  shamirBfvDecryptResidues d t q n coalition ctOut
    (shamirPartialsZip d q n 1 ctOut shamirShares e_sm)

/-! ### 2. Exact Semantic Equivalences -/

/-- `collectiveRkgKeyResidues` agrees with `kskResidues` of the 1-round `collectivePK` and
2-round collective `RKG` relinearization key whenever `d ≠ 0 → ℓ ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem collectiveRkgKeyResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → n ≠ 0 → 0 < q)
    (η b : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share η b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share η pk h0 (s i) (r i) (e₂ i) (e₃ i)
    collectiveRkgKeyResidues d q ℓ η b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃) =
      kskResidues rlk := by
  intro pk h0 rlk
  by_cases hℓ : ℓ = 0
  · subst hℓ
    dsimp only [collectiveRkgKeyResidues, sumKeySwitchKeysResidues]
    have h0l : ∀ (xs : List (List (List ℕ × List ℕ))),
        xs.foldl (fun a sh => (a.zip sh).map fun x => ctAddResidues q x.1 x.2)
          (List.replicate 0 (List.replicate d 0, List.replicate d 0)) = [] :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
    rw [h0l]
    simp [kskResidues]
  · have hpk : collectivePKResidues d q (polyResidues a.coeffs)
        (List.ofFn fun i => ctResidues (pkShares i)) = ctResidues pk :=
      collectivePKResidues_eq (fun hd hn => hq hd hℓ (by omega)) a pkShares
    have hr1 : (List.ofFn fun i : Fin n =>
        rkgRound1ShareResidues d q η b (ctResidues pk) (polyResidues (s i).coeffs)
          (List.ofFn fun j => polyResidues (u i j).coeffs)
          (List.ofFn fun j => polyResidues (e₀ i j).coeffs)
          (List.ofFn fun j => polyResidues (e₁ i j).coeffs)) =
        kskFamilyResidues fun i => rkgRound1Share η b pk (s i) (u i) (e₀ i) (e₁ i) :=
      congrArg List.ofFn <| funext fun i =>
        rkgRound1ShareResidues_eq (fun hd _ => hq hd hℓ (Fin.pos i).ne') η b pk
          (s i) (u i) (e₀ i) (e₁ i)
    have hh0 : sumKeySwitchKeysResidues d q ℓ
        (kskFamilyResidues fun i : Fin n =>
          rkgRound1Share η b pk (s i) (u i) (e₀ i) (e₁ i)) = kskResidues h0 :=
      sumKeySwitchKeysResidues_eq (fun hd _ hn => hq hd hℓ (by omega)) _
    have hr2 : (List.ofFn fun i : Fin n =>
        rkgRound2ShareResidues d q η (ctResidues pk) (kskResidues h0)
          (polyResidues (s i).coeffs)
          (List.ofFn fun j => polyResidues (r i j).coeffs)
          (List.ofFn fun j => polyResidues (e₂ i j).coeffs)
          (List.ofFn fun j => polyResidues (e₃ i j).coeffs)) =
        kskFamilyResidues fun i => rkgRound2Share η pk h0 (s i) (r i) (e₂ i) (e₃ i) :=
      congrArg List.ofFn <| funext fun i =>
        rkgRound2ShareResidues_eq (fun hd _ => hq hd hℓ (Fin.pos i).ne') η pk h0
          (s i) (r i) (e₂ i) (e₃ i)
    dsimp only [collectiveRkgKeyResidues, collectiveRkgSharesResidues]
    simp only [List.map_ofFn, Function.comp_def, hpk, hr1, hh0, hr2]
    exact sumKeySwitchKeysResidues_eq (fun hd _ hn => hq hd hℓ (by omega)) _

private theorem bgvLt_eq_zero_of_two {d q ℓ : ℕ} (b : ℕ)
    (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q) :
    BGV.bgvLt 2 b ℓ rlk ctA ctB = 0 := by
  have hval : ((2 : ZMod 2)⁻¹).valMinAbs = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, ZMod.inv_zero, ZMod.valMinAbs_zero]
  simp only [BGV.bgvLt, hval, BGV.bgvScalarMul, Int.cast_zero, materializeCiphertext_eq]
  exact Ciphertext.ext (by simp [Ciphertext.mask_smul]) (by simp [Ciphertext.body_smul])

private theorem bgvLt_eq_zero_one_of_zero {d q ℓ : ℕ} (b : ℕ)
    (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q) :
    BGV.bgvLt 0 b ℓ rlk ctA ctB = ⟨0, 1⟩ := by
  simp only [BGV.bgvLt, BGV.bgvSign, BGV.bgvOddSum, BGV.bgvPow, BGV.bgvScalarMul,
    materializeCiphertext_eq, Nat.zero_sub, Nat.zero_div,
    show ((2 : ZMod 0)⁻¹).valMinAbs = 1 from rfl, Int.cast_one]
  exact Ciphertext.ext (by simp) (by simp)

private theorem ctResidues_zero_one (d q : ℕ) :
    ctResidues (⟨0, 1⟩ : Ciphertext d q) =
      (List.replicate d 0, (ctResidues (⟨0, 1⟩ : Ciphertext d q)).2) :=
  Prod.ext (by simp [ctResidues, polyResidues]) rfl

private theorem bgvDecrypt_t_q0 {d t : ℕ} (z : Negacyclic ℤ d) :
    BGV.decrypt t 0 ⟨0, castPoly (q := 0) ((t : ℤ) • z)⟩ = 0 := by
  ext i
  simp only [BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul]
  change ((((t : ℤ) * z.coeffs i) : ℤ) : ZMod t) = 0
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private theorem shamirBgvDecrypt_t_q0 {d t n : ℕ} (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (sh : Fin n → Negacyclic (ZMod 0) d) (e_sm : Fin n → Negacyclic ℤ d) :
    shamirBgvDecrypt t hcop S 0 (fun i => shamirPartial n (t : ℤ) 0 (sh i) (e_sm i)) = 0 := by
  have hsum : shamirCombine S 0 (fun i => shamirPartial n (t : ℤ) 0 (sh i) (e_sm i)) =
      castPoly (q := 0) ((t : ℤ) •
        (-∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i)) := by
    simp only [shamirCombine, combine, shamirPartial, partialScaled,
      Ciphertext.mask_zero, Ciphertext.body_zero, smul_zero, zero_mul, zero_add,
      zero_sub, map_neg, map_sum, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm (t : ℤ), map_zsmul]
    rfl
  dsimp only [shamirBgvDecrypt]
  rw [hsum, bgvDecrypt_t_q0 (-∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i),
    smul_zero]

private theorem bgvDecrypt_univ_t_q0 {d t n : ℕ} (s : Fin n → Negacyclic (ZMod 0) d)
    (e_sm : Fin n → Negacyclic ℤ d) :
    bgvDecrypt t Finset.univ 0 (fun i => bgvPartial t 0 (s i) (e_sm i)) = 0 := by
  have hsum : combine Finset.univ (0 : Ciphertext d 0) (fun i => bgvPartial t 0 (s i) (e_sm i)) =
      castPoly (q := 0) ((t : ℤ) • (-∑ i : Fin n, e_sm i)) := by
    simp [combine, bgvPartial, map_neg, map_sum, Finset.mul_sum]
  simpa [bgvDecrypt, hsum, map_ofNat] using bgvDecrypt_t_q0 (t := t) (-∑ i : Fin n, e_sm i)

private theorem bgvLtResidues_eq_of_le_two {d t q b ℓ : ℕ} (ht : t ≤ 2)
    (rlk : List (List ℕ × List ℕ)) (ctA ctB : Ciphertext d q) :
    BGV.bgvLtResidues d t q b ℓ rlk (ctResidues ctA) (ctResidues ctB) =
      ctResidues (BGV.bgvLt t b ℓ ⟨fun _ => 0⟩ ctA ctB) := by
  have hpow : ∀ n ≤ 1, ∀ oneCt m1 m2 ct,
      ctPowWithResidues d q oneCt m1 ct n = ctPowWithResidues d q oneCt m2 ct n := by
    intro n hn oneCt m1 m2 ct
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;>
      simp [ctPowWithResidues]
  have hrlk : BGV.bgvLtResidues d t q b ℓ rlk (ctResidues ctA) (ctResidues ctB) =
      BGV.bgvLtResidues d t q b ℓ (kskResidues (⟨fun _ => 0⟩ : KeySwitchKey d q ℓ))
        (ctResidues ctA) (ctResidues ctB) := by
    dsimp only [BGV.bgvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues]
    simp only [show (t - 1) / 2 = 0 by omega, List.range_zero, List.foldl_nil]
    rw [hpow (t - 1) (by omega) _ _ (mulRelinResidues d q b ℓ _)]
  rw [hrlk]
  exact BGV.bgvLtResidues_eq _ ctA ctB (fun _ h3 => absurd h3 (by omega))

private theorem combineResidues_q0_zero_body (d : ℕ) (ct1 : List ℕ) (partials : List (List ℕ))
    (hpartials : ∀ p ∈ partials, p.length = d) :
    combineResidues d 0 (ct1, List.replicate d 0) partials = List.replicate d 0 := by
  have hlen := length_foldl_addResidues 0 d partials (List.replicate d 0) (by simp) hpartials
  have hpad := padResidues_eq_replicate_zero d 0 (List.replicate d 0)
    fun _ h => List.eq_of_mem_replicate h
  refine List.ext_getElem (by
    simp only [combineResidues, subResidues, hpad, List.length_map, List.length_zip,
      List.length_replicate, hlen, min_self]) fun _ _ _ => ?_
  simp only [combineResidues, subResidues, hpad, List.getElem_map, List.getElem_zip,
    List.getElem_replicate, Nat.cast_zero, Int.emod_zero, zero_sub]
  exact Int.toNat_of_nonpos (by omega)

private theorem length_partialScaledResidues (d q : ℕ) (scale : ℤ) (ct : List ℕ × List ℕ)
    (s : List ℕ) (e : List ℤ) :
    (partialScaledResidues d q scale ct s e).length = d := by
  simp only [partialScaledResidues, addResidues, negacyclicMulResidues, List.length_map,
    List.length_zip, List.length_append, List.length_replicate, List.length_range]
  omega

private theorem bgvDecryptResidues_q0_zero_body (d t : ℕ) (partials : List (List ℕ))
    (hpartials : ∀ p ∈ partials, p.length = d) :
    bgvDecryptResidues d t 0 (List.replicate d 0, List.replicate d 0) partials =
      List.replicate d 0 := by
  have hzero := BGV.bgvDecryptResidues_zero_ct (d := d) (t := t) (q := 0) 0
  have h0 : polyResidues (0 : Negacyclic (ZMod 0) d).coeffs = List.replicate d 0 := by
    simp [polyResidues]
  rw [ctResidues_zero, h0, show polyResidues (BGV.decrypt t (0 : Negacyclic (ZMod 0) d) 0).coeffs =
      List.replicate d 0 from
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      cases t with
      | zero => simp [polyResidues, BGV.decrypt, Ciphertext.phase, castPoly]
      | succ n =>
        simp only [polyResidues, BGV.decrypt, Ciphertext.phase, castPoly, coeffs_mapPoly,
          Int.coe_castRingHom, coeffs_centerLiftPoly, Ciphertext.body_zero, Ciphertext.mask_zero,
          zero_mul, sub_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.valMinAbs_zero,
          Int.cast_zero, ZMod.val_zero, List.getElem_ofFn, List.getElem_replicate]] at hzero
  rw [bgvDecryptResidues, combineResidues_q0_zero_body d (List.replicate d 0) partials hpartials]
  exact hzero

private theorem shamirBgvDecryptResidues_q0_zero_body (d t n : ℕ) (coalition : List ℕ)
    (partials : List (List ℕ)) :
    shamirBgvDecryptResidues d t 0 n coalition (List.replicate d 0, List.replicate d 0)
      partials = List.replicate d 0 := by
  have hlsLen : (lagrangeSumResidues d 0 n coalition partials).length = d :=
    length_foldl_addResidues 0 d _ _ (by simp) fun l hl => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      simp [scaleResidues, padResidues]
  have hpad := padResidues_eq_replicate_zero d 0 (List.replicate d 0)
    fun _ h => List.eq_of_mem_replicate h
  have hsc : scaleResidues 0 (Nat.factorial n ^ 2 % 0) (List.replicate d 0) =
      List.replicate d 0 :=
    List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
  have hcomb0 : shamirCombineResidues d 0 n coalition
      (List.replicate d 0, List.replicate d 0) partials = List.replicate d 0 := by
    rw [shamirCombineResidues, hpad, hsc]
    exact combineResidues_q0_zero_body d [] _ fun p hp => by
      simp only [List.mem_singleton] at hp
      exact hp ▸ hlsLen
  have hzero := bgvDecryptResidues_q0_zero_body d t [] (by simp)
  rw [bgvDecryptResidues, combineResidues, hpad, List.foldl_nil,
    subResidues_replicate_zero] at hzero
  rw [shamirBgvDecryptResidues, hcomb0, hzero]
  exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]

private theorem partialScaledResidues_zero_scale (d q : ℕ) (ctB : List ℕ) (s : List ℕ)
    (e : List ℤ) :
    partialScaledResidues d q 0 (List.replicate d 0, ctB) s e = List.replicate d 0 := by
  have hpad0 := padResidues_eq_replicate_zero d q (List.replicate d 0)
    fun _ h => List.eq_of_mem_replicate h
  have hmul0 := negacyclicMulResidues_zero_of_or d q (List.replicate d 0) (padResidues d q s)
    (Or.inl fun _ h => List.eq_of_mem_replicate h)
  refine List.ext_getElem ?_ fun i hi _ => ?_
  · simp only [partialScaledResidues, hpad0, hmul0, addResidues, zero_mul, Int.zero_emod,
      Int.toNat_zero, List.map_const', List.length_map, List.length_zip, List.length_append,
      List.length_replicate]
    omega
  · simp only [partialScaledResidues, hpad0, hmul0, addResidues, zero_mul, Int.zero_emod,
      Int.toNat_zero, List.map_const', List.getElem_map, List.getElem_zip, List.getElem_replicate,
      zero_add]
    rw [List.getElem_append]
    split_ifs <;> simp

private theorem lagrangeSumResidues_zero_mask (d q n : ℕ) (coalition : List ℕ)
    (ctB : List ℕ) (shares : List (List ℕ)) (e_sm : List (List ℤ)) :
    lagrangeSumResidues d q n coalition
        (shamirPartialsZip d q n 0 (List.replicate d 0, ctB) shares e_sm) =
      List.replicate d 0 :=
  foldl_addResidues_replicate_zero d q _ fun l hl => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    let ps := shamirPartialsZip d q n 0 (List.replicate d 0, ctB) shares e_sm
    have hget : padResidues d q (ps.getD (min i n) []) = List.replicate d 0 :=
      padResidues_eq_replicate_zero d q _ fun r hr => by
        by_cases hlt : min i n < ps.length
        · obtain ⟨p, _, hp⟩ := List.mem_map.mp (List.getElem_mem hlt)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            ← hp, shamirPartialResidues, partialScaledResidues_zero_scale] at hr
          exact List.eq_of_mem_replicate hr
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hr
          exact absurd hr List.not_mem_nil
    rw [hget]
    exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]

private theorem bfvDecryptResidues_rkg_eq {d t q ℓ n : ℕ} (hq : 0 < q)
    (ct : Ciphertext d q) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (e_sm : Fin n → Negacyclic ℤ d) :
    bfvDecryptResidues d t q (ctResidues ct)
        (additivePartialsZip d q 1 (ctResidues ct)
          ((collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃).parties.map
            CollectiveRkgParty.secret)
          (List.ofFn fun i => List.ofFn (e_sm i).coeffs)) =
      polyResidues (bfvDecrypt t Finset.univ ct
        fun i => bfvPartial ct (s i) (e_sm i)).coeffs := by
  have hs : (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃).parties.map
      CollectiveRkgParty.secret = List.ofFn fun i => polyResidues (s i).coeffs := by
    simp only [collectiveRkgSharesResidues, List.map_ofFn]
    rfl
  rw [hs, additivePartialsZip_eq 1 (fun _ _ _ => hq) ct s e_sm]
  have hpart : (fun i => polyResidues (partialScaled 1 ct (s i) (e_sm i)).coeffs) =
      fun i => polyResidues (bfvPartial ct (s i) (e_sm i)).coeffs :=
    funext fun i => by simp [bfvPartial, partialScaled]
  rw [hpart]
  exact bfvDecryptResidues_eq (t := t) ct fun i => bfvPartial ct (s i) (e_sm i)

/-- `thresholdRkgBgvLtDecryptResidues` agrees with the algebraic 1-round `collectivePK`, 2-round
collective `RKG` (`η = t`), `BGV.bgvLt`, and additive `n`-of-`n` `bgvDecrypt` pipeline whenever
`d ≠ 0 → 3 ≤ t → 0 < q`. -/
theorem thresholdRkgBgvLtDecryptResidues_eq {d t q ℓ n : ℕ}
    (hq : d ≠ 0 → 3 ≤ t → 0 < q)
    (b : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (ctA ctB : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (s i) (r i) (e₂ i) (e₃ i)
    let ct := BGV.bgvLt t b ℓ rlk ctA ctB
    thresholdRkgBgvLtDecryptResidues d t q ℓ b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃)
        (ctResidues ctA) (ctResidues ctB) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t Finset.univ ct
        fun i => bgvPartial t ct (s i) (e_sm i)).coeffs := by
  intro pk h0 rlk ct
  by_cases hd : d = 0
  · subst hd
    simp [thresholdRkgBgvLtDecryptResidues, bgvDecryptResidues, BGV.bgvDecryptResidues,
      combineResidues, subResidues, padResidues, polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      dsimp only [thresholdRkgBgvLtDecryptResidues, bgvDecryptResidues]
      rw [BGV.bgvDecryptResidues_t_one]
      exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases ht0 : t = 0
      · subst ht0
        have hres0 := bgvDecryptResidues_eq (d := d) (t := 0) (q := q) (k := 0)
          (fun _ _ h => absurd h (by decide)) ⟨0, 1⟩ Fin.elim0
        dsimp only [thresholdRkgBgvLtDecryptResidues]
        rw [bgvLtResidues_eq_of_le_two (by decide), bgvLt_eq_zero_one_of_zero, ctResidues_zero_one,
          Nat.cast_zero, bgvDecryptResidues, combineResidues,
          foldl_addResidues_replicate_zero d q _ fun l hl => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
            exact partialScaledResidues_zero_scale d q _ _ p.2,
          ← show bgvDecryptResidues d 0 q (ctResidues (⟨0, 1⟩ : Ciphertext d q))
            (List.ofFn fun i : Fin 0 => polyResidues (Fin.elim0 i : Negacyclic (ZMod q) d).coeffs) =
            BGV.bgvDecryptResidues d 0 q (List.replicate d 0)
              (List.replicate d 0, subResidues q
                (padResidues d q (ctResidues (⟨0, 1⟩ : Ciphertext d q)).2)
                (List.replicate d 0)) by
              simp only [bgvDecryptResidues, combineResidues, List.ofFn_zero, List.foldl_nil],
            hres0]
        have hct1 : ct = ⟨0, 1⟩ := bgvLt_eq_zero_one_of_zero b rlk ctA ctB
        rw [hct1]
        simp only [bgvDecrypt, combine, bgvPartial, zero_mul, zero_add, BGV.decrypt,
          Ciphertext.phase, mul_zero, sub_zero]
        congr 4
        simp
      · by_cases hq0 : q = 0
        · subst hq0
          have ht2 : t = 2 := by
            by_contra h
            exact Nat.lt_irrefl 0 (hq hd (by omega))
          subst ht2
          dsimp only [thresholdRkgBgvLtDecryptResidues]
          rw [bgvLtResidues_eq_of_le_two (by decide), bgvLt_eq_zero_of_two, ctResidues_zero,
            bgvDecryptResidues_q0_zero_body d 2 _ fun p hp => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
              exact length_partialScaledResidues d 0 ((2 : ℕ) : ℤ) _ _ _,
            show ct = 0 from bgvLt_eq_zero_of_two b rlk ctA ctB, bgvDecrypt_univ_t_q0]
          simp [polyResidues]
        · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
          dsimp only [thresholdRkgBgvLtDecryptResidues]
          rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) t b a pkShares s u e₀ e₁ r e₂ e₃,
            BGV.bgvLtResidues_eq rlk ctA ctB (fun _ _ => hpos),
            show (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃).parties.map
              CollectiveRkgParty.secret = List.ofFn fun i => polyResidues (s i).coeffs by
                simp only [collectiveRkgSharesResidues, List.map_ofFn]
                rfl,
            additivePartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ct s e_sm]
          exact bgvDecryptResidues_eq (fun _ _ _ => hpos) ct _

/-- Unconditional agreement between `thresholdRkgBfvLtDecryptResidues` and the algebraic 1-round
`collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvLt`, and additive `n`-of-`n`
`bfvDecrypt` pipeline (for all `d, t, q, ℓ, b, n : ℕ`, including `q = 0`). -/
theorem thresholdRkgBfvLtDecryptResidues_eq {d t q ℓ n : ℕ} (b : ℕ)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (ctA ctB : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (s i) (r i) (e₂ i) (e₃ i)
    let ct := BFV.bfvLt t b ℓ rlk ctA ctB
    thresholdRkgBfvLtDecryptResidues d t q ℓ b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃)
        (ctResidues ctA) (ctResidues ctB) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t Finset.univ ct
        fun i => bfvPartial ct (s i) (e_sm i)).coeffs := by
  intro pk h0 rlk ct
  by_cases hq0 : q = 0
  · subst hq0
    dsimp only [thresholdRkgBfvLtDecryptResidues, bfvDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide))]
    simp [bfvDecrypt, BFV.decrypt, ZMod.modulusSwitch, polyResidues]
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
    dsimp only [thresholdRkgBfvLtDecryptResidues]
    rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) 1 b a pkShares s u e₀ e₁ r e₂ e₃,
      BFV.bfvLtResidues_eq rlk ctA ctB (fun _ _ _ => hpos)]
    exact bfvDecryptResidues_rkg_eq hpos ct a pkShares s u e₀ e₁ r e₂ e₃ e_sm

/-- `thresholdRkgBgvPolyEvalBSGSDecryptResidues` agrees with the algebraic 1-round `collectivePK`,
2-round collective `RKG` (`η = t`), `BGV.bgvPolyEvalBSGS`, and additive `n`-of-`n` `bgvDecrypt`
pipeline whenever `d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q`. -/
theorem thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq {d t q ℓ n : ℕ}
    (b k r : ℕ) (hq : d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (cs : ℕ → ℤ) (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r cs ct
    thresholdRkgBgvPolyEvalBSGSDecryptResidues d t q ℓ b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (bsgsCoeffBlocks k r cs) (ctResidues ct) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t Finset.univ ctOut
        fun i => bgvPartial t ctOut (s i) (e_sm i)).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hd : d = 0
  · subst hd
    simp [thresholdRkgBgvPolyEvalBSGSDecryptResidues, bgvDecryptResidues, BGV.bgvDecryptResidues,
      combineResidues, subResidues, padResidues, polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      dsimp only [thresholdRkgBgvPolyEvalBSGSDecryptResidues, bgvDecryptResidues]
      rw [BGV.bgvDecryptResidues_t_one]
      exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases hq0 : q = 0
      · subst hq0
        have hk : k = 0 := by
          by_contra h
          exact Nat.lt_irrefl 0 (hq hd ht1 h)
        subst hk
        dsimp only [thresholdRkgBgvPolyEvalBSGSDecryptResidues]
        rw [show BGV.bgvPolyEvalBSGSResidues d 0 b ℓ _ (bsgsCoeffBlocks 0 r cs) (ctResidues ct) =
            (List.replicate d 0, List.replicate d 0) by
              simp [BGV.bgvPolyEvalBSGSResidues, polyEvalBSGSWithResidues, bsgsCoeffBlocks],
          bgvDecryptResidues_q0_zero_body d t _ fun p hp => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
            exact length_partialScaledResidues d 0 (t : ℤ) _ _ _,
          show ctOut = 0 by simp [ctOut, BGV.bgvPolyEvalBSGS_eq, polyEvalBSGSWith],
          bgvDecrypt_univ_t_q0]
        simp [polyResidues]
      · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
        dsimp only [thresholdRkgBgvPolyEvalBSGSDecryptResidues]
        rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) t b a pkShares s u e₀ e₁ rr e₂ e₃,
          BGV.bgvPolyEvalBSGSResidues_eq b k r (fun _ _ => hpos) rlk cs ct,
          show (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃).parties.map
            CollectiveRkgParty.secret = List.ofFn fun i => polyResidues (s i).coeffs by
              simp only [collectiveRkgSharesResidues, List.map_ofFn]
              rfl,
          additivePartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut s e_sm]
        exact bgvDecryptResidues_eq (fun _ _ _ => hpos) ctOut _

/-- Unconditional agreement between `thresholdRkgBfvPolyEvalBSGSDecryptResidues` and the algebraic
1-round `collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvPolyEvalBSGS`, and additive
`n`-of-`n` `bfvDecrypt` pipeline (for all `d, t, q, ℓ, b, n, k, r : ℕ`, including `q = 0`). -/
theorem thresholdRkgBfvPolyEvalBSGSDecryptResidues_eq {d t q ℓ n : ℕ}
    (b k r : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (cs : ℕ → ℤ) (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r cs ct
    thresholdRkgBfvPolyEvalBSGSDecryptResidues d t q ℓ b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (bsgsCoeffBlocks k r cs) (ctResidues ct) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t Finset.univ ctOut
        fun i => bfvPartial ctOut (s i) (e_sm i)).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hq0 : q = 0
  · subst hq0
    dsimp only [thresholdRkgBfvPolyEvalBSGSDecryptResidues, bfvDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide))]
    simp [bfvDecrypt, BFV.decrypt, ZMod.modulusSwitch, polyResidues]
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
    dsimp only [thresholdRkgBfvPolyEvalBSGSDecryptResidues]
    rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) 1 b a pkShares s u e₀ e₁ rr e₂ e₃,
      BFV.bfvPolyEvalBSGSResidues_eq b k r (fun _ _ => hpos) rlk cs ct]
    exact bfvDecryptResidues_rkg_eq hpos ctOut a pkShares s u e₀ e₁ rr e₂ e₃ e_sm

/-- `shamirRkgBgvLtDecryptResidues` agrees with the algebraic 1-round `collectivePK`, 2-round
collective `RKG` (`η = t`), `BGV.bgvLt`, and Shamir `(k + 1)`-of-`n` `shamirBgvDecrypt` pipeline
for independent Shamir shares `sh` whenever `d ≠ 0 → 3 ≤ t → 0 < q` (coalition hypotheses gated
on `d ≠ 0 → 2 ≤ t` and `1 < q`). -/
theorem shamirRkgBgvLtDecryptResidues_eq {d t q ℓ n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : d ≠ 0 → 3 ≤ t → 0 < q)
    (hnodup : d ≠ 0 → 2 ≤ t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 2 ≤ t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 2 ≤ t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (b : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (sh : Fin n → Negacyclic (ZMod q) d)
    (ctA ctB : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (s i) (r i) (e₂ i) (e₃ i)
    let ct := BGV.bgvLt t b ℓ rlk ctA ctB
    shamirRkgBgvLtDecryptResidues d t q ℓ b n coalition
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃)
        (List.ofFn fun i => polyResidues (sh i).coeffs)
        (ctResidues ctA) (ctResidues ctB) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ct
        fun i => shamirPartial n (t : ℤ) ct (sh i) (e_sm i)).coeffs := by
  intro pk h0 rlk ct
  by_cases hd : d = 0
  · subst hd
    simp [shamirRkgBgvLtDecryptResidues, shamirBgvDecryptResidues, BGV.bgvDecryptResidues,
      shamirCombineResidues, combineResidues, subResidues, padResidues, scaleResidues,
      polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      dsimp only [shamirRkgBgvLtDecryptResidues, shamirBgvDecryptResidues]
      rw [BGV.bgvDecryptResidues_t_one]
      exact List.ext_getElem (by simp [scaleResidues, polyResidues]) fun _ _ _ => by
        simp [scaleResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases ht0 : t = 0
      · subst ht0
        have hres0 := shamirBgvDecryptResidues_eq hcop (d := d) (t := 0) (q := q) (n := n)
          (S := ∅) (coalition := []) (by simp) (by simp) (by simp) (by simp) ⟨0, 1⟩ (fun _ => 0)
        rw [shamirBgvDecryptResidues, shamirCombineResidues, show lagrangeSumResidues d q n []
          (List.ofFn fun _ : Fin n => polyResidues (0 : Negacyclic (ZMod q) d).coeffs) =
          List.replicate d 0 from rfl] at hres0
        dsimp only [shamirRkgBgvLtDecryptResidues]
        rw [bgvLtResidues_eq_of_le_two (by decide), bgvLt_eq_zero_one_of_zero, ctResidues_zero_one,
          Nat.cast_zero, shamirBgvDecryptResidues, shamirCombineResidues,
          lagrangeSumResidues_zero_mask, ← ctResidues_zero_one, hres0,
          show ct = ⟨0, 1⟩ from bgvLt_eq_zero_one_of_zero b rlk ctA ctB]
        simp only [shamirPartial, partialScaled, zero_mul, zero_smul, zero_add, map_zero,
          shamirBgvDecrypt, shamirCombine, combine, smul_zero, Finset.sum_const_zero,
          BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero]
      · by_cases hq0 : q = 0
        · subst hq0
          obtain rfl : t = 2 :=
            Classical.byContradiction fun h => Nat.lt_irrefl 0 (hq hd (by omega))
          dsimp only [shamirRkgBgvLtDecryptResidues]
          rw [bgvLtResidues_eq_of_le_two (by decide), bgvLt_eq_zero_of_two, ctResidues_zero,
            shamirBgvDecryptResidues_q0_zero_body,
            show ct = 0 from bgvLt_eq_zero_of_two b rlk ctA ctB, shamirBgvDecrypt_t_q0]
          simp [polyResidues]
        · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
          dsimp only [shamirRkgBgvLtDecryptResidues]
          rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) t b a pkShares s u e₀ e₁ r e₂ e₃,
            BGV.bgvLtResidues_eq rlk ctA ctB (fun _ _ => hpos),
            shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ct sh e_sm]
          exact shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
            (fun _ _ hgt1 hne => hnodup hd (by omega) hgt1 hne)
            (fun _ _ hgt1 hne => hbound hd (by omega) hgt1 hne)
            (fun _ _ _ => hS hd (by omega) (by omega)) ct _

/-- No-modulus-guard agreement between `shamirRkgBfvLtDecryptResidues` and the algebraic 1-round
`collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvLt`, and Shamir `(k + 1)`-of-`n`
`shamirBfvDecrypt` pipeline for independent Shamir shares `sh` (for all `d, t, q, ℓ, b, n : ℕ`,
including `q = 0`), with coalition hypotheses gated on `d ≠ 0 → 1 < t → 1 < q`. -/
theorem shamirRkgBfvLtDecryptResidues_eq {d t q ℓ n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (b : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (sh : Fin n → Negacyclic (ZMod q) d)
    (ctA ctB : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (s i) (r i) (e₂ i) (e₃ i)
    let ct := BFV.bfvLt t b ℓ rlk ctA ctB
    shamirRkgBfvLtDecryptResidues d t q ℓ b n coalition
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ r e₂ e₃)
        (List.ofFn fun i => polyResidues (sh i).coeffs)
        (ctResidues ctA) (ctResidues ctB) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ct
        fun i => shamirPartial n 1 ct (sh i) (e_sm i)).coeffs := by
  intro pk h0 rlk ct
  by_cases hq0 : q = 0
  · subst hq0
    dsimp only [shamirRkgBfvLtDecryptResidues, shamirBfvDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide))]
    simp [shamirBfvDecrypt, BFV.decrypt, ZMod.modulusSwitch, scaleResidues, polyResidues]
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
    dsimp only [shamirRkgBfvLtDecryptResidues]
    rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) 1 b a pkShares s u e₀ e₁ r e₂ e₃,
      BFV.bfvLtResidues_eq rlk ctA ctB (fun _ _ _ => hpos),
      shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ct sh e_sm]
    exact shamirBfvDecryptResidues_eq hcop hnodup hbound hS ct _

/-- `shamirRkgBgvPolyEvalBSGSDecryptResidues` agrees with the algebraic 1-round `collectivePK`,
2-round collective `RKG` (`η = t`), `BGV.bgvPolyEvalBSGS`, and Shamir `(k + 1)`-of-`n`
`shamirBgvDecrypt` pipeline for independent Shamir shares `sh` whenever
`d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q` (coalition hypotheses gated on `d ≠ 0 → t ≠ 1 → 1 < q`). -/
theorem shamirRkgBgvPolyEvalBSGSDecryptResidues_eq {d t q ℓ n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (b k r : ℕ) (hq : d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q)
    (hnodup : d ≠ 0 → t ≠ 1 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (sh : Fin n → Negacyclic (ZMod q) d)
    (cs : ℕ → ℤ) (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r cs ct
    shamirRkgBgvPolyEvalBSGSDecryptResidues d t q ℓ b n coalition
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (List.ofFn fun i => polyResidues (sh i).coeffs)
        (bsgsCoeffBlocks k r cs) (ctResidues ct) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ctOut
        fun i => shamirPartial n (t : ℤ) ctOut (sh i) (e_sm i)).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hd : d = 0
  · subst hd
    simp [shamirRkgBgvPolyEvalBSGSDecryptResidues, shamirBgvDecryptResidues,
      BGV.bgvDecryptResidues, shamirCombineResidues, combineResidues, subResidues, padResidues,
      scaleResidues, polyResidues]
  · by_cases ht1 : t = 1
    · subst ht1
      dsimp only [shamirRkgBgvPolyEvalBSGSDecryptResidues, shamirBgvDecryptResidues]
      rw [BGV.bgvDecryptResidues_t_one]
      exact List.ext_getElem (by simp [scaleResidues, polyResidues]) fun _ _ _ => by
        simp [scaleResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases hq0 : q = 0
      · subst hq0
        have hk : k = 0 := by
          by_contra h
          exact Nat.lt_irrefl 0 (hq hd ht1 h)
        subst hk
        dsimp only [shamirRkgBgvPolyEvalBSGSDecryptResidues]
        rw [show BGV.bgvPolyEvalBSGSResidues d 0 b ℓ _ (bsgsCoeffBlocks 0 r cs) (ctResidues ct) =
            (List.replicate d 0, List.replicate d 0) by
              simp [BGV.bgvPolyEvalBSGSResidues, polyEvalBSGSWithResidues, bsgsCoeffBlocks],
          shamirBgvDecryptResidues_q0_zero_body,
          show ctOut = 0 by simp [ctOut, BGV.bgvPolyEvalBSGS_eq, polyEvalBSGSWith],
          shamirBgvDecrypt_t_q0]
        simp [polyResidues]
      · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
        dsimp only [shamirRkgBgvPolyEvalBSGSDecryptResidues]
        rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) t b a pkShares s u e₀ e₁ rr e₂ e₃,
          BGV.bgvPolyEvalBSGSResidues_eq b k r (fun _ _ => hpos) rlk cs ct,
          shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut sh e_sm]
        exact shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
          (fun _ _ hgt1 hne => hnodup hd ht1 hgt1 hne)
          (fun _ _ hgt1 hne => hbound hd ht1 hgt1 hne)
          (fun _ _ _ => hS hd ht1 (by omega)) ctOut _

/-- No-modulus-guard agreement between `shamirRkgBfvPolyEvalBSGSDecryptResidues` and the algebraic
1-round `collectivePK`, 2-round collective `RKG` (`η = 1`), `BFV.bfvPolyEvalBSGS`, and Shamir
`(k + 1)`-of-`n` `shamirBfvDecrypt` pipeline for independent Shamir shares `sh` (for all
`d, t, q, ℓ, b, n, k, r : ℕ`, including `q = 0`), with coalition hypotheses gated on
`d ≠ 0 → 1 < t → 1 < q`. -/
theorem shamirRkgBfvPolyEvalBSGSDecryptResidues_eq {d t q ℓ n : ℕ} {coalition : List ℕ}
    {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (b k r : ℕ) (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (sh : Fin n → Negacyclic (ZMod q) d)
    (cs : ℕ → ℤ) (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r cs ct
    shamirRkgBfvPolyEvalBSGSDecryptResidues d t q ℓ b n coalition
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (List.ofFn fun i => polyResidues (sh i).coeffs)
        (bsgsCoeffBlocks k r cs) (ctResidues ct) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ctOut
        fun i => shamirPartial n 1 ctOut (sh i) (e_sm i)).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hq0 : q = 0
  · subst hq0
    dsimp only [shamirRkgBfvPolyEvalBSGSDecryptResidues, shamirBfvDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (by decide))]
    simp [shamirBfvDecrypt, BFV.decrypt, ZMod.modulusSwitch, scaleResidues, polyResidues]
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
    dsimp only [shamirRkgBfvPolyEvalBSGSDecryptResidues]
    rw [collectiveRkgKeyResidues_eq (fun _ _ _ => hpos) 1 b a pkShares s u e₀ e₁ rr e₂ e₃,
      BFV.bfvPolyEvalBSGSResidues_eq b k r (fun _ _ => hpos) rlk cs ct,
      shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ctOut sh e_sm]
    exact shamirBfvDecryptResidues_eq hcop hnodup hbound hS ctOut _

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

/-- `collectiveRkgKeyResidues` is computable in uniform polynomial time with unary `d` and `ℓ`,
and binary `q`, `η`, `b`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveRkgKeyResidues {α : Type} {enc : α ↪ List Bool}
    {d q ℓ η b : α → ℕ} {shares : α → CollectiveRkgShares}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hη : ComputableInPolyTime η enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares) :
    ComputableInPolyTime (fun x => collectiveRkgKeyResidues (d x) (q x) (ℓ x) (η x) (b x)
      (shares x)) enc encKeySwitchKeyResidues := by
  have hpk : ComputableInPolyTime (fun x => collectivePKResidues (d x) (q x) (shares x).a
      ((shares x).parties.map CollectiveRkgParty.pkShare)) enc encCtResidues := by realize_ppt
  have hr1 : ComputableInPolyTime (fun x => (shares x).parties.map fun p =>
      rkgRound1ShareResidues (d x) (q x) (η x) (b x) (collectivePKResidues (d x) (q x) (shares x).a
        ((shares x).parties.map CollectiveRkgParty.pkShare)) p.secret p.u p.e0 p.e1)
      enc (encList encKeySwitchKeyResidues) := by realize_ppt
  have hh0 : ComputableInPolyTime (fun x => sumKeySwitchKeysResidues (d x) (q x) (ℓ x)
      ((shares x).parties.map fun p => rkgRound1ShareResidues (d x) (q x) (η x) (b x)
        (collectivePKResidues (d x) (q x) (shares x).a
          ((shares x).parties.map CollectiveRkgParty.pkShare)) p.secret p.u p.e0 p.e1))
      enc encKeySwitchKeyResidues := by realize_ppt
  unfold collectiveRkgKeyResidues
  realize_ppt

/-- `thresholdRkgBgvLtDecryptResidues` is computable in uniform polynomial time with unary `d`,
`t`, and `ℓ`, and binary `q`, `b`, `shares`, `ctA`, `ctB`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdRkgBgvLtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ℓ b : α → ℕ} {shares : α → CollectiveRkgShares} {ctA ctB : α → List ℕ × List ℕ}
    {e_sm : α → List (List ℤ)} (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => thresholdRkgBgvLtDecryptResidues (d x) (t x) (q x) (ℓ x) (b x)
      (shares x) (ctA x) (ctB x) (e_sm x)) enc (encList encNat) := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  unfold thresholdRkgBgvLtDecryptResidues
  realize_ppt

/-- `thresholdRkgBfvLtDecryptResidues` is computable in uniform polynomial time with unary `d`,
`t`, and `ℓ`, and binary `q`, `b`, `shares`, `ctA`, `ctB`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdRkgBfvLtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ℓ b : α → ℕ} {shares : α → CollectiveRkgShares} {ctA ctB : α → List ℕ × List ℕ}
    {e_sm : α → List (List ℤ)} (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => thresholdRkgBfvLtDecryptResidues (d x) (t x) (q x) (ℓ x) (b x)
      (shares x) (ctA x) (ctB x) (e_sm x)) enc (encList encNat) := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  unfold thresholdRkgBfvLtDecryptResidues
  realize_ppt

/-- `thresholdRkgBgvPolyEvalBSGSDecryptResidues` is computable in uniform polynomial time with
unary `d` and `ℓ`, and binary `t`, `q`, `b`, `shares`, `blocks`, `ct`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdRkgBgvPolyEvalBSGSDecryptResidues {α : Type}
    {enc : α ↪ List Bool} {d t q ℓ b : α → ℕ} {shares : α → CollectiveRkgShares}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hblocks : ComputableInPolyTime blocks enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => thresholdRkgBgvPolyEvalBSGSDecryptResidues (d x) (t x) (q x)
      (ℓ x) (b x) (shares x) (blocks x) (ct x) (e_sm x)) enc (encList encNat) := by
  unfold thresholdRkgBgvPolyEvalBSGSDecryptResidues
  realize_ppt

/-- `thresholdRkgBfvPolyEvalBSGSDecryptResidues` is computable in uniform polynomial time with
unary `d` and `ℓ`, and binary `t`, `q`, `b`, `shares`, `blocks`, `ct`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdRkgBfvPolyEvalBSGSDecryptResidues {α : Type}
    {enc : α ↪ List Bool} {d t q ℓ b : α → ℕ} {shares : α → CollectiveRkgShares}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hblocks : ComputableInPolyTime blocks enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => thresholdRkgBfvPolyEvalBSGSDecryptResidues (d x) (t x) (q x)
      (ℓ x) (b x) (shares x) (blocks x) (ct x) (e_sm x)) enc (encList encNat) := by
  unfold thresholdRkgBfvPolyEvalBSGSDecryptResidues
  realize_ppt

/-- `shamirRkgBgvLtDecryptResidues` is computable in uniform polynomial time with unary `d`, `t`,
`ℓ`, and `n`, and binary `q`, `b`, `coalition`, `shares`, `shamirShares`, `ctA`, `ctB`, and
`e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRkgBgvLtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ℓ b n : α → ℕ} {coalition : α → List ℕ} {shares : α → CollectiveRkgShares}
    {shamirShares : α → List (List ℕ)} {ctA ctB : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hshm : ComputableInPolyTime shamirShares enc encPolyVecResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => shamirRkgBgvLtDecryptResidues (d x) (t x) (q x) (ℓ x) (b x)
      (n x) (coalition x) (shares x) (shamirShares x) (ctA x) (ctB x) (e_sm x))
      enc (encList encNat) := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  unfold shamirRkgBgvLtDecryptResidues
  realize_ppt

/-- `shamirRkgBfvLtDecryptResidues` is computable in uniform polynomial time with unary `d`, `t`,
`ℓ`, and `n`, and binary `q`, `b`, `coalition`, `shares`, `shamirShares`, `ctA`, `ctB`, and
`e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRkgBfvLtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ℓ b n : α → ℕ} {coalition : α → List ℕ} {shares : α → CollectiveRkgShares}
    {shamirShares : α → List (List ℕ)} {ctA ctB : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hshm : ComputableInPolyTime shamirShares enc encPolyVecResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => shamirRkgBfvLtDecryptResidues (d x) (t x) (q x) (ℓ x) (b x)
      (n x) (coalition x) (shares x) (shamirShares x) (ctA x) (ctB x) (e_sm x))
      enc (encList encNat) := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  unfold shamirRkgBfvLtDecryptResidues
  realize_ppt

/-- `shamirRkgBgvPolyEvalBSGSDecryptResidues` is computable in uniform polynomial time with unary
`d`, `ℓ`, and `n`, and binary `t`, `q`, `b`, `coalition`, `shares`, `shamirShares`, `blocks`, `ct`,
and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRkgBgvPolyEvalBSGSDecryptResidues
    {α : Type} {enc : α ↪ List Bool} {d t q ℓ b n : α → ℕ} {coalition : α → List ℕ}
    {shares : α → CollectiveRkgShares} {shamirShares : α → List (List ℕ)}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hshm : ComputableInPolyTime shamirShares enc encPolyVecResidues)
    (hblocks : ComputableInPolyTime blocks enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => shamirRkgBgvPolyEvalBSGSDecryptResidues (d x) (t x) (q x) (ℓ x)
      (b x) (n x) (coalition x) (shares x) (shamirShares x) (blocks x) (ct x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirRkgBgvPolyEvalBSGSDecryptResidues
  realize_ppt

/-- `shamirRkgBfvPolyEvalBSGSDecryptResidues` is computable in uniform polynomial time with unary
`d`, `ℓ`, and `n`, and binary `t`, `q`, `b`, `coalition`, `shares`, `shamirShares`, `blocks`, `ct`,
and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRkgBfvPolyEvalBSGSDecryptResidues
    {α : Type} {enc : α ↪ List Bool} {d t q ℓ b n : α → ℕ} {coalition : α → List ℕ}
    {shares : α → CollectiveRkgShares} {shamirShares : α → List (List ℕ)}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hshm : ComputableInPolyTime shamirShares enc encPolyVecResidues)
    (hblocks : ComputableInPolyTime blocks enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => shamirRkgBfvPolyEvalBSGSDecryptResidues (d x) (t x) (q x) (ℓ x)
      (b x) (n x) (coalition x) (shares x) (shamirShares x) (blocks x) (ct x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirRkgBfvPolyEvalBSGSDecryptResidues
  realize_ppt

/-! ### 4. Active, Boundary, and Guard-Separation Witnesses -/

section Witnesses

-- Shared active parameters: d = 2, t = 5, q = 37, ℓ = 2, b = 3, n = 2, k = 2, r = 1.
-- Shamir decryption shares `wSh` are chosen distinct from the additive RKG shares `wS`.
private def wShares : CollectiveRkgShares :=
  ⟨[3, 5],
   [⟨([2, 7], [4, 11]), [1, 2], [[3, 1], [2, 4]], [[1, 0], [0, 1]],
      [[2, 1], [1, 0]], [[1, 3], [2, 1]], [[0, 1], [1, 2]], [[1, 1], [2, 0]]⟩,
    ⟨([5, 1], [8, 3]), [3, 1], [[1, 2], [4, 1]], [[0, 2], [1, 1]],
      [[1, 0], [2, 2]], [[2, 1], [0, 3]], [[1, 0], [0, 1]], [[0, 2], [1, 1]]⟩]⟩

private def wA : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![3, 5]
private def wPkSVec : Vector (Ciphertext 2 37) 2 :=
  #v[⟨Negacyclic.ofCoeffs ![2, 7], Negacyclic.ofCoeffs ![4, 11]⟩,
     ⟨Negacyclic.ofCoeffs ![5, 1], Negacyclic.ofCoeffs ![8, 3]⟩]
private def wS : Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]]
private def wSh : Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![Negacyclic.ofCoeffs ![2, 5], Negacyclic.ofCoeffs ![4, 3]]
private def wU : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![3, 1], .ofCoeffs ![2, 4]], ![.ofCoeffs ![1, 2], .ofCoeffs ![4, 1]]]
private def wE0 : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![1, 0], .ofCoeffs ![0, 1]], ![.ofCoeffs ![0, 2], .ofCoeffs ![1, 1]]]
private def wE1 : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![2, 1], .ofCoeffs ![1, 0]], ![.ofCoeffs ![1, 0], .ofCoeffs ![2, 2]]]
private def wR : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![1, 3], .ofCoeffs ![2, 1]], ![.ofCoeffs ![2, 1], .ofCoeffs ![0, 3]]]
private def wE2 : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![0, 1], .ofCoeffs ![1, 2]], ![.ofCoeffs ![1, 0], .ofCoeffs ![0, 1]]]
private def wE3 : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 :=
  ![![.ofCoeffs ![1, 1], .ofCoeffs ![2, 0]], ![.ofCoeffs ![0, 2], .ofCoeffs ![1, 1]]]
private def wCtA : Ciphertext 2 37 := ⟨.ofCoeffs ![3, 2], .ofCoeffs ![5, 7]⟩
private def wCtB : Ciphertext 2 37 := ⟨.ofCoeffs ![1, 4], .ofCoeffs ![9, 2]⟩
private def wEsm : Fin 2 → Negacyclic ℤ 2 := ![.ofCoeffs ![1, -1], .ofCoeffs ![-2, 1]]
private def wCs : ℕ → ℤ
  | 0 => 1 | 1 => -1 | 2 => 2 | 3 => 1 | _ => 0

private theorem wShares_eq :
    collectiveRkgSharesResidues wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 = wShares := by
  decide +kernel
private theorem wSh_eq : (List.ofFn fun i => polyResidues (wSh i).coeffs) = [[2, 5], [4, 3]] := by
  decide +kernel
private theorem wCop : Nat.Coprime (Nat.factorial 2) 5 := by decide
private theorem wCop10 : Nat.Coprime (Nat.factorial 1) 0 := by decide
private theorem wCop12 : Nat.Coprime (Nat.factorial 1) 2 := by decide
private theorem wCop13 : Nat.Coprime (Nat.factorial 1) 3 := by decide
private theorem wCop15 : Nat.Coprime (Nat.factorial 1) 5 := by decide
private theorem wCop03 : Nat.Coprime (Nat.factorial 0) 3 := by decide
private theorem wCop05 : Nat.Coprime (Nat.factorial 0) 5 := by decide
private theorem wB2 : ∀ i ∈ ([0, 1] : List ℕ), i < 2 := by decide
private theorem wS2 : ∀ i : Fin 2, i ∈ (Finset.univ : Finset (Fin 2)) ↔ i.val ∈ [0, 1] := by
  intro i
  fin_cases i <;> decide
private theorem wB1 : ∀ i ∈ ([0] : List ℕ), i < 1 := by simp
private theorem wS1 : ∀ i : Fin 1, i ∈ (Finset.univ : Finset (Fin 1)) ↔ i.val ∈ [0] := by
  intro i
  fin_cases i
  decide

private theorem modInv_2_5 : BinaryGcd.modInv (Nat.factorial 2 ^ 2 % 5) 5 = 4 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel
private theorem modInv_1_2 : BinaryGcd.modInv (Nat.factorial 1 ^ 2 % 2) 2 = 1 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel
private theorem modInv_1_3 : BinaryGcd.modInv (Nat.factorial 1 ^ 2 % 3) 3 = 1 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel

private theorem wCtA_eq : ctResidues wCtA = ([3, 2], [5, 7]) := by decide +kernel
private theorem wCtB_eq : ctResidues wCtB = ([1, 4], [9, 2]) := by decide +kernel
private theorem wEsm_eq : (List.ofFn fun i => List.ofFn (wEsm i).coeffs) = [[1, -1], [-2, 1]] := by
  decide +kernel
private theorem wBlocks_eq : bsgsCoeffBlocks 2 1 wCs = [[1, -1], [2, 1]] := by decide +kernel

-- Active pinned literals chained through all nine `*_eq` theorems.
private def wPk : Ciphertext 2 37 := collectivePK wA wPkSVec.get
private def wRlk (η : ℕ) : KeySwitchKey 2 37 2 :=
  let h0 := sumKeySwitchKeys fun i => rkgRound1Share η 3 wPk (wS i) (wU i) (wE0 i) (wE1 i)
  sumKeySwitchKeys fun i => rkgRound2Share η wPk h0 (wS i) (wR i) (wE2 i) (wE3 i)

private example : kskResidues (wRlk 5) = [([33, 9], [7, 25]), ([3, 29], [15, 15])] := by
  dsimp only [wRlk, wPk]
  rw [← collectiveRkgKeyResidues_eq (fun _ _ _ => by decide)
    5 3 wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3, wShares_eq]
  decide +kernel

private example :
    let ct := BGV.bgvLt 5 3 2 (wRlk 5) wCtA wCtB
    polyResidues (bgvDecrypt 5 Finset.univ ct fun i => bgvPartial 5 ct (wS i) (wEsm i)).coeffs =
      [4, 3] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← thresholdRkgBgvLtDecryptResidues_eq (t := 5) (fun _ _ => by decide) 3 wA wPkSVec.get wS
    wU wE0 wE1 wR wE2 wE3 wCtA wCtB wEsm, wShares_eq, wCtA_eq, wCtB_eq, wEsm_eq]
  decide +kernel

private example :
    let ct := BFV.bfvLt 5 3 2 (wRlk 1) wCtA wCtB
    polyResidues (bfvDecrypt 5 Finset.univ ct fun i => bfvPartial ct (wS i) (wEsm i)).coeffs =
      [0, 2] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← thresholdRkgBfvLtDecryptResidues_eq (t := 5) 3 wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3
    wCtA wCtB wEsm, wShares_eq, wCtA_eq, wCtB_eq, wEsm_eq]
  decide +kernel

private example :
    let ct := BGV.bgvPolyEvalBSGS 3 2 (wRlk 5) 2 1 wCs wCtA
    polyResidues (bgvDecrypt 5 Finset.univ ct fun i => bgvPartial 5 ct (wS i) (wEsm i)).coeffs =
      [3, 1] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq (t := 5) 3 2 1 (fun _ _ _ => by decide)
    wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wCs wCtA wEsm,
    wShares_eq, wBlocks_eq, wCtA_eq, wEsm_eq]
  decide +kernel

private example :
    let ct := BFV.bfvPolyEvalBSGS 5 3 2 (wRlk 1) 2 1 wCs wCtA
    polyResidues (bfvDecrypt 5 Finset.univ ct fun i => bfvPartial ct (wS i) (wEsm i)).coeffs =
      [2, 4] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← thresholdRkgBfvPolyEvalBSGSDecryptResidues_eq (t := 5) 3 2 1
    wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wCs wCtA wEsm,
    wShares_eq, wBlocks_eq, wCtA_eq, wEsm_eq]
  decide +kernel

private example :
    let ct := BGV.bgvLt 5 3 2 (wRlk 5) wCtA wCtB
    polyResidues (shamirBgvDecrypt 5 wCop Finset.univ ct
      fun i => shamirPartial 2 ((5 : ℕ) : ℤ) ct (wSh i) (wEsm i)).coeffs = [1, 2] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← shamirRkgBgvLtDecryptResidues_eq (coalition := [0, 1]) wCop (fun _ _ => by decide)
    (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB2) (fun _ _ _ => wS2)
    3 wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wSh wCtA wCtB wEsm,
    wShares_eq, wSh_eq, wCtA_eq, wCtB_eq, wEsm_eq]
  simp only [shamirRkgBgvLtDecryptResidues, shamirBgvDecryptResidues,
    ite_eq_right (by decide : (5 : ℕ) ≠ 0), modInv_2_5]
  decide +kernel

private example :
    let ct := BFV.bfvLt 5 3 2 (wRlk 1) wCtA wCtB
    polyResidues (shamirBfvDecrypt 5 wCop Finset.univ ct
      fun i => shamirPartial 2 1 ct (wSh i) (wEsm i)).coeffs = [0, 1] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← shamirRkgBfvLtDecryptResidues_eq (coalition := [0, 1]) wCop (fun _ _ _ _ => by decide)
    (fun _ _ _ _ => wB2) (fun _ _ _ => wS2)
    3 wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wSh wCtA wCtB wEsm,
    wShares_eq, wSh_eq, wCtA_eq, wCtB_eq, wEsm_eq]
  simp only [shamirRkgBfvLtDecryptResidues, shamirBfvDecryptResidues,
    ite_eq_right (by decide : (5 : ℕ) ≠ 0), modInv_2_5]
  decide +kernel

private example :
    let ct := BGV.bgvPolyEvalBSGS 3 2 (wRlk 5) 2 1 wCs wCtA
    polyResidues (shamirBgvDecrypt 5 wCop Finset.univ ct
      fun i => shamirPartial 2 ((5 : ℕ) : ℤ) ct (wSh i) (wEsm i)).coeffs = [2, 4] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← shamirRkgBgvPolyEvalBSGSDecryptResidues_eq (coalition := [0, 1]) wCop 3 2 1
    (fun _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB2) (fun _ _ _ => wS2)
    wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wSh wCs wCtA wEsm,
    wShares_eq, wSh_eq, wBlocks_eq, wCtA_eq, wEsm_eq]
  simp only [shamirRkgBgvPolyEvalBSGSDecryptResidues, shamirBgvDecryptResidues,
    ite_eq_right (by decide : (5 : ℕ) ≠ 0), modInv_2_5]
  decide +kernel

private example :
    let ct := BFV.bfvPolyEvalBSGS 5 3 2 (wRlk 1) 2 1 wCs wCtA
    polyResidues (shamirBfvDecrypt 5 wCop Finset.univ ct
      fun i => shamirPartial 2 1 ct (wSh i) (wEsm i)).coeffs = [4, 1] := by
  intro ct
  dsimp only [ct, wRlk, wPk]
  rw [← shamirRkgBfvPolyEvalBSGSDecryptResidues_eq (coalition := [0, 1]) wCop
    (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB2) (fun _ _ _ => wS2)
    3 2 1 wA wPkSVec.get wS wU wE0 wE1 wR wE2 wE3 wSh wCs wCtA wEsm,
    wShares_eq, wSh_eq, wBlocks_eq, wCtA_eq, wEsm_eq]
  simp only [shamirRkgBfvPolyEvalBSGSDecryptResidues, shamirBfvDecryptResidues,
    ite_eq_right (by decide : (5 : ℕ) ≠ 0), modInv_2_5]
  decide +kernel

-- Isolated `d = 0`, `ℓ = 0`, and `n = 0` boundary agreements at `q = 0`, linked via `*_eq`.
private def wZ0 (d q n : ℕ) : Fin n → Negacyclic (ZMod q) d := fun _ => 0
private def wZ00 (d q ℓ n : ℕ) : Fin n → Fin ℓ → Negacyclic (ZMod q) d := fun _ _ => 0
private def wRlk0 (d q ℓ η n : ℕ) : KeySwitchKey d q ℓ :=
  let pk := collectivePK (0 : Negacyclic (ZMod q) d) (fun _ : Fin n => 0)
  let h0 := sumKeySwitchKeys fun i : Fin n =>
    rkgRound1Share η 2 pk (wZ0 d q n i) (wZ00 d q ℓ n i) (wZ00 d q ℓ n i) (wZ00 d q ℓ n i)
  sumKeySwitchKeys fun i : Fin n =>
    rkgRound2Share η pk h0 (wZ0 d q n i) (wZ00 d q ℓ n i) (wZ00 d q ℓ n i) (wZ00 d q ℓ n i)
private def wSh0 (d q ℓ n : ℕ) : CollectiveRkgShares :=
  collectiveRkgSharesResidues (0 : Negacyclic (ZMod q) d) (fun _ : Fin n => 0)
    (wZ0 d q n) (wZ00 d q ℓ n) (wZ00 d q ℓ n) (wZ00 d q ℓ n)
    (wZ00 d q ℓ n) (wZ00 d q ℓ n) (wZ00 d q ℓ n)

private example :
    let ctD := BGV.bgvLt 5 2 1 (wRlk0 0 0 1 5 1) 0 0
    collectiveRkgKeyResidues 0 0 1 5 2 (wSh0 0 0 1 1) = kskResidues (wRlk0 0 0 1 5 1) ∧
    collectiveRkgKeyResidues 1 0 0 5 2 (wSh0 1 0 0 1) = kskResidues (wRlk0 1 0 0 5 1) ∧
    collectiveRkgKeyResidues 1 0 1 5 2 (wSh0 1 0 1 0) = kskResidues (wRlk0 1 0 1 5 0) ∧
    thresholdRkgBgvLtDecryptResidues 0 5 0 1 2 (wSh0 0 0 1 1) ([], []) ([], []) [[]] =
      polyResidues (bgvDecrypt 5 Finset.univ ctD fun i => bgvPartial 5 ctD (wZ0 0 0 1 i) 0).coeffs ∧
    shamirRkgBgvLtDecryptResidues 0 5 0 1 2 1 [0] (wSh0 0 0 1 1) [[]] ([], []) ([], []) [[]] =
      polyResidues (shamirBgvDecrypt 5 wCop15 Finset.univ ctD
        fun i => shamirPartial 1 ((5 : ℕ) : ℤ) ctD (wZ0 0 0 1 i) 0).coeffs :=
  ⟨collectiveRkgKeyResidues_eq (fun h _ _ => absurd rfl h) _ _ _ _ _ _ _ _ _ _ _,
    collectiveRkgKeyResidues_eq (fun _ h _ => absurd rfl h) _ _ _ _ _ _ _ _ _ _ _,
    collectiveRkgKeyResidues_eq (fun _ _ h => absurd rfl h) _ _ _ _ _ _ _ _ _ _ _,
    thresholdRkgBgvLtDecryptResidues_eq (fun h _ => absurd rfl h) _ _ _ _ _ _ _ _ _ _ _ _ _,
    shamirRkgBgvLtDecryptResidues_eq wCop15 (fun h _ => absurd rfl h) (fun h _ _ _ => absurd rfl h)
      (fun h _ _ _ => absurd rfl h) (fun h _ _ => absurd rfl h) _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

-- Boundary agreements for t ∈ {0, 2} and k = 0 at q = 0 with d = n = 1 and e = [[-1]].
private example :
    let e : Fin 1 → Negacyclic ℤ 1 := fun _ => .ofCoeffs fun _ => -1
    let ct0 := BGV.bgvLt 0 2 1 (wRlk0 1 0 1 0 1) 0 0
    let ct2 := BGV.bgvLt 2 2 1 (wRlk0 1 0 1 2 1) 0 0
    let ctK := BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 0 1 2 1) 0 1 (fun _ => 0) 0
    let shR := wSh0 1 0 1 1
    thresholdRkgBgvLtDecryptResidues 1 0 0 1 2 shR ([0], [0]) ([0], [0]) [[-1]] =
      polyResidues (bgvDecrypt 0 Finset.univ ct0
        fun i => bgvPartial 0 ct0 (wZ0 1 0 1 i) (e i)).coeffs ∧
    thresholdRkgBgvLtDecryptResidues 1 2 0 1 2 shR ([0], [0]) ([0], [0]) [[-1]] =
      polyResidues (bgvDecrypt 2 Finset.univ ct2
        fun i => bgvPartial 2 ct2 (wZ0 1 0 1 i) (e i)).coeffs ∧
    thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 2 0 1 2 shR [[], []] ([0], [0]) [[-1]] =
      polyResidues (bgvDecrypt 2 Finset.univ ctK
        fun i => bgvPartial 2 ctK (wZ0 1 0 1 i) (e i)).coeffs ∧
    shamirRkgBgvLtDecryptResidues 1 0 0 1 2 1 [0] shR [[0]] ([0], [0]) ([0], [0]) [[-1]] =
      polyResidues (shamirBgvDecrypt 0 wCop10 Finset.univ ct0
        fun i => shamirPartial 1 ((0 : ℕ) : ℤ) ct0 (wZ0 1 0 1 i) (e i)).coeffs ∧
    shamirRkgBgvLtDecryptResidues 1 2 0 1 2 1 [0] shR [[0]] ([0], [0]) ([0], [0]) [[-1]] =
      polyResidues (shamirBgvDecrypt 2 wCop12 Finset.univ ct2
        fun i => shamirPartial 1 ((2 : ℕ) : ℤ) ct2 (wZ0 1 0 1 i) (e i)).coeffs ∧
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 2 0 1 2 1 [0] shR [[0]] [[], []] ([0], [0]) [[-1]] =
      polyResidues (shamirBgvDecrypt 2 wCop12 Finset.univ ctK
        fun i => shamirPartial 1 ((2 : ℕ) : ℤ) ctK (wZ0 1 0 1 i) (e i)).coeffs := by
  intro e ct0 ct2 ctK shR
  have hc0 : ctResidues (0 : Ciphertext 1 0) = ([0], [0]) := by decide +kernel
  have hs0 : (List.ofFn fun i => polyResidues (wZ0 1 0 1 i).coeffs) = [[0]] := by decide +kernel
  have he0 : (List.ofFn fun i => List.ofFn (e i).coeffs) = [[-1]] := by decide +kernel
  have hb0 : bsgsCoeffBlocks 0 1 (fun _ => 0) = [[], []] := by decide +kernel
  exact ⟨by rw [← hc0, ← he0]
            exact thresholdRkgBgvLtDecryptResidues_eq (fun _ h => absurd h (by decide))
              2 0 _ _ _ _ _ _ _ _ 0 0 e,
    by rw [← hc0, ← he0]
       exact thresholdRkgBgvLtDecryptResidues_eq (fun _ h => absurd h (by decide))
         2 0 _ _ _ _ _ _ _ _ 0 0 e,
    by rw [← hb0, ← hc0, ← he0]
       exact thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq 2 0 1 (fun _ _ h => absurd rfl h)
         0 _ _ _ _ _ _ _ _ (fun _ => 0) 0 e,
    by rw [← hs0, ← hc0, ← he0]
       exact shamirRkgBgvLtDecryptResidues_eq wCop10 (fun _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) 2 0 _ _ _ _ _ _ _ _ (wZ0 1 0 1) 0 0 e,
    by rw [← hs0, ← hc0, ← he0]
       exact shamirRkgBgvLtDecryptResidues_eq wCop12 (fun _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) 2 0 _ _ _ _ _ _ _ _ (wZ0 1 0 1) 0 0 e,
    by rw [← hs0, ← hb0, ← hc0, ← he0]
       exact shamirRkgBgvPolyEvalBSGSDecryptResidues_eq wCop12 2 0 1 (fun _ _ h => absurd rfl h)
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) 0 _ _ _ _ _ _ _ _ (wZ0 1 0 1) (fun _ => 0) 0 e⟩

-- Canonical `q = 1`, `t = 1`, and `S = ∅` (`coalition = []`, `n = 0`) boundary checks via `*_eq`.
private example :
    let ctG := BGV.bgvLt 5 2 1 (wRlk0 1 1 1 5 0) 0 0
    let ctB := BFV.bfvLt 5 2 1 (wRlk0 1 1 1 1 0) 0 0
    let ctB0 := BFV.bfvLt 5 2 1 (wRlk0 1 0 1 1 0) 0 0
    let ctPG := BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 1 1 5 0) 1 0 (fun _ => 1) 0
    let ctPB := BFV.bfvPolyEvalBSGS 5 2 1 (wRlk0 1 1 1 1 0) 1 0 (fun _ => 1) 0
    thresholdRkgBgvLtDecryptResidues 1 1 0 1 2 ⟨[0], []⟩ ([0], [0]) ([0], [0]) [] =
      polyResidues (bgvDecrypt 1 Finset.univ (BGV.bgvLt 1 2 1 (wRlk0 1 0 1 1 0) 0 0)
        fun i : Fin 0 => Fin.elim0 i).coeffs ∧
    thresholdRkgBfvLtDecryptResidues 1 5 0 1 2 ⟨[0], []⟩ ([0], [0]) ([0], [0]) [] =
      polyResidues (bfvDecrypt 5 Finset.univ ctB0
        fun i : Fin 0 => Fin.elim0 i).coeffs ∧
    shamirRkgBgvLtDecryptResidues 1 5 1 1 2 0 [] ⟨[0], []⟩ [] ([0], [0]) ([0], [0]) [] =
      polyResidues (shamirBgvDecrypt 5 wCop05 ∅ ctG
        fun i => shamirPartial 0 ((5 : ℕ) : ℤ) ctG (wZ0 1 1 0 i) (Fin.elim0 i)).coeffs ∧
    shamirRkgBfvLtDecryptResidues 1 5 1 1 2 0 [] ⟨[0], []⟩ [] ([0], [0]) ([0], [0]) [] =
      polyResidues (shamirBfvDecrypt 5 wCop05 ∅ ctB
        fun i => shamirPartial 0 1 ctB (wZ0 1 1 0 i) (Fin.elim0 i)).coeffs ∧
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 5 1 1 2 0 [] ⟨[0], []⟩ [] [[1]] ([0], [0]) [] =
      polyResidues (shamirBgvDecrypt 5 wCop05 ∅ ctPG
        fun i => shamirPartial 0 ((5 : ℕ) : ℤ) ctPG (wZ0 1 1 0 i) (Fin.elim0 i)).coeffs ∧
    shamirRkgBfvPolyEvalBSGSDecryptResidues 1 5 1 1 2 0 [] ⟨[0], []⟩ [] [[1]] ([0], [0]) [] =
      polyResidues (shamirBfvDecrypt 5 wCop05 ∅ ctPB
        fun i => shamirPartial 0 1 ctPB (wZ0 1 1 0 i) (Fin.elim0 i)).coeffs := by
  have hsh0 : ∀ q, wSh0 1 q 1 0 = ⟨[0], []⟩ := fun q => by
    simp [wSh0, collectiveRkgSharesResidues, polyResidues]
  have hct0 : ∀ q, ctResidues (0 : Ciphertext 1 q) = ([0], [0]) := fun q => by
    simp [ctResidues, polyResidues]
  have hb1 : bsgsCoeffBlocks 1 0 (fun _ => 1) = [[1]] := by decide +kernel
  exact ⟨by rw [← hsh0 0, ← hct0 0]
            exact thresholdRkgBgvLtDecryptResidues_eq (fun _ h => absurd h (by decide))
              2 0 _ _ _ _ _ _ _ _ 0 0 (fun i => Fin.elim0 i),
    by rw [← hsh0 0, ← hct0 0]
       exact thresholdRkgBfvLtDecryptResidues_eq 2 0 _ _ _ _ _ _ _ _ 0 0 (fun i => Fin.elim0 i),
    by rw [← hsh0 1, ← hct0 1]
       exact shamirRkgBgvLtDecryptResidues_eq wCop05 (fun _ _ => by decide)
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) 2 0 _ _ _ _ _ _ _ _ (wZ0 1 1 0) 0 0
         (fun i => Fin.elim0 i),
    by rw [← hsh0 1, ← hct0 1]
       exact shamirRkgBfvLtDecryptResidues_eq wCop05 (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         2 0 _ _ _ _ _ _ _ _ (wZ0 1 1 0) 0 0 (fun i => Fin.elim0 i),
    by rw [← hsh0 1, ← hb1, ← hct0 1]
       exact shamirRkgBgvPolyEvalBSGSDecryptResidues_eq wCop05 2 1 0 (fun _ _ _ => by decide)
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) 0 _ _ _ _ _ _ _ _ (wZ0 1 1 0) (fun _ => 1) 0
         (fun i => Fin.elim0 i),
    by rw [← hsh0 1, ← hb1, ← hct0 1]
       exact shamirRkgBfvPolyEvalBSGSDecryptResidues_eq wCop05 (fun _ _ h => absurd h (by decide))
         (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
         2 1 0 0 _ _ _ _ _ _ _ _ (wZ0 1 1 0) (fun _ => 1) 0 (fun i => Fin.elim0 i)⟩

-- Guard separation: collectiveRkgKeyResidues_eq requires `0 < q` when `d, ℓ, n ≠ 0`.
private example :
    let a : Negacyclic (ZMod 0) 1 := 1
    let pkS : Fin 1 → Ciphertext 1 0 := fun _ => 0
    let s : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 1
    let u : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := fun _ _ => -1
    let e0 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := fun _ _ => 1
    let z : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := fun _ _ => 0
    let pk := collectivePK a pkS
    let h0 := sumKeySwitchKeys fun i => rkgRound1Share 1 2 pk (s i) (u i) (e0 i) (z i)
    let rlk := sumKeySwitchKeys fun i => rkgRound2Share 1 pk h0 (s i) (z i) (z i) (z i)
    collectiveRkgKeyResidues 1 0 1 1 2
      (collectiveRkgSharesResidues a pkS s u e0 z z z z) ≠ kskResidues rlk := by
  intro a pkS s u e0 z pk h0 rlk h
  have hsh : collectiveRkgSharesResidues a pkS s u e0 z z z z =
      ⟨[1], [⟨([0], [0]), [1], [[1]], [[1]], [[0]], [[0]], [[0]], [[0]]⟩]⟩ := by decide +kernel
  have hL : (collectiveRkgKeyResidues 1 0 1 1 2
      (collectiveRkgSharesResidues a pkS s u e0 z z z z)).headD ([], []) |>.1.headD 0 = 2 := by
    rw [hsh]
    decide +kernel
  have hR : ((kskResidues rlk).headD ([], [])).1.headD 0 = 0 := by
    norm_num [kskResidues, ctResidues, polyResidues, rlk, h0, pk, a, pkS, s, u, e0, z,
      sumKeySwitchKeys, collectivePK, rkgRound1Share, rkgRound2Share, PublicKey.encryptDet,
      Ciphertext.mulConst]
  have h1 := congrArg (fun l => (l.headD ([], [])).1.headD 0) h
  rw [hL, hR] at h1
  exact absurd h1 (by decide)

-- Guard separations: BGV Lt requires `0 < q` at `t = 3`, `d = 1`, `n = 0`.
private example :
    let pk : Ciphertext 1 0 := collectivePK 0 (fun _ : Fin 0 => 0)
    let h0 := sumKeySwitchKeys fun _ : Fin 0 =>
      rkgRound1Share 3 2 pk 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0)
    let rlk := sumKeySwitchKeys fun _ : Fin 0 =>
      rkgRound2Share 3 pk h0 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0)
    let ct := BGV.bgvLt 3 2 1 rlk (⟨0, 0⟩ : Ciphertext 1 0) ⟨0, 1⟩
    thresholdRkgBgvLtDecryptResidues 1 3 0 1 2 ⟨[0], []⟩ ([0], [0]) ([0], [1]) [] ≠
      polyResidues (bgvDecrypt 3 Finset.univ ct
        fun _ : Fin 0 => bgvPartial 3 ct (0 : Negacyclic (ZMod 0) 1) 0).coeffs ∧
    shamirRkgBgvLtDecryptResidues 1 3 0 1 2 0 [] ⟨[0], []⟩ [] ([0], [0]) ([0], [1]) [] ≠
      polyResidues (shamirBgvDecrypt 3 wCop03 Finset.univ
        ct fun _ : Fin 0 => shamirPartial 0 3 ct (0 : Negacyclic (ZMod 0) 1) 0).coeffs := by
  intro pk h0 rlk ct
  have hlhs : thresholdRkgBgvLtDecryptResidues 1 3 0 1 2 ⟨[0], []⟩ ([0], [0]) ([0], [1]) [] =
      [0] := by decide +kernel
  have hlhsS : shamirRkgBgvLtDecryptResidues 1 3 0 1 2 0 [] ⟨[0], []⟩ [] ([0], [0]) ([0], [1]) [] =
      [0] := by decide +kernel
  have hct : ct = ⟨0, -2⟩ := by
    have hs3 : ForMathlib.Polynomial.FiniteFieldCompare.signPolyCoeff 3 0 = (1 : ZMod 3) := by
      decide
    have h2 : ((2 : ZMod 3)⁻¹).valMinAbs = -1 := by
      rw [(eq_inv_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1)).symm,
        ZMod.valMinAbs_def_pos]
      decide
    have hv1 : ZMod.valMinAbs (1 : ZMod 3) = 1 := by
      rw [ZMod.valMinAbs_def_pos]
      decide
    simp only [ct, BGV.bgvLt, BGV.bgvSign, BGV.bgvOddSum, BGV.bgvPow, BGV.bgvScalarMul,
      materializeCiphertext_eq, show (3 - 1) / 2 = 1 from rfl, show 3 - 1 = 2 from rfl,
      hs3, h2, hv1, one_ne_zero, ↓reduceIte, zero_add]
    exact Ciphertext.ext
      (by simp [BGV.bgvPow, mulRelin, relin, tensorMul, keySwitch, keySwitchWith, rlk,
        sumKeySwitchKeys])
      (by ext i
          fin_cases i
          simp [BGV.bgvPow, mulRelin, relin, tensorMul, keySwitch, keySwitchWith, rlk,
            sumKeySwitchKeys]
          norm_num)
  have hdec : polyResidues (bgvDecrypt 3 Finset.univ ct
      fun _ : Fin 0 => bgvPartial 3 ct (0 : Negacyclic (ZMod 0) 1) 0).coeffs = [1] := by
    simp only [hct, bgvDecrypt, combine, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      BGV.decrypt, Ciphertext.phase, mul_zero, polyResidues]
    decide
  have hdecS : polyResidues (shamirBgvDecrypt 3 wCop03 Finset.univ ct
      fun _ : Fin 0 => shamirPartial 0 3 ct (0 : Negacyclic (ZMod 0) 1) 0).coeffs = [1] := by
    simp only [hct, shamirBgvDecrypt, shamirCombine, combine, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, BGV.decrypt, Ciphertext.phase, mul_zero, polyResidues,
      Nat.factorial_zero, one_pow]
    rw [show (((ZMod.unitOfCoprime (1 : ℕ) (by simp) : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 from
      by simp [ZMod.unitOfCoprime], one_smul]
    decide
  exact ⟨by rw [hlhs, hdec]
            decide,
    by rw [hlhsS, hdecS]
       decide⟩

-- Guard separations: BGV PolyEvalBSGS requires `0 < q` when `t ≠ 1` and `k ≠ 0` (`t ∈ {0, 2, 3}`).
private example :
    let cs : ℕ → ℤ := fun _ => -1
    let ctOut (t : ℕ) := BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 0 1 t 0) 1 0 cs (0 : Ciphertext 1 0)
    thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 0 0 1 2 ⟨[0], []⟩ [[-1]] ([0], [0]) [] ≠
      polyResidues (bgvDecrypt 0 Finset.univ (ctOut 0)
        fun _ : Fin 0 => bgvPartial 0 (ctOut 0) 0 0).coeffs ∧
    thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 2 0 1 2 ⟨[0], []⟩ [[-1]] ([0], [0]) [] ≠
      polyResidues (bgvDecrypt 2 Finset.univ (ctOut 2)
        fun _ : Fin 0 => bgvPartial 2 (ctOut 2) 0 0).coeffs ∧
    thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 3 0 1 2 ⟨[0], []⟩ [[-1]] ([0], [0]) [] ≠
      polyResidues (bgvDecrypt 3 Finset.univ (ctOut 3)
        fun _ : Fin 0 => bgvPartial 3 (ctOut 3) 0 0).coeffs ∧
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 0 1 2 0 [] ⟨[0], []⟩ [] [[-1]] ([0], [0]) [] ≠
      polyResidues (shamirBgvDecrypt 3 wCop03 Finset.univ (ctOut 3)
        fun _ : Fin 0 => shamirPartial 0 3 (ctOut 3) 0 0).coeffs := by
  intro cs ctOut
  have hct : ∀ t, ctOut t = ⟨0, -1⟩ := fun t => by
    simp only [ctOut, BGV.bgvPolyEvalBSGS_eq, polyEvalBSGSWith, polyEvalBSGSWith.chunkOf,
      polyEvalBSGSWith.babyOf, BGV.bgvScalarMul, cs, materializeCiphertext_eq]
    exact Ciphertext.ext (by simp)
      (by ext i
          fin_cases i
          simp)
  have hadd (t : ℕ) (ht : polyResidues (bgvDecrypt t Finset.univ (⟨0, -1⟩ : Ciphertext 1 0)
      fun _ : Fin 0 => bgvPartial t ⟨0, -1⟩ 0 0).coeffs ≠ [0]) :
      thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 t 0 1 2 ⟨[0], []⟩ [[-1]] ([0], [0]) [] ≠
        polyResidues (bgvDecrypt t Finset.univ (ctOut t)
          fun _ : Fin 0 => bgvPartial t (ctOut t) 0 0).coeffs := by
    rw [hct t]
    have hl : thresholdRkgBgvPolyEvalBSGSDecryptResidues 1 t 0 1 2 ⟨[0], []⟩ [[-1]] ([0], [0]) [] =
        [0] := by
      dsimp only [thresholdRkgBgvPolyEvalBSGSDecryptResidues]
      rw [show BGV.bgvPolyEvalBSGSResidues 1 0 2 1
          (collectiveRkgKeyResidues 1 0 1 t 2 ⟨[0], []⟩) [[-1]] ([0], [0]) = ([0], [0]) by
        dsimp only [collectiveRkgKeyResidues, sumKeySwitchKeysResidues]
        simp only [List.map_nil, List.foldl_nil]
        decide +kernel]
      exact bgvDecryptResidues_q0_zero_body 1 t [] (by simp)
    rw [hl]
    exact ht.symm
  refine ⟨hadd 0 (by simp [bgvDecrypt, combine, BGV.decrypt, Ciphertext.phase, polyResidues]),
    hadd 2 (by simp only [bgvDecrypt, combine, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
                 BGV.decrypt, Ciphertext.phase, mul_zero, polyResidues]
               decide),
    hadd 3 (by simp only [bgvDecrypt, combine, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
                 BGV.decrypt, Ciphertext.phase, mul_zero, polyResidues]
               decide), ?_⟩
  rw [hct 3]
  have hl : shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 0 1 2 0 [] ⟨[0], []⟩ [] [[-1]] ([0], [0])
      [] = [0] := by decide +kernel
  have hr : polyResidues (shamirBgvDecrypt 3 wCop03 Finset.univ (⟨0, -1⟩ : Ciphertext 1 0)
      fun _ : Fin 0 => shamirPartial 0 3 ⟨0, -1⟩ 0 0).coeffs = [2] := by
    simp only [shamirBgvDecrypt, shamirCombine, combine, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, BGV.decrypt, Ciphertext.phase, mul_zero, polyResidues, Nat.factorial_zero, one_pow]
    rw [show (((ZMod.unitOfCoprime (1 : ℕ) (by simp) : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1
      from by simp [ZMod.unitOfCoprime], one_smul]
    decide
  rw [hl, hr]
  decide

-- Guard separations: Shamir coalition hypotheses (`hnodup`, `hbound`, `hS`) across all 4
-- pipelines, linked to the algebraic specification via `*_eq` at valid coalition `[0]`.
private def wSh5 : CollectiveRkgShares :=
  ⟨[0], [⟨([0], [0]), [0], [[0]], [[0]], [[0]], [[0]], [[0]], [[0]]⟩]⟩
private def wO1 (q : ℕ) : Fin 1 → Negacyclic (ZMod q) 1 := fun _ => 1

private theorem wSh5_eq (q : ℕ) :
    collectiveRkgSharesResidues (0 : Negacyclic (ZMod q) 1) (fun _ : Fin 1 => 0)
      (wZ0 1 q 1) (wZ00 1 q 1 1) (wZ00 1 q 1 1) (wZ00 1 q 1 1) (wZ00 1 q 1 1) (wZ00 1 q 1 1)
      (wZ00 1 q 1 1) = wSh5 := by
  simp [wSh5, wZ0, wZ00, collectiveRkgSharesResidues, ctResidues, polyResidues]

private example :
    let ctG5 := BGV.bgvLt 2 2 1 (wRlk0 1 5 1 2 1) 0 0
    let ctG3 := BGV.bgvLt 2 2 1 (wRlk0 1 3 1 2 1) 0 0
    let ctB7 := BFV.bfvLt 2 2 1 (wRlk0 1 7 1 1 1) 0 ⟨0, 1⟩
    let okG5 := polyResidues (shamirBgvDecrypt 2 wCop12 Finset.univ ctG5
      fun i => shamirPartial 1 ((2 : ℕ) : ℤ) ctG5 (wO1 5 i) 1).coeffs
    let okG3 := polyResidues (shamirBgvDecrypt 2 wCop12 Finset.univ ctG3
      fun i => shamirPartial 1 ((2 : ℕ) : ℤ) ctG3 (wO1 3 i) 1).coeffs
    let okB7 := polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ctB7
      fun i => shamirPartial 1 1 ctB7 (wO1 7 i) 1).coeffs
    let okB7' := polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ctB7
      fun i => shamirPartial 1 1 ctB7 (wO1 7 i) 2).coeffs
    shamirRkgBgvLtDecryptResidues 1 2 5 1 2 1 [0, 0] wSh5 [[1]] ([0], [0]) ([0], [0]) [[1]] ≠ okG5 ∧
    shamirRkgBgvLtDecryptResidues 1 2 5 1 2 1 [0, 1] wSh5 [[1]] ([0], [0]) ([0], [0]) [[1]] ≠ okG5 ∧
    shamirRkgBgvLtDecryptResidues 1 2 3 1 2 1 [] wSh5 [[1]] ([0], [0]) ([0], [0]) [[1]] ≠ okG3 ∧
    shamirRkgBfvLtDecryptResidues 1 2 7 1 2 1 [0, 0] wSh5 [[1]] ([0], [0]) ([0], [1]) [[1]] ≠ okB7 ∧
    shamirRkgBfvLtDecryptResidues 1 2 7 1 2 1 [0, 1] wSh5 [[1]] ([0], [0]) ([0], [1]) [[1]] ≠ okB7 ∧
    shamirRkgBfvLtDecryptResidues 1 2 7 1 2 1 [] wSh5 [[1]] ([0], [0]) ([0], [1]) [[2]] ≠
      okB7' := by
  intro ctG5 ctG3 ctB7 okG5 okG3 okB7 okB7'
  have hG (q : ℕ) (hq : 1 < q) (ct : Ciphertext 1 q)
      (hct : ct = BGV.bgvLt 2 2 1 (wRlk0 1 q 1 2 1) 0 0) :
      polyResidues (shamirBgvDecrypt 2 wCop12 Finset.univ ct
        fun i => shamirPartial 1 ((2 : ℕ) : ℤ) ct (wO1 q i) 1).coeffs =
      shamirRkgBgvLtDecryptResidues 1 2 q 1 2 1 [0] wSh5 [[1]] ([0], [0]) ([0], [0]) [[1]] := by
    have : Fact (1 < q) := ⟨hq⟩
    subst hct
    dsimp only [wRlk0]
    rw [← shamirRkgBgvLtDecryptResidues_eq (S := Finset.univ) (coalition := [0]) wCop12
      (fun _ _ => by omega) (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB1)
      (fun _ _ _ => wS1) 2 0 _ _ _ _ _ _ _ _ (wO1 q) 0 0 (fun _ => 1), wSh5_eq]
    simp [wO1, ctResidues, polyResidues, ZMod.val_one]
  have hB (e : Negacyclic ℤ 1) (c : ℤ) (he : e.coeffs 0 = c) :
      polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ctB7
        fun i => shamirPartial 1 1 ctB7 (wO1 7 i) e).coeffs =
      shamirRkgBfvLtDecryptResidues 1 2 7 1 2 1 [0] wSh5 [[1]] ([0], [0]) ([0], [1]) [[c]] := by
    dsimp only [ctB7, wRlk0]
    rw [← shamirRkgBfvLtDecryptResidues_eq (S := Finset.univ) (coalition := [0]) wCop12
      (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB1) (fun _ _ _ => wS1)
      2 0 _ _ _ _ _ _ _ _ (wO1 7) 0 ⟨0, 1⟩ (fun _ => e), wSh5_eq,
      show (List.ofFn fun _ : Fin 1 => List.ofFn e.coeffs) = [[c]] by simp [he]]
    rfl
  dsimp only [okG5, okG3, okB7, okB7']
  rw [hG 5 (by decide) ctG5 rfl, hG 3 (by decide) ctG3 rfl, hB 1 1 rfl, hB 2 2 rfl]
  simp only [shamirRkgBgvLtDecryptResidues, shamirRkgBfvLtDecryptResidues,
    shamirBgvDecryptResidues, shamirBfvDecryptResidues, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
    modInv_1_2]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private example :
    let ctP1 := BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 7 1 3 1) 1 0 (fun _ => 1) ⟨2, 3⟩
    let ctP2 := BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 7 1 3 1) 1 1 (fun _ => 1) ⟨1, 2⟩
    let ctQ1 := BFV.bfvPolyEvalBSGS 2 2 1 (wRlk0 1 7 1 1 1) 1 0 (fun _ => 1) ⟨2, 3⟩
    let ctQ2 := BFV.bfvPolyEvalBSGS 2 2 1 (wRlk0 1 7 1 1 1) 1 1 (fun _ => 1) ⟨1, 2⟩
    let okP1 := polyResidues (shamirBgvDecrypt 3 wCop13 Finset.univ ctP1
      fun i => shamirPartial 1 ((3 : ℕ) : ℤ) ctP1 (wO1 7 i) 1).coeffs
    let okP2 := polyResidues (shamirBgvDecrypt 3 wCop13 Finset.univ ctP2
      fun i => shamirPartial 1 ((3 : ℕ) : ℤ) ctP2 (wO1 7 i) 1).coeffs
    let okQ1 := polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ctQ1
      fun i => shamirPartial 1 1 ctQ1 (wO1 7 i) 1).coeffs
    let okQ2 := polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ctQ2
      fun i => shamirPartial 1 1 ctQ2 (wO1 7 i) 3).coeffs
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 7 1 2 1 [0, 0] wSh5 [[1]] [[1]] ([2], [3]) [[1]] ≠
      okP1 ∧
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 7 1 2 1 [0, 1] wSh5 [[1]] [[1]] ([2], [3]) [[1]] ≠
      okP1 ∧
    shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 7 1 2 1 [] wSh5 [[1]] [[1], [1]] ([1], [2]) [[1]] ≠
      okP2 ∧
    shamirRkgBfvPolyEvalBSGSDecryptResidues 1 2 7 1 2 1 [0, 0] wSh5 [[1]] [[1]] ([2], [3]) [[1]] ≠
      okQ1 ∧
    shamirRkgBfvPolyEvalBSGSDecryptResidues 1 2 7 1 2 1 [0, 1] wSh5 [[1]] [[1]] ([2], [3]) [[1]] ≠
      okQ1 ∧
    shamirRkgBfvPolyEvalBSGSDecryptResidues 1 2 7 1 2 1 [] wSh5 [[1]] [[1], [1]] ([1], [2]) [[3]] ≠
      okQ2 := by
  intro ctP1 ctP2 ctQ1 ctQ2 okP1 okP2 okQ1 okQ2
  have hb1 : bsgsCoeffBlocks 1 0 (fun _ => 1) = [[1]] := by decide +kernel
  have hb2 : bsgsCoeffBlocks 1 1 (fun _ => 1) = [[1], [1]] := by decide +kernel
  have hP (r : ℕ) (bs : List (List ℤ)) (hb : bsgsCoeffBlocks 1 r (fun _ => 1) = bs)
      (ct : Ciphertext 1 7) (hct : ct = BGV.bgvPolyEvalBSGS 2 1 (wRlk0 1 7 1 3 1) 1 r
        (fun _ => 1) ⟨if r = 0 then 2 else 1, if r = 0 then 3 else 2⟩) :
      polyResidues (shamirBgvDecrypt 3 wCop13 Finset.univ ct
        fun i => shamirPartial 1 ((3 : ℕ) : ℤ) ct (wO1 7 i) 1).coeffs =
      shamirRkgBgvPolyEvalBSGSDecryptResidues 1 3 7 1 2 1 [0] wSh5 [[1]] bs
        (if r = 0 then ([2], [3]) else ([1], [2])) [[1]] := by
    subst hct
    dsimp only [wRlk0]
    rw [← shamirRkgBgvPolyEvalBSGSDecryptResidues_eq (S := Finset.univ) (coalition := [0]) wCop13
      2 1 r (fun _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB1)
      (fun _ _ _ => wS1) 0 _ _ _ _ _ _ _ _ (wO1 7) (fun _ => 1) _ (fun _ => 1), wSh5_eq, hb]
    cases r <;> rfl
  have hQ (r : ℕ) (bs : List (List ℤ)) (hb : bsgsCoeffBlocks 1 r (fun _ => 1) = bs)
      (e : Negacyclic ℤ 1) (c : ℤ) (he : e.coeffs 0 = c)
      (ct : Ciphertext 1 7) (hct : ct = BFV.bfvPolyEvalBSGS 2 2 1 (wRlk0 1 7 1 1 1) 1 r
        (fun _ => 1) ⟨if r = 0 then 2 else 1, if r = 0 then 3 else 2⟩) :
      polyResidues (shamirBfvDecrypt 2 wCop12 Finset.univ ct
        fun i => shamirPartial 1 1 ct (wO1 7 i) e).coeffs =
      shamirRkgBfvPolyEvalBSGSDecryptResidues 1 2 7 1 2 1 [0] wSh5 [[1]] bs
        (if r = 0 then ([2], [3]) else ([1], [2])) [[c]] := by
    subst hct
    dsimp only [wRlk0]
    rw [← shamirRkgBfvPolyEvalBSGSDecryptResidues_eq (S := Finset.univ) (coalition := [0]) wCop12
      (fun _ _ _ _ => by decide) (fun _ _ _ _ => wB1) (fun _ _ _ => wS1)
      2 1 r 0 _ _ _ _ _ _ _ _ (wO1 7) (fun _ => 1) _ (fun _ => e), wSh5_eq, hb,
      show (List.ofFn fun _ : Fin 1 => List.ofFn e.coeffs) = [[c]] by simp [he]]
    cases r <;> rfl
  dsimp only [okP1, okP2, okQ1, okQ2]
  rw [hP 0 [[1]] hb1 ctP1 rfl, hP 1 [[1], [1]] hb2 ctP2 rfl,
    hQ 0 [[1]] hb1 1 1 rfl ctQ1 rfl, hQ 1 [[1], [1]] hb2 3 3 rfl ctQ2 rfl]
  simp only [shamirRkgBgvPolyEvalBSGSDecryptResidues, shamirRkgBfvPolyEvalBSGSDecryptResidues,
    shamirBgvDecryptResidues, shamirBfvDecryptResidues, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
    ite_eq_right (by decide : (3 : ℕ) ≠ 0), modInv_1_2, modInv_1_3]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Witnesses

end Cslib.Crypto.RLWE.ThresholdFHE
