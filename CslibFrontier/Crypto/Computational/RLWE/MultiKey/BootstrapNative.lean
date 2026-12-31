/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.OpsNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BootstrapNative
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for One-Round Multi-Key RLWE Bootstrapping

Full-input polynomial-time native residue-list realizations, semantic equivalences under
zero-collapse guards, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses,
and active/boundary/guard-separation witnesses for the one-round multi-key RLWE and BFV
bootstrapping operations in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean`:

1. **Per-party share generation and combining** (`mkRefreshShare0Residues`,
   `mkRefreshCombineResidues`, `mkBfvRefreshShare0Residues`, `mkBfvRefreshCombineResidues`):
   reuses `mkPartialResidues`, `ThresholdFHE.refreshShare1Residues`,
   `ThresholdFHE.bfvRefreshShare1Residues`, `ThresholdFHE.refreshCombineResidues`, and
   `ThresholdFHE.bfvRefreshCombineResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`,
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean`, and
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BootstrapNative.lean`.
2. **One-round refresh protocols** (`mkRefreshRoundResidues`, `mkBfvRefreshRoundResidues`):
   linearly zip per-party secret keys, masks, and smudging errors bundled in `MKRefreshShares` /
   `MKBfvRefreshShares` (`@[ext] structure` records with `enc_structure`) via `List.zip`, returning
   the refreshed `MKCtResidues` ciphertext at modulus `Q`.
3. **End-to-end refresh-and-decrypt pipelines** (`mkRefreshBGVDecryptResidues`,
   `mkBfvRefreshDecryptResidues`): compose one-round refresh with `mkPartialsZip` and
   `mkBGVDecryptResidues` / `mkBFVDecryptResidues` at modulus `Q`.

Registered under `multikey-bootstrap-native` in
`CslibFrontierResults.Entries.MultiKeyBootstrapNative`.

## Scope

* Only the ring degree `d` uses unary `encUnary`, while party counts are derived from list lengths
  (`ct.masks.length` / `a'.length`), and moduli `t, q, Q`, scale `η`, party index `i`, keys, masks,
  smudging errors, and ciphertexts use binary encodings (`encNat` / `encIntBin`).
* All eight `computableInPolyTime_*` witnesses are unconditional.
* Agreement guards: `mkRefreshShare0Residues_eq` and `mkBfvRefreshShare0Residues_eq` assume
  `d ≠ 0 → 0 < q`; `mkRefreshCombineResidues_eq` assumes
  `d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and
  `d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`; `mkBfvRefreshCombineResidues_eq` assumes
  `d ≠ 0 → 1 < n → 0 < Q` (all `t, q`); `mkRefreshRoundResidues_eq` assumes
  `d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and `d ≠ 0 → (n ≠ 0 ∨ 2 < q) → 0 < Q`;
  `mkBfvRefreshRoundResidues_eq` assumes `d ≠ 0 → n ≠ 0 → 0 < Q` (all `t, q`);
  `mkRefreshBGVDecryptResidues_eq` assumes
  `d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ (2 < Q ∧ 2 < t)) → 0 < q` and
  `d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < q ∨ 2 < t) → 0 < Q`; `mkBfvRefreshDecryptResidues_eq` has no
  modulus guards (all `n, d, t, q, Q`).
* Noise bounds, statistical smudging simulation, computational RLWE security, active/malicious
  security, and key generation live outside this module.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKRefreshShares`,
  `Cslib.Crypto.RLWE.MultiKey.encMKRefreshShares`: per-party input record and encoding for
  `η`-scaled multi-key refresh.
* `Cslib.Crypto.RLWE.MultiKey.MKBfvRefreshShares`,
  `Cslib.Crypto.RLWE.MultiKey.encMKBfvRefreshShares`: per-party input record and encoding for
  exact-modulus multi-key BFV refresh.
* `Cslib.Crypto.RLWE.MultiKey.mkRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshCombineResidues`: native mod-`q` share generators and
  combiners for `η`-scaled and BFV multi-key refresh.
* `Cslib.Crypto.RLWE.MultiKey.mkRefreshRoundResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshRoundResidues`: full one-round refresh operations.
* `Cslib.Crypto.RLWE.MultiKey.mkRefreshBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshDecryptResidues`: end-to-end refresh-and-decrypt
  pipelines.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkRefreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshShare0Residues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshRoundResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshRoundResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshDecryptResidues_eq`: semantic equivalences on canonical
  residue projections.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBfvRefreshShare0Residues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBfvRefreshCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRefreshRoundResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBfvRefreshRoundResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRefreshBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBfvRefreshDecryptResidues`: unconditional
  uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT
  2012, Lecture Notes in Computer Science, vol. 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology – CRYPTO
  2018, Lecture Notes in Computer Science, vol. 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM
open Cslib.Crypto.RLWE.ThresholdFHE (refreshShare1 bfvRefreshShare1
  refreshShare1Residues bfvRefreshShare1Residues
  refreshCombineResidues bfvRefreshCombineResidues
  refreshShare1Residues_eq bfvRefreshShare1Residues_eq
  refreshCombineResidues_eq bfvRefreshCombineResidues_eq bfvDeltaMap_eq)

/-! ### 1. Per-Party Input Records and Native Operations -/

/-- Per-party keys, integer mask polynomials, and smudging errors for `η`-scaled one-round
multi-key refresh. -/
@[ext] structure MKRefreshShares where
  /-- Current party secret keys `s_i` modulo `q`. -/
  s : List (List ℕ)
  /-- Target party secret keys `s'_i` modulo `Q`. -/
  sPrime : List (List ℕ)
  /-- Integer mask polynomials `u_i`. -/
  u : List (List ℤ)
  /-- Mod-`q` smudging error polynomials `e₀_i`. -/
  e0 : List (List ℤ)
  /-- Mod-`Q` smudging error polynomials `e₁_i`. -/
  e1 : List (List ℤ)
  deriving DecidableEq

/-- Binary-polynomial encoding of `MKRefreshShares` via `enc_structure`. -/
enc_structure encMKRefreshShares : MKRefreshShares where
  s : encPolyVecResidues, sPrime : encPolyVecResidues, u : encIntPolyList,
  e0 : encIntPolyList, e1 : encIntPolyList

/-- Per-party keys, mod-`t` plaintext mask polynomials, and smudging errors for exact-modulus
one-round multi-key BFV refresh. -/
@[ext] structure MKBfvRefreshShares where
  /-- Current party secret keys `s_i` modulo `q`. -/
  s : List (List ℕ)
  /-- Target party secret keys `s'_i` modulo `Q`. -/
  sPrime : List (List ℕ)
  /-- Plaintext mask polynomials `u_i` modulo `t`. -/
  u : List (List ℕ)
  /-- Mod-`q` smudging error polynomials `e₀_i`. -/
  e0 : List (List ℤ)
  /-- Mod-`Q` smudging error polynomials `e₁_i`. -/
  e1 : List (List ℤ)
  deriving DecidableEq

/-- Binary-polynomial encoding of `MKBfvRefreshShares` via `enc_structure`. -/
enc_structure encMKBfvRefreshShares : MKBfvRefreshShares where
  s : encPolyVecResidues, sPrime : encPolyVecResidues, u : encPolyVecResidues,
  e0 : encIntPolyList, e1 : encIntPolyList

/-- Native mod-`q` share of `η`-scaled one-round multi-key refresh for party `i`, reusing
`mkPartialResidues`. -/
@[expose] def mkRefreshShare0Residues (d q η : ℕ) (ct : MKCtResidues) (i : ℕ)
    (s_i : List ℕ) (u_i e₀_i : List ℤ) : List ℕ :=
  subResidues q (mkPartialResidues d q η ct i s_i e₀_i)
    (u_i.map (fun c => (c % (q : ℤ)).toNat) ++ List.replicate (d - u_i.length) 0)

/-- Native combiner for `η`-scaled one-round multi-key refresh, delegating the body computation to
`ThresholdFHE.refreshCombineResidues` over per-party target masks `a'`. -/
@[expose] def mkRefreshCombineResidues (d q Q : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (h₀ h₁ : List (List ℕ)) : MKCtResidues :=
  ⟨a'.map (padResidues d Q), (refreshCombineResidues d q Q ([], ct.body) [] h₀ h₁).2⟩

/-- Native mod-`q` share of exact-modulus one-round multi-key BFV refresh using plaintext mask
`u_i` modulo `t`, delegating directly to `mkRefreshShare0Residues`. -/
@[expose] def mkBfvRefreshShare0Residues (d t q : ℕ) (ct : MKCtResidues) (i : ℕ)
    (s_i u_i : List ℕ) (e₀_i : List ℤ) : List ℕ :=
  let deltaU := u_i.map fun r => ((q / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)
  mkRefreshShare0Residues d q 1 ct i s_i deltaU e₀_i

/-- Native combiner for exact-modulus one-round multi-key BFV refresh, delegating the body
computation to `ThresholdFHE.bfvRefreshCombineResidues` over per-party target masks `a'`. -/
@[expose] def mkBfvRefreshCombineResidues (d t q Q : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (h₀ h₁ : List (List ℕ)) : MKCtResidues :=
  ⟨a'.map (padResidues d Q), (bfvRefreshCombineResidues d t q Q ([], ct.body) [] h₀ h₁).2⟩

/-- Full one-round `η`-scaled multi-key refresh: linearly zips per-party inputs into
`mkRefreshShare0Residues` and `ThresholdFHE.refreshShare1Residues`, then combines via
`mkRefreshCombineResidues`. -/
@[expose] def mkRefreshRoundResidues (d q Q η : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (sh : MKRefreshShares) : MKCtResidues :=
  let h0 := (ct.masks.zip (sh.s.zip (sh.u.zip sh.e0))).map fun (m, si, ui, e0i) =>
    mkRefreshShare0Residues d q η ⟨[m], ct.body⟩ 0 si ui e0i
  let h1 := (a'.zip (sh.sPrime.zip (sh.u.zip sh.e1))).map fun (ai, si, ui, e1i) =>
    refreshShare1Residues d Q η ai si ui e1i
  mkRefreshCombineResidues d q Q ct a' h0 h1

/-- Full one-round exact-modulus multi-key BFV refresh: linearly zips per-party inputs into
`mkBfvRefreshShare0Residues` and `ThresholdFHE.bfvRefreshShare1Residues`, then combines via
`mkBfvRefreshCombineResidues`. -/
@[expose] def mkBfvRefreshRoundResidues (d t q Q : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (sh : MKBfvRefreshShares) : MKCtResidues :=
  let h0 := (ct.masks.zip (sh.s.zip (sh.u.zip sh.e0))).map fun (m, si, ui, e0i) =>
    mkBfvRefreshShare0Residues d t q ⟨[m], ct.body⟩ 0 si ui e0i
  let h1 := (a'.zip (sh.sPrime.zip (sh.u.zip sh.e1))).map fun (ai, si, ui, e1i) =>
    bfvRefreshShare1Residues d t Q ai si ui e1i
  mkBfvRefreshCombineResidues d t q Q ct a' h0 h1

/-- End-to-end multi-key BGV refresh-and-decrypt pipeline: `mkRefreshRoundResidues` (`η = t`),
`mkPartialsZip` at modulus `Q`, and `mkBGVDecryptResidues`. -/
@[expose] def mkRefreshBGVDecryptResidues (d t q Q : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (sh : MKRefreshShares) (eSm : List (List ℤ)) : List ℕ :=
  let ct' := mkRefreshRoundResidues d q Q t ct a' sh
  mkBGVDecryptResidues d t Q ct' (mkPartialsZip d Q t ct' sh.sPrime eSm)

/-- End-to-end multi-key BFV refresh-and-decrypt pipeline: `mkBfvRefreshRoundResidues`,
`mkPartialsZip` (`η = 1`) at modulus `Q`, and `mkBFVDecryptResidues`. -/
@[expose] def mkBfvRefreshDecryptResidues (d t q Q : ℕ) (ct : MKCtResidues) (a' : List (List ℕ))
    (sh : MKBfvRefreshShares) (eSm : List (List ℤ)) : List ℕ :=
  let ct' := mkBfvRefreshRoundResidues d t q Q ct a' sh
  mkBFVDecryptResidues d t Q ct' (mkPartialsZip d Q 1 ct' sh.sPrime eSm)

/-! ### 2. Private Semantic Helpers -/

private theorem padVec_eq {n d Q : ℕ} (a' : Fin n → Negacyclic (ZMod Q) d) :
    (polyVecResidues fun i => (a' i).coeffs).map (padResidues d Q) =
      polyVecResidues fun i => (a' i).coeffs := by
  simp only [polyVecResidues, List.map_ofFn, Function.comp_def, padResidues_polyResidues]

private theorem valMinAbs_lift_bgv_eq {t q Q : ℕ} (ht : t = 0 ∨ t = 2) (hq : q ≤ 2)
    (z : ZMod q) :
    let r := (valMinAbsResidue q z.val % (Q : ℤ)).toNat
    (if t = 0 then (valMinAbsResidue Q r).natAbs else (valMinAbsResidue Q r % (t : ℤ)).toNat) =
      (((z.valMinAbs : ZMod Q).valMinAbs : ZMod t).val) := by
  have hlift : valMinAbsResidue q z.val = (z.valMinAbs.natAbs : ℤ) := by
    by_cases hq0 : q = 0
    · subst hq0
      rfl
    · have : NeZero q := ⟨hq0⟩
      have := z.val_lt
      simp only [valMinAbsResidue, ZMod.valMinAbs_def_pos, hq0, ↓reduceIte,
        Nat.mod_eq_of_lt z.val_lt, show z.val ≤ q / 2 by omega, Int.natAbs_natCast]
  have hval : valMinAbsResidue Q (z.valMinAbs.natAbs : ZMod Q).val =
      (z.valMinAbs.natAbs : ZMod Q).valMinAbs :=
    Q.casesOn rfl fun _ => valMinAbsResidue_val _
  have hna := (ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs (a := (z.valMinAbs.natAbs : ZMod Q))
    (b := z.valMinAbs)).mpr <| (Int.natAbs_eq z.valMinAbs).imp
      (fun he => by rw [← Int.cast_natCast, ← he])
      fun he => by rw [← Int.cast_natCast, ← Int.cast_neg, neg_eq_iff_eq_neg.mp he.symm]
  simp only [hlift, ← Int.natCast_emod, Int.toNat_natCast, ← ZMod.val_natCast, hval]
  rcases ht with rfl | rfl
  · exact hna
  · exact Nat.cast_injective (R := ℤ) <| by
      rw [ite_eq_right (by decide), Int.toNat_of_nonneg (by omega), ZMod.val_intCast]
      rcases Int.natAbs_eq_natAbs_iff.mp hna with hp | hp <;> omega

/-! ### 3. Semantic Equivalences -/

/-- `mkRefreshShare0Residues` agrees with `mkRefreshShare0` on canonical projections whenever
`d ≠ 0 → 0 < q` (unconditional in `n` and `η`). -/
theorem mkRefreshShare0Residues_eq {n d q : ℕ} (hq : d ≠ 0 → 0 < q) (η : ℕ)
    (ct : MKCiphertext n d q) (i : Fin n) (s_i : Negacyclic (ZMod q) d)
    (u_i e₀_i : Negacyclic ℤ d) :
    mkRefreshShare0Residues d q η (mkCtResidues ct) i.val (polyResidues s_i.coeffs)
        (List.ofFn u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (mkRefreshShare0 η ct i s_i u_i e₀_i).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [mkRefreshShare0Residues, subResidues, polyResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    dsimp only [mkRefreshShare0Residues, mkRefreshShare0]
    rw [mkPartialResidues_eq η (fun _ _ => hq hd) ct i s_i e₀_i, List.length_ofFn, Nat.sub_self,
      List.replicate_zero, List.append_nil, intResidues_castPoly hq u_i, subResidues_polyResidues,
      ← Negacyclic.coeffs_sub]

/-- `mkRefreshCombineResidues` agrees with `mkRefreshCombine` on canonical projections whenever
`d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and
`d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q`. -/
theorem mkRefreshCombineResidues_eq {n d q Q : ℕ}
    (hq : d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q)
    (ct : MKCiphertext n d q) (a' : Fin n → Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    mkRefreshCombineResidues d q Q (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      mkCtResidues (mkRefreshCombine ct a' h₀ h₁) :=
  MKCtResidues.ext (padVec_eq a') <|
    congrArg Prod.snd (refreshCombineResidues_eq hq hQ ⟨0, ct.body⟩ 0 h₀ h₁)

/-- `mkBfvRefreshShare0Residues` agrees with `mkBfvRefreshShare0` on canonical projections whenever
`d ≠ 0 → 0 < q` (unconditional in `t` and `n`). -/
theorem mkBfvRefreshShare0Residues_eq {n d t q : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct : MKCiphertext n d q) (i : Fin n) (s_i : Negacyclic (ZMod q) d)
    (u_i : Negacyclic (ZMod t) d) (e₀_i : Negacyclic ℤ d) :
    mkBfvRefreshShare0Residues d t q (mkCtResidues ct) i.val (polyResidues s_i.coeffs)
        (polyResidues u_i.coeffs) (List.ofFn e₀_i.coeffs) =
      polyResidues (mkBfvRefreshShare0 t ct i s_i u_i e₀_i).coeffs := by
  dsimp only [mkBfvRefreshShare0Residues, mkBfvRefreshShare0]
  rw [bfvDeltaMap_eq]
  exact mkRefreshShare0Residues_eq hq 1 ct i s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- `mkBfvRefreshCombineResidues` agrees with `mkBfvRefreshCombine` on canonical projections
whenever `d ≠ 0 → 1 < n → 0 < Q` (unconditional in `t` and `q`). -/
theorem mkBfvRefreshCombineResidues_eq {n d t q Q : ℕ} (hQ : d ≠ 0 → 1 < n → 0 < Q)
    (ct : MKCiphertext n d q) (a' : Fin n → Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    mkBfvRefreshCombineResidues d t q Q (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        (List.ofFn fun i => polyResidues (h₀ i).coeffs)
        (List.ofFn fun i => polyResidues (h₁ i).coeffs) =
      mkCtResidues (mkBfvRefreshCombine t ct a' h₀ h₁) :=
  MKCtResidues.ext (padVec_eq a') <|
    congrArg Prod.snd (bfvRefreshCombineResidues_eq hQ ⟨0, ct.body⟩ 0 h₀ h₁)

/-- `mkRefreshRoundResidues` agrees with full one-round `η`-scaled multi-key refresh whenever
`d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q` and `d ≠ 0 → (n ≠ 0 ∨ 2 < q) → 0 < Q`. -/
theorem mkRefreshRoundResidues_eq {n d q Q : ℕ} (η : ℕ)
    (hq : d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q)
    (hQ : d ≠ 0 → (n ≠ 0 ∨ 2 < q) → 0 < Q)
    (ct : MKCiphertext n d q) (a' s' : Fin n → Negacyclic (ZMod Q) d)
    (s : Fin n → Negacyclic (ZMod q) d) (u e₀ e₁ : Fin n → Negacyclic ℤ d) :
    mkRefreshRoundResidues d q Q η (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      mkCtResidues (mkRefreshCombine ct a'
        (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))
        (fun i => refreshShare1 η (a' i) (s' i) (u i) (e₁ i))) := by
  by_cases hd : d = 0
  · subst hd
    have hnil : ∀ l : List (List ℕ), l.foldl (addResidues Q) [] = [] :=
      fun l => by induction l <;> simp [addResidues, *]
    refine MKCtResidues.ext (padVec_eq a') ?_
    simp [mkRefreshRoundResidues, mkRefreshCombineResidues, refreshCombineResidues,
      mkCtResidues, polyResidues, addResidues, hnil]
  by_cases hQ1 : Q = 1
  · subst hQ1
    dsimp only [mkRefreshRoundResidues, mkRefreshCombineResidues, refreshCombineResidues,
      mkRefreshCombine, mkCtResidues, polyResidues]
    refine MKCtResidues.ext (padVec_eq a') <| List.ext_getElem ?_ fun _ _ _ => ?_
    · simp only [ThresholdFHE.combineResidues, addResidues, subResidues, padResidues,
        List.length_map, List.length_zip, List.length_ofFn, List.length_range]
      rw [length_foldl_addResidues 1 d _ _ (List.length_replicate ..) (fun _ hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          simp [refreshShare1Residues, subResidues, addResidues, padResidues, negacyclicMulResidues]
          omega),
        length_foldl_addResidues q d _ _ (List.length_replicate ..) (fun _ hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          simp [mkRefreshShare0Residues, subResidues, mkPartialResidues,
            ThresholdFHE.partialScaledResidues, addResidues, padResidues, negacyclicMulResidues]
          omega)]
      omega
    · simp only [addResidues, List.getElem_map, Nat.mod_one, List.getElem_ofFn]
      exact (congrArg ZMod.val (Subsingleton.elim _ (0 : ZMod 1))).symm
  dsimp only [mkRefreshRoundResidues]
  cases n with
  | zero =>
    simpa only [mkCtResidues, polyVecResidues, List.ofFn_zero, List.zip_nil_left, List.map_nil]
      using mkRefreshCombineResidues_eq hq (fun hd' h => hQ hd' (h.elim (by omega)
        fun h' => h'.elim (by omega) Or.inr)) ct a' _ _
  | succ n' =>
    have hQpos : 0 < Q := hQ hd (Or.inl (Nat.succ_ne_zero n'))
    have hqpos : 0 < q := hq hd (by omega) (Or.inl (Nat.succ_ne_zero n'))
    rw [show (((mkCtResidues ct).masks.zip ((polyVecResidues fun i => (s i).coeffs).zip
          ((List.ofFn fun i => List.ofFn (u i).coeffs).zip
            (List.ofFn fun i => List.ofFn (e₀ i).coeffs)))).map fun (m, si, ui, e0i) =>
          mkRefreshShare0Residues d q η ⟨[m], (mkCtResidues ct).body⟩ 0 si ui e0i) =
          List.ofFn fun i => polyResidues (mkRefreshShare0 η ct i (s i) (u i) (e₀ i)).coeffs by
        simp only [mkCtResidues, polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
          Function.comp_def]
        exact congrArg List.ofFn <| funext fun i => by
          simpa [mkRefreshShare0, mkPartial, mkCtResidues, polyVecResidues] using
            mkRefreshShare0Residues_eq (fun _ => hqpos) η ⟨fun _ : Fin 1 => ct.masks i, ct.body⟩
              0 (s i) (u i) (e₀ i),
      show ((polyVecResidues fun i => (a' i).coeffs).zip
          ((polyVecResidues fun i => (s' i).coeffs).zip
            ((List.ofFn fun i => List.ofFn (u i).coeffs).zip
              (List.ofFn fun i => List.ofFn (e₁ i).coeffs)))).map
          (fun (ai, si, ui, e1i) => refreshShare1Residues d Q η ai si ui e1i) =
          List.ofFn fun i => polyResidues (refreshShare1 η (a' i) (s' i) (u i) (e₁ i)).coeffs by
        simp only [polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
          Function.comp_def]
        exact congrArg List.ofFn <| funext fun i =>
          refreshShare1Residues_eq (fun _ => hQpos) η _ _ _ _]
    exact mkRefreshCombineResidues_eq (fun _ _ _ => hqpos) (fun _ _ => hQpos) ct a' _ _

/-- `mkBfvRefreshRoundResidues` agrees with full one-round exact-modulus multi-key BFV refresh
whenever `d ≠ 0 → n ≠ 0 → 0 < Q` (unconditional in `t` and `q`). -/
theorem mkBfvRefreshRoundResidues_eq {n d t q Q : ℕ} (hQ : d ≠ 0 → n ≠ 0 → 0 < Q)
    (ct : MKCiphertext n d q) (a' s' : Fin n → Negacyclic (ZMod Q) d)
    (s : Fin n → Negacyclic (ZMod q) d) (u : Fin n → Negacyclic (ZMod t) d)
    (e₀ e₁ : Fin n → Negacyclic ℤ d) :
    mkBfvRefreshRoundResidues d t q Q (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         polyVecResidues fun i => (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩ =
      mkCtResidues (mkBfvRefreshCombine t ct a'
        (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))
        (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))) := by
  by_cases hd : d = 0
  · subst hd
    have hnil : ∀ l : List (List ℕ), l.foldl (addResidues Q) [] = [] := fun l => by
      induction l <;> simp [addResidues, *]
    refine MKCtResidues.ext (padVec_eq a') ?_
    simp only [mkBfvRefreshRoundResidues, mkBfvRefreshCombineResidues, bfvRefreshCombineResidues,
      mkCtResidues, polyResidues, List.ofFn_zero, addResidues, List.replicate_zero, hnil]
    simp
  dsimp only [mkBfvRefreshRoundResidues]
  cases n with
  | zero =>
    simpa only [mkCtResidues, polyVecResidues, List.ofFn_zero, List.zip_nil_left, List.map_nil]
      using mkBfvRefreshCombineResidues_eq (fun _ h => by omega) ct a' _ _
  | succ n' =>
    have hQpos : 0 < Q := hQ hd (Nat.succ_ne_zero n')
    have hzip : ((polyVecResidues fun i => (a' i).coeffs).zip
        ((polyVecResidues fun i => (s' i).coeffs).zip
          ((polyVecResidues fun i => (u i).coeffs).zip
            (List.ofFn fun i => List.ofFn (e₁ i).coeffs)))).map
        (fun (ai, si, ui, e1i) => bfvRefreshShare1Residues d t Q ai si ui e1i) =
        List.ofFn fun i => polyResidues (bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i)).coeffs := by
      simp only [polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def]
      exact congrArg List.ofFn <| funext fun i =>
        bfvRefreshShare1Residues_eq (fun _ => hQpos) _ _ _ _
    rw [hzip]
    cases q with
    | zero =>
      have hrepl : ∀ sh,
          mkBfvRefreshCombineResidues d t 0 Q (mkCtResidues ct)
            (polyVecResidues fun i => (a' i).coeffs) sh
            (List.ofFn fun i =>
              polyResidues (bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i)).coeffs) =
          mkBfvRefreshCombineResidues d t 0 Q (mkCtResidues ct)
            (polyVecResidues fun i => (a' i).coeffs)
            (List.ofFn fun i => polyResidues (mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i)).coeffs)
            (List.ofFn fun i =>
              polyResidues (bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i)).coeffs) :=
        fun _ => by
          simp only [mkBfvRefreshCombineResidues, bfvRefreshCombineResidues,
            ThresholdFHE.bfvDecryptResidues,
            BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1))]
      exact (hrepl _).trans (mkBfvRefreshCombineResidues_eq (fun _ _ => hQpos) ct a' _ _)
    | succ q' =>
      have hh0 : (((mkCtResidues ct).masks.zip
          ((polyVecResidues fun i => (s i).coeffs).zip
            ((polyVecResidues fun i => (u i).coeffs).zip
              (List.ofFn fun i => List.ofFn (e₀ i).coeffs)))).map
          fun (m, si, ui, e0i) =>
            mkBfvRefreshShare0Residues d t (q' + 1) ⟨[m], (mkCtResidues ct).body⟩ 0 si ui e0i) =
          List.ofFn fun i => polyResidues (mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i)).coeffs :=
        by
        simp only [mkCtResidues, polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
          Function.comp_def]
        exact congrArg List.ofFn <| funext fun i => by
          simpa [mkBfvRefreshShare0, mkRefreshShare0, mkPartial, mkCtResidues, polyVecResidues]
            using mkBfvRefreshShare0Residues_eq (fun _ => Nat.succ_pos q')
              ⟨fun _ : Fin 1 => ct.masks i, ct.body⟩ 0 (s i) (u i) (e₀ i)
      rw [hh0]
      exact mkBfvRefreshCombineResidues_eq (fun _ _ => hQpos) ct a' _ _

private theorem zero_mask_norm {d Q : ℕ} (l : List ℕ) (hl : l.length = d)
    (hb : ∀ x ∈ l, x < Q ∨ Q = 0) :
    addResidues Q l (List.replicate d 0) = l ∧
      subResidues Q l (List.replicate d 0) = l ∧ padResidues d Q l = l :=
  ⟨List.ext_getElem (by simp [addResidues, hl]) fun i hi _ => by
      have hlt : i < l.length := by simpa [addResidues, hl] using hi
      rcases hb _ (List.getElem_mem hlt) with h | rfl
      · simp [addResidues, Nat.mod_eq_of_lt h]
      · simp [addResidues],
   List.ext_getElem (by simp [subResidues, hl]) fun i hi _ => by
      have hlt : i < l.length := by simpa [subResidues, hl] using hi
      rcases hb _ (List.getElem_mem hlt) with h | rfl
      · simp [subResidues, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)]
      · simp [subResidues],
   List.ext_getElem (by simp [padResidues, hl]) fun i hi _ => by
      have hlt : i < l.length := by simpa [padResidues, hl] using hi
      simp only [padResidues, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hb _ (List.getElem_mem hlt)).elim Nat.mod_eq_of_lt fun h => by
        subst h
        simp⟩

private theorem bgvDecryptResidues_of_zero_mask {d t Q : ℕ}
    (l : List ℕ) (hl : l.length = d) (hb : ∀ x ∈ l, x < Q ∨ Q = 0) :
    BGV.bgvDecryptResidues d t Q (List.replicate d 0) (List.replicate d 0, l) =
      l.map fun r => if t = 0 then (valMinAbsResidue Q r).natAbs
        else (valMinAbsResidue Q r % (t : ℤ)).toNat := by
  have ⟨_, hsub, hpad⟩ := zero_mask_norm l hl hb
  dsimp only [BGV.bgvDecryptResidues]
  rw [hpad, padResidues_eq_replicate_zero d Q _ (fun _ hx => List.eq_of_mem_replicate hx),
    negacyclicMulResidues_zero_of_or d Q _ _ (Or.inl fun _ hx => List.eq_of_mem_replicate hx), hsub]

/-- `mkRefreshBGVDecryptResidues` agrees with end-to-end multi-key BGV refresh and decryption
whenever `d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ (2 < Q ∧ 2 < t)) → 0 < q` and
`d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < q ∨ 2 < t) → 0 < Q`. -/
theorem mkRefreshBGVDecryptResidues_eq {n d t q Q : ℕ}
    (hq : d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ (2 < Q ∧ 2 < t)) → 0 < q)
    (hQ : d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < q ∨ 2 < t) → 0 < Q)
    (ct : MKCiphertext n d q) (a' s' : Fin n → Negacyclic (ZMod Q) d)
    (s : Fin n → Negacyclic (ZMod q) d) (u e₀ e₁ eSm : Fin n → Negacyclic ℤ d) :
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 t ct i (s i) (u i) (e₀ i))
      (fun i => refreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    mkRefreshBGVDecryptResidues d t q Q (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bgvDecrypt t ct' (fun i => mkPartial t ct' i (s' i) (eSm i))).coeffs := by
  by_cases hd : d = 0
  · simp [hd, mkRefreshBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues, subResidues, padResidues, polyResidues]
  by_cases ht1 : t = 1
  · subst ht1
    simp only [mkRefreshBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues_t_one]
    exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
  by_cases hn0 : n = 0 ∧ (Q = 0 ∨ (q = 0 ∧ 2 < Q)) ∧ t ≤ 2
  · rcases hn0 with ⟨rfl, hmode, htle⟩
    have hqle : q ≤ 2 := hmode.elim (fun hQz => not_lt.mp fun h =>
      Nat.lt_irrefl 0 (hQz ▸ hQ hd ht1 (.inr (.inl h)))) fun h => h.1 ▸ by decide
    set l := (polyResidues ct.body.coeffs).map fun r => (valMinAbsResidue q r % (Q : ℤ)).toNat
    have hlb : ∀ x ∈ l, x < Q ∨ Q = 0 := fun _ hx => hmode.elim .inr fun ⟨_, _⟩ =>
      .inl <| (List.mem_map.mp hx).elim fun _ ⟨_, he⟩ => he ▸
        (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))
    have ⟨hadd, hsub, hpad⟩ := zero_mask_norm (d := d) l (by simp [l, polyResidues]) hlb
    simp only [mkRefreshBGVDecryptResidues, mkRefreshRoundResidues, mkRefreshCombineResidues,
      refreshCombineResidues, mkPartialsZip, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      ThresholdFHE.combineResidues, mkCtResidues, polyVecResidues, List.ofFn_zero, List.foldl_nil,
      List.zip_nil_left, List.map_nil, padResidues_polyResidues, Finset.univ_eq_empty, sub_zero,
      subResidues_polyResidues_replicate_zero, bgvDecrypt, BGV.decrypt, Ciphertext.phase,
      mkRefreshCombine, mkCombine, Finset.sum_empty, add_zero, zero_mul]
    rw [hadd, hpad, hsub, bgvDecryptResidues_of_zero_mask l (by simp [l, polyResidues]) hlb]
    exact List.ext_getElem (by simp [l, polyResidues]) fun i hi _ => by
      simpa only [l, List.getElem_map, polyResidues, List.getElem_ofFn, coeffs_mapPoly,
        Int.coe_castRingHom, coeffs_centerLiftPoly] using valMinAbs_lift_bgv_eq (by omega) hqle _
  · have hQpos : 0 < Q := by_contra fun h => hn0 ⟨by_contra fun hn => h (hQ hd ht1 (.inl hn)),
      .inl (by omega), not_lt.mp fun h2 => h (hQ hd ht1 (.inr (.inr h2)))⟩
    have hq' : d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q := fun hd' hQgt hc => by_contra fun h =>
      have hn : n = 0 := by_contra fun hn => h (hq hd' ht1 hQgt (.inl hn))
      have h2 : 2 < Q := hc.resolve_left (not_not.mpr hn)
      hn0 ⟨hn, .inr ⟨by omega, h2⟩, not_lt.mp fun ht2 => h (hq hd' ht1 hQgt (.inr ⟨h2, ht2⟩))⟩
    dsimp only [mkRefreshBGVDecryptResidues]
    rw [mkRefreshRoundResidues_eq t hq' (fun hd' h => hQ hd' ht1 (h.imp id .inl)) ct a' s' s u
        e₀ e₁, mkPartialsZip_eq t (fun _ _ _ => hQpos) _ s' eSm,
      mkBGVDecryptResidues_eq (fun _ _ _ => hQpos) _ _]

/-- Unconditional semantic equivalence for `mkBfvRefreshDecryptResidues` against end-to-end
multi-key BFV refresh and decryption (all `n, d, t, q, Q : ℕ`). -/
theorem mkBfvRefreshDecryptResidues_eq {n d t q Q : ℕ}
    (ct : MKCiphertext n d q) (a' s' : Fin n → Negacyclic (ZMod Q) d)
    (s : Fin n → Negacyclic (ZMod q) d) (u : Fin n → Negacyclic (ZMod t) d)
    (e₀ e₁ eSm : Fin n → Negacyclic ℤ d) :
    let ct' := mkBfvRefreshCombine t ct a'
      (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    mkBfvRefreshDecryptResidues d t q Q (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         polyVecResidues fun i => (u i).coeffs, List.ofFn fun i => List.ofFn (e₀ i).coeffs,
         List.ofFn fun i => List.ofFn (e₁ i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s' i) (eSm i))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [mkBfvRefreshDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      BFV.bfvDecryptResidues, subResidues, padResidues, polyResidues]
  by_cases htQ : Q ≤ 1 ∨ t ≤ 1
  · dsimp only [mkBfvRefreshDecryptResidues, mkBFVDecryptResidues,
      ThresholdFHE.bfvDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero htQ, bfvDecrypt,
      BFV.decrypt_eq_zero_of_le_one htQ, Negacyclic.coeffs_zero, polyResidues_zero]
  · have hQpos : 0 < Q := by omega
    dsimp only [mkBfvRefreshDecryptResidues]
    rw [mkBfvRefreshRoundResidues_eq (fun _ _ => hQpos) ct a' s' s u e₀ e₁,
      mkPartialsZip_eq 1 (fun _ _ _ => hQpos) _ s' eSm,
      mkBFVDecryptResidues_eq _ _]

/-! ### 4. Unconditional Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

@[local fun_prop]
private theorem computableInPolyTime_zip4Map {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → List ℕ → List ℕ → β → List ℤ → List ℕ}
    {xs ys : α → List (List ℕ)} {zs : α → List β} {ws : α → List (List ℤ)}
    (hf : ComputableInPolyTime (fun (x, a, b, c, e) => f x a b c e)
      (encProd enc (encProd (encList encNat)
        (encProd (encList encNat) (encProd encB (encList encIntBin))))) (encList encNat))
    (hxs : ComputableInPolyTime xs enc encPolyVecResidues)
    (hys : ComputableInPolyTime ys enc encPolyVecResidues)
    (hzs : ComputableInPolyTime zs enc (encList encB))
    (hws : ComputableInPolyTime ws enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => ((xs x).zip ((ys x).zip ((zs x).zip (ws x)))).map fun (a, b, c, e) => f x a b c e)
      enc encPolyVecResidues :=
  ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' (by realize_ppt)

/-- `mkRefreshShare0Residues` is computable in uniform polynomial time with unary `d` and binary
`q, η, ct, i, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_mkRefreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d q η i : α → ℕ} {ct : α → MKCtResidues} {s_i : α → List ℕ} {u_i e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hi : ComputableInPolyTime i enc encNat) (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encIntBin))
    (he₀ : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => mkRefreshShare0Residues (d x) (q x) (η x) (ct x) (i x) (s_i x) (u_i x) (e₀_i x))
      enc (encList encNat) := by
  have huq := ComputableInPolyTime.intListToRes hd hq hu
  realize_ppt [mkRefreshShare0Residues]

@[local fun_prop]
private theorem computableInPolyTime_padVec {α : Type} {enc : α ↪ List Bool}
    {d Q : α → ℕ} {a' : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => (a' x).map (padResidues (d x) (Q x)))
      enc encPolyVecResidues :=
  .mapWith (by realize_ppt : ComputableInPolyTime (fun p : α × List ℕ =>
    padResidues (d p.1) (Q p.1) p.2) (encProd enc (encList encNat)) (encList encNat)) .id' ha'

/-- `mkRefreshCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`q, Q, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_mkRefreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q Q : α → ℕ} {ct : α → MKCtResidues} {a' h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => mkRefreshCombineResidues (d x) (q x) (Q x) (ct x) (a' x) (h₀ x) (h₁ x))
      enc encMKCtResidues := by
  realize_ppt [mkRefreshCombineResidues]

/-- `mkBfvRefreshShare0Residues` is computable in uniform polynomial time with unary `d` and binary
`t, q, ct, i, s_i, u_i, e₀_i`. -/
@[fun_prop]
theorem computableInPolyTime_mkBfvRefreshShare0Residues {α : Type} {enc : α ↪ List Bool}
    {d t q i : α → ℕ} {ct : α → MKCtResidues} {s_i u_i : α → List ℕ} {e₀_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hi : ComputableInPolyTime i enc encNat) (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he₀ : ComputableInPolyTime e₀_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => mkBfvRefreshShare0Residues (d x) (t x) (q x) (ct x) (i x) (s_i x) (u_i x) (e₀_i x))
      enc (encList encNat) := by
  have hdu : ComputableInPolyTime
      (fun x => (u_i x).map fun r => ((q x / t x : ℕ) : ℤ) * ((r % t x : ℕ) : ℤ))
      enc (encList encIntBin) :=
    .mapWith (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ =>
      ((q p.1 / t p.1 : ℕ) : ℤ) * ((p.2 % t p.1 : ℕ) : ℤ)) (encProd enc encNat) encIntBin) .id' hu
  realize_ppt [mkBfvRefreshShare0Residues]

/-- `mkBfvRefreshCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`t, q, Q, ct, a', h₀, h₁`. -/
@[fun_prop]
theorem computableInPolyTime_mkBfvRefreshCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → MKCtResidues} {a' h₀ h₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hh₀ : ComputableInPolyTime h₀ enc encPolyVecResidues)
    (hh₁ : ComputableInPolyTime h₁ enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => mkBfvRefreshCombineResidues (d x) (t x) (q x) (Q x) (ct x) (a' x) (h₀ x) (h₁ x))
      enc encMKCtResidues := by
  realize_ppt [mkBfvRefreshCombineResidues]

/-- `mkRefreshRoundResidues` is computable in uniform polynomial time with unary `d` and binary
`q, Q, η, ct, a', sh`. -/
@[fun_prop]
theorem computableInPolyTime_mkRefreshRoundResidues {α : Type} {enc : α ↪ List Bool}
    {d q Q η : α → ℕ} {ct : α → MKCtResidues} {a' : α → List (List ℕ)}
    {sh : α → MKRefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hη : ComputableInPolyTime η enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hsh : ComputableInPolyTime sh enc encMKRefreshShares) :
    ComputableInPolyTime
      (fun x => mkRefreshRoundResidues (d x) (q x) (Q x) (η x) (ct x) (a' x) (sh x))
      enc encMKCtResidues := by
  realize_ppt [mkRefreshRoundResidues]

/-- `mkBfvRefreshRoundResidues` is computable in uniform polynomial time with unary `d` and binary
`t, q, Q, ct, a', sh`. -/
@[fun_prop]
theorem computableInPolyTime_mkBfvRefreshRoundResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → MKCtResidues} {a' : α → List (List ℕ)}
    {sh : α → MKBfvRefreshShares}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hsh : ComputableInPolyTime sh enc encMKBfvRefreshShares) :
    ComputableInPolyTime
      (fun x => mkBfvRefreshRoundResidues (d x) (t x) (q x) (Q x) (ct x) (a' x) (sh x))
      enc encMKCtResidues := by
  realize_ppt [mkBfvRefreshRoundResidues]

/-- `mkRefreshBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t, q, Q, ct, a', sh, eSm`. -/
@[fun_prop]
theorem computableInPolyTime_mkRefreshBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → MKCtResidues} {a' : α → List (List ℕ)}
    {sh : α → MKRefreshShares} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hsh : ComputableInPolyTime sh enc encMKRefreshShares)
    (heSm : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkRefreshBGVDecryptResidues (d x) (t x) (q x) (Q x) (ct x) (a' x) (sh x) (eSm x))
      enc (encList encNat) := by
  realize_ppt [mkRefreshBGVDecryptResidues]

/-- `mkBfvRefreshDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t, q, Q, ct, a', sh, eSm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBfvRefreshDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q Q : α → ℕ} {ct : α → MKCtResidues} {a' : α → List (List ℕ)}
    {sh : α → MKBfvRefreshShares} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hsh : ComputableInPolyTime sh enc encMKBfvRefreshShares)
    (heSm : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBfvRefreshDecryptResidues (d x) (t x) (q x) (Q x) (ct x) (a' x) (sh x) (eSm x))
      enc (encList encNat) := by
  realize_ppt [mkBfvRefreshDecryptResidues]

/-! ### 5. Active, Boundary, and Guard-Separation Witnesses -/

-- Active `n = 2, d = 2, t = 11, q = 37, Q = 101` BGV refresh-and-decrypt witness.
private example :
    let ct : MKCiphertext 2 2 37 :=
      { masks := fun i => if i = 0 then ⟨![3, 5]⟩ else ⟨![7, 2]⟩, body := ⟨![10, 4]⟩ }
    let a' : Fin 2 → Negacyclic (ZMod 101) 2 :=
      fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![4, 3]⟩
    let s : Fin 2 → Negacyclic (ZMod 37) 2 :=
      fun i => if i = 0 then ⟨![1, 2]⟩ else ⟨![2, 1]⟩
    let s' : Fin 2 → Negacyclic (ZMod 101) 2 :=
      fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
    let u : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
    let e0 : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 0]⟩
    let e1 : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![0, 1]⟩ else ⟨![1, 0]⟩
    let eSm : Fin 2 → Negacyclic ℤ 2 := fun _ => ⟨![0, 0]⟩
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 11 ct i (s i) (u i) (e0 i))
      (fun i => refreshShare1 11 (a' i) (s' i) (u i) (e1 i))
    let resG := mkRefreshBGVDecryptResidues 2 11 37 101 ⟨[[3, 5], [7, 2]], [10, 4]⟩
      [[2, 1], [4, 3]]
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩
      [[0, 0], [0, 0]]
    resG = [5, 4] ∧
      resG = polyResidues (bgvDecrypt 11 ct' (fun i => mkPartial 11 ct' i (s' i) (eSm i))).coeffs :=
  by
  have hG : mkRefreshBGVDecryptResidues 2 11 37 101 ⟨[[3, 5], [7, 2]], [10, 4]⟩ [[2, 1], [4, 3]]
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩
      [[0, 0], [0, 0]] = [5, 4] := by decide +kernel
  refine ⟨hG, ?_⟩
  let ct0 : MKCiphertext 2 2 37 :=
    { masks := fun i => if i = 0 then ⟨![3, 5]⟩ else ⟨![7, 2]⟩, body := ⟨![10, 4]⟩ }
  let a0 : Fin 2 → Negacyclic (ZMod 101) 2 := fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![4, 3]⟩
  let s'0 : Fin 2 → Negacyclic (ZMod 101) 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
  let s0 : Fin 2 → Negacyclic (ZMod 37) 2 := fun i => if i = 0 then ⟨![1, 2]⟩ else ⟨![2, 1]⟩
  let u0 : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
  let e0_ : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 0]⟩
  let e1_ : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![0, 1]⟩ else ⟨![1, 0]⟩
  let eSm_ : Fin 2 → Negacyclic ℤ 2 := fun _ => ⟨![0, 0]⟩
  have := mkRefreshBGVDecryptResidues_eq (t := 11) (fun _ _ _ _ => by decide)
    (fun _ _ _ => by decide) ct0 a0 s'0 s0 u0 e0_ e1_ eSm_
  have hc1 : mkCtResidues ct0 = ⟨[[3, 5], [7, 2]], [10, 4]⟩ :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  have hc2 : (polyVecResidues fun i => (a0 i).coeffs) = [[2, 1], [4, 3]] := by decide +kernel
  have hc3 : (⟨polyVecResidues fun i => (s0 i).coeffs, polyVecResidues fun i => (s'0 i).coeffs,
      List.ofFn fun i => List.ofFn (u0 i).coeffs, List.ofFn fun i => List.ofFn (e0_ i).coeffs,
      List.ofFn fun i => List.ofFn (e1_ i).coeffs⟩ : MKRefreshShares) =
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]],
       [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩ := by decide +kernel
  have hc4 : (List.ofFn fun i => List.ofFn (eSm_ i).coeffs) = [[0, 0], [0, 0]] := by decide +kernel
  rw [hc1, hc2, hc3, hc4] at this
  exact this

-- Active `n = 2, d = 2, t = 11, q = 37, Q = 101` BFV refresh-and-decrypt witness.
private example :
    let ct : MKCiphertext 2 2 37 :=
      { masks := fun i => if i = 0 then ⟨![3, 5]⟩ else ⟨![7, 2]⟩, body := ⟨![10, 4]⟩ }
    let a' : Fin 2 → Negacyclic (ZMod 101) 2 :=
      fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![4, 3]⟩
    let s : Fin 2 → Negacyclic (ZMod 37) 2 :=
      fun i => if i = 0 then ⟨![1, 2]⟩ else ⟨![2, 1]⟩
    let s' : Fin 2 → Negacyclic (ZMod 101) 2 :=
      fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
    let uB : Fin 2 → Negacyclic (ZMod 11) 2 :=
      fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![1, 3]⟩
    let e0 : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 0]⟩
    let e1 : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![0, 1]⟩ else ⟨![1, 0]⟩
    let eSm : Fin 2 → Negacyclic ℤ 2 := fun _ => ⟨![0, 0]⟩
    let ctB' := mkBfvRefreshCombine 11 ct a'
      (fun i => mkBfvRefreshShare0 11 ct i (s i) (uB i) (e0 i))
      (fun i => bfvRefreshShare1 11 (a' i) (s' i) (uB i) (e1 i))
    let resB := mkBfvRefreshDecryptResidues 2 11 37 101 ⟨[[3, 5], [7, 2]], [10, 4]⟩
      [[2, 1], [4, 3]]
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[2, 1], [1, 3]], [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩
      [[0, 0], [0, 0]]
    resB = [1, 5] ∧
      resB = polyResidues
        (bfvDecrypt 11 ctB' (fun i => mkPartial 1 ctB' i (s' i) (eSm i))).coeffs := by
  have hB : mkBfvRefreshDecryptResidues 2 11 37 101 ⟨[[3, 5], [7, 2]], [10, 4]⟩ [[2, 1], [4, 3]]
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[2, 1], [1, 3]], [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩
      [[0, 0], [0, 0]] = [1, 5] := by decide +kernel
  refine ⟨hB, ?_⟩
  let ct0 : MKCiphertext 2 2 37 :=
    { masks := fun i => if i = 0 then ⟨![3, 5]⟩ else ⟨![7, 2]⟩, body := ⟨![10, 4]⟩ }
  let a0 : Fin 2 → Negacyclic (ZMod 101) 2 := fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![4, 3]⟩
  let s'0 : Fin 2 → Negacyclic (ZMod 101) 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 1]⟩
  let s0 : Fin 2 → Negacyclic (ZMod 37) 2 := fun i => if i = 0 then ⟨![1, 2]⟩ else ⟨![2, 1]⟩
  let u0 : Fin 2 → Negacyclic (ZMod 11) 2 := fun i => if i = 0 then ⟨![2, 1]⟩ else ⟨![1, 3]⟩
  let e0_ : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![1, 0]⟩ else ⟨![0, 0]⟩
  let e1_ : Fin 2 → Negacyclic ℤ 2 := fun i => if i = 0 then ⟨![0, 1]⟩ else ⟨![1, 0]⟩
  let eSm_ : Fin 2 → Negacyclic ℤ 2 := fun _ => ⟨![0, 0]⟩
  have := mkBfvRefreshDecryptResidues_eq ct0 a0 s'0 s0 u0 e0_ e1_ eSm_
  have hc1 : mkCtResidues ct0 = ⟨[[3, 5], [7, 2]], [10, 4]⟩ :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  have hc2 : (polyVecResidues fun i => (a0 i).coeffs) = [[2, 1], [4, 3]] := by decide +kernel
  have hc3 : (⟨polyVecResidues fun i => (s0 i).coeffs, polyVecResidues fun i => (s'0 i).coeffs,
      polyVecResidues fun i => (u0 i).coeffs, List.ofFn fun i => List.ofFn (e0_ i).coeffs,
      List.ofFn fun i => List.ofFn (e1_ i).coeffs⟩ : MKBfvRefreshShares) =
      ⟨[[1, 2], [2, 1]], [[1, 0], [0, 1]], [[2, 1], [1, 3]],
       [[1, 0], [0, 0]], [[0, 1], [1, 0]]⟩ := by decide +kernel
  have hc4 : (List.ofFn fun i => List.ofFn (eSm_ i).coeffs) = [[0, 0], [0, 0]] := by decide +kernel
  rw [hc1, hc2, hc3, hc4] at this
  exact this

-- Boundary agreements covering `d = 0`, `n = 0`, `q = 0`, `q = 1`, `Q = 1`, `t = 1`, and the
-- sharpened `t ∈ {0, 2}, q = 0, Q = 3, n = 0` sign-invariant BGV corners.
private example :
    let ct010m : MKCiphertext 0 1 0 := { masks := Fin.elim0, body := ⟨![-1]⟩ }
    let e0_0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let e0_3 : Fin 0 → Negacyclic (ZMod 3) 1 := Fin.elim0
    let e0_Z : Fin 0 → Negacyclic ℤ 1 := Fin.elim0
    (∀ (ct : MKCiphertext 0 2 0) (a' s' : Fin 0 → Negacyclic (ZMod 0) 2)
      (s : Fin 0 → Negacyclic (ZMod 0) 2) (u e0 e1 eSm : Fin 0 → Negacyclic ℤ 2),
      let ct' := mkRefreshCombine ct a' (fun i => mkRefreshShare0 2 ct i (s i) (u i) (e0 i))
        (fun i => refreshShare1 2 (a' i) (s' i) (u i) (e1 i))
      mkRefreshBGVDecryptResidues 2 2 0 0 (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e0 i).coeffs,
         List.ofFn fun i => List.ofFn (e1 i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bgvDecrypt 2 ct' (fun i => mkPartial 2 ct' i (s' i) (eSm i))).coeffs) ∧
    (∀ (ct : MKCiphertext 2 0 0) (a' s' : Fin 2 → Negacyclic (ZMod 0) 0)
      (s : Fin 2 → Negacyclic (ZMod 0) 0) (u : Fin 2 → Negacyclic (ZMod 0) 0)
      (e0 e1 eSm : Fin 2 → Negacyclic ℤ 0),
      mkBfvRefreshDecryptResidues 0 0 0 0 (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         polyVecResidues fun i => (u i).coeffs, List.ofFn fun i => List.ofFn (e0 i).coeffs,
         List.ofFn fun i => List.ofFn (e1 i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) = []) ∧
    (∀ (ct : MKCiphertext 1 1 1) (a' s' : Fin 1 → Negacyclic (ZMod 2) 1)
      (s : Fin 1 → Negacyclic (ZMod 1) 1) (u e0 e1 eSm : Fin 1 → Negacyclic ℤ 1),
      let ct' := mkRefreshCombine ct a' (fun i => mkRefreshShare0 2 ct i (s i) (u i) (e0 i))
        (fun i => refreshShare1 2 (a' i) (s' i) (u i) (e1 i))
      mkRefreshBGVDecryptResidues 1 2 1 2 (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e0 i).coeffs,
         List.ofFn fun i => List.ofFn (e1 i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bgvDecrypt 2 ct' (fun i => mkPartial 2 ct' i (s' i) (eSm i))).coeffs) ∧
    (∀ (ct : MKCiphertext 1 1 0) (a' s' : Fin 1 → Negacyclic (ZMod 1) 1)
      (s : Fin 1 → Negacyclic (ZMod 0) 1) (u e0 e1 eSm : Fin 1 → Negacyclic ℤ 1),
      mkRefreshBGVDecryptResidues 1 1 0 1 (mkCtResidues ct) (polyVecResidues fun i => (a' i).coeffs)
        ⟨polyVecResidues fun i => (s i).coeffs, polyVecResidues fun i => (s' i).coeffs,
         List.ofFn fun i => List.ofFn (u i).coeffs, List.ofFn fun i => List.ofFn (e0 i).coeffs,
         List.ofFn fun i => List.ofFn (e1 i).coeffs⟩
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) = [0]) ∧
    (mkRefreshBGVDecryptResidues 1 0 0 3 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] = [1] ∧
      mkRefreshBGVDecryptResidues 1 0 0 3 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] =
        polyResidues (bgvDecrypt 0
          (mkRefreshCombine ct010m e0_3 (fun i => mkRefreshShare0 0 ct010m i (e0_0 i) (e0_Z i)
            (e0_Z i)) (fun i => refreshShare1 0 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i)))
          e0_3).coeffs) ∧
    (mkRefreshBGVDecryptResidues 1 2 0 3 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] = [1] ∧
      mkRefreshBGVDecryptResidues 1 2 0 3 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] =
        polyResidues (bgvDecrypt 2
          (mkRefreshCombine ct010m e0_3 (fun i => mkRefreshShare0 2 ct010m i (e0_0 i) (e0_Z i)
            (e0_Z i)) (fun i => refreshShare1 2 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i)))
          e0_3).coeffs) := by
  intro ct010m e0_0 e0_3 e0_Z
  refine ⟨fun ct a' s' s u e0 e1 eSm => mkRefreshBGVDecryptResidues_eq
      (fun _ _ h => absurd h (by decide)) (fun _ _ h => by omega) ct a' s' s u e0 e1 eSm,
    fun ct a' s' s u e0 e1 eSm => (mkBfvRefreshDecryptResidues_eq ct a' s' s u e0 e1 eSm).trans rfl,
    fun ct a' s' s u e0 e1 eSm => mkRefreshBGVDecryptResidues_eq
      (fun _ _ _ _ => by decide) (fun _ _ _ => by decide) ct a' s' s u e0 e1 eSm,
    fun ct a' s' s u e0 e1 eSm => (mkRefreshBGVDecryptResidues_eq (fun _ h => absurd rfl h)
      (fun _ h => absurd rfl h) ct a' s' s u e0 e1 eSm).trans (by
        simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]),
    ⟨by decide +kernel, mkRefreshBGVDecryptResidues_eq
      (fun _ _ _ h => by omega) (fun _ _ _ => by decide) ct010m e0_3 e0_3 e0_0 e0_Z e0_Z e0_Z
      e0_Z⟩,
    ⟨by decide +kernel, mkRefreshBGVDecryptResidues_eq
      (fun _ _ _ h => by omega) (fun _ _ _ => by decide) ct010m e0_3 e0_3 e0_0 e0_Z e0_Z e0_Z
      e0_Z⟩⟩

-- Guard separations for `mkRefreshShare0Residues_eq`, `mkBfvRefreshShare0Residues_eq`, and
-- every retained disjunct of `mkRefreshCombineResidues_eq` and `mkBfvRefreshCombineResidues_eq`.
private example :
    let ct10z : MKCiphertext 1 1 0 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let ct010m : MKCiphertext 0 1 0 := { masks := Fin.elim0, body := ⟨![-1]⟩ }
    let ct013 : MKCiphertext 0 1 3 := { masks := Fin.elim0, body := ⟨![2]⟩ }
    let ct211 : MKCiphertext 2 1 1 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let ct213 : MKCiphertext 2 1 3 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let z10 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => ⟨![0]⟩
    let z12 : Fin 1 → Negacyclic (ZMod 2) 1 := fun _ => ⟨![0]⟩
    let z20 : Fin 2 → Negacyclic (ZMod 0) 1 := fun _ => ⟨![0]⟩
    let z21 : Fin 2 → Negacyclic (ZMod 1) 1 := fun _ => ⟨![0]⟩
    let z23 : Fin 2 → Negacyclic (ZMod 3) 1 := fun _ => ⟨![0]⟩
    let e0_0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let e0_3 : Fin 0 → Negacyclic (ZMod 3) 1 := Fin.elim0
    let h10m : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => ⟨![-1]⟩
    let e2p : Fin 2 → Negacyclic (ZMod 0) 1 := fun i => if i = 0 then ⟨![1]⟩ else ⟨![-1]⟩
    -- `mkRefreshShare0Residues_eq` (`q = 0, d = 1`) and `mkBfvRefreshShare0Residues_eq`
    mkRefreshShare0Residues 1 0 0 (mkCtResidues ct10z) 0 [0] [-1] [0] ≠
      polyResidues (mkRefreshShare0 0 ct10z 0 (z10 0) ⟨![-1]⟩ ⟨![0]⟩).coeffs ∧
    mkBfvRefreshShare0Residues 1 2 0 (mkCtResidues ct10z) 0 [0] [0] [-1] ≠
      polyResidues (mkBfvRefreshShare0 2 ct10z 0 (z10 0) ⟨![0]⟩ ⟨![-1]⟩).coeffs ∧
    -- `mkRefreshCombineResidues_eq`: `hq` (`n ≠ 0` and `2 < Q`), `hQ` (`1 < n`, `n = 1 ∧ q ≠ 1`,
    -- `2 < q`)
    mkRefreshCombineResidues 1 0 2 (mkCtResidues ct10z) [[0]] [[1]] [[0]] ≠
      mkCtResidues (mkRefreshCombine ct10z z12 h10m z12) ∧
    mkRefreshCombineResidues 1 0 3 (mkCtResidues ct010m) [] [] [] ≠
      mkCtResidues (mkRefreshCombine ct010m e0_3 e0_0 e0_3) ∧
    mkRefreshCombineResidues 1 1 0 (mkCtResidues ct211) [[0], [0]] [[0], [0]] [[1], [1]] ≠
      mkCtResidues (mkRefreshCombine ct211 z20 z21 e2p) ∧
    mkRefreshCombineResidues 1 0 0 (mkCtResidues ct10z) [[0]] [[1]] [[0]] ≠
      mkCtResidues (mkRefreshCombine ct10z z10 h10m z10) ∧
    mkRefreshCombineResidues 1 3 0 (mkCtResidues ct013) [] [] [] ≠
      mkCtResidues (mkRefreshCombine ct013 e0_0 e0_3 e0_0) ∧
    -- `mkBfvRefreshCombineResidues_eq` (`Q = 0, n = 2`)
    mkBfvRefreshCombineResidues 1 2 3 0 (mkCtResidues ct213) [[0], [0]] [[0], [0]] [[1], [1]] ≠
      mkCtResidues (mkBfvRefreshCombine 2 ct213 z20 z23 e2p) := by
  intro ct10z ct010m ct013 ct211 ct213 z10 z12 z20 z21 z23 e0_0 e0_3 h10m e2p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL : mkRefreshShare0Residues 1 0 0 (mkCtResidues ct10z) 0 [0] [-1] [0] = [0] := by
      decide +kernel
    have hR : polyResidues (mkRefreshShare0 0 ct10z 0 (z10 0) ⟨![-1]⟩ ⟨![0]⟩).coeffs = [1] := by
      decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : mkBfvRefreshShare0Residues 1 2 0 (mkCtResidues ct10z) 0 [0] [0] [-1] = [0] := by
      decide +kernel
    have hR : polyResidues (mkBfvRefreshShare0 2 ct10z 0 (z10 0) ⟨![0]⟩ ⟨![-1]⟩).coeffs = [1] := by
      decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : (mkRefreshCombineResidues 1 0 2 (mkCtResidues ct10z) [[0]] [[1]] [[0]]).body =
        [0] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct10z z12 h10m z12)).body = [1] := by decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshCombineResidues 1 0 3 (mkCtResidues ct010m) [] [] []).body = [1] := by
      decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct010m e0_3 e0_0 e0_3)).body = [2] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshCombineResidues 1 1 0 (mkCtResidues ct211) [[0], [0]] [[0], [0]]
        [[1], [1]]).body = [2] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct211 z20 z21 e2p)).body = [0] := by decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshCombineResidues 1 0 0 (mkCtResidues ct10z) [[0]] [[1]] [[0]]).body =
        [0] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct10z z10 h10m z10)).body = [1] := by decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshCombineResidues 1 3 0 (mkCtResidues ct013) [] [] []).body = [0] := by
      decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct013 e0_0 e0_3 e0_0)).body = [1] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkBfvRefreshCombineResidues 1 2 3 0 (mkCtResidues ct213) [[0], [0]] [[0], [0]]
        [[1], [1]]).body = [2] := by decide +kernel
    have hR : (mkCtResidues (mkBfvRefreshCombine 2 ct213 z20 z23 e2p)).body = [0] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)

-- Guard separations for every retained disjunct of `mkRefreshRoundResidues_eq` and
-- `mkBfvRefreshRoundResidues_eq`.
private example :
    let ct10z : MKCiphertext 1 1 0 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let ct010m : MKCiphertext 0 1 0 := { masks := Fin.elim0, body := ⟨![-1]⟩ }
    let ct013 : MKCiphertext 0 1 3 := { masks := Fin.elim0, body := ⟨![2]⟩ }
    let ct111 : MKCiphertext 1 1 1 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let z10 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => ⟨![0]⟩
    let z11 : Fin 1 → Negacyclic (ZMod 1) 1 := fun _ => ⟨![0]⟩
    let z12 : Fin 1 → Negacyclic (ZMod 2) 1 := fun _ => ⟨![0]⟩
    let e0_0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let e0_3 : Fin 0 → Negacyclic (ZMod 3) 1 := Fin.elim0
    let e0_Z : Fin 0 → Negacyclic ℤ 1 := Fin.elim0
    let u1p : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨![1]⟩
    let u1m : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨![-1]⟩
    let e1m : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨![-1]⟩
    -- `mkRefreshRoundResidues_eq`: `hq` (`n ≠ 0` and `2 < Q`), `hQ` (`n ≠ 0` and `2 < q`)
    mkRefreshRoundResidues 1 0 2 0 (mkCtResidues ct10z) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩ ≠
      mkCtResidues (mkRefreshCombine ct10z z12
        (fun i => mkRefreshShare0 0 ct10z i (z10 i) (u1m i) ⟨![0]⟩)
        (fun i => refreshShare1 0 (z12 i) (z12 i) (u1m i) ⟨![0]⟩)) ∧
    mkRefreshRoundResidues 1 0 3 0 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ ≠
      mkCtResidues (mkRefreshCombine ct010m e0_3
        (fun i => mkRefreshShare0 0 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i))) ∧
    mkRefreshRoundResidues 1 1 0 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[1]], [[0]], [[0]]⟩ ≠
      mkCtResidues (mkRefreshCombine ct111 z10
        (fun i => mkRefreshShare0 0 ct111 i (z11 i) (u1p i) ⟨![0]⟩)
        (fun i => refreshShare1 0 (z10 i) (z10 i) (u1p i) ⟨![0]⟩)) ∧
    mkRefreshRoundResidues 1 3 0 0 (mkCtResidues ct013) [] ⟨[], [], [], [], []⟩ ≠
      mkCtResidues (mkRefreshCombine ct013 e0_0
        (fun i => mkRefreshShare0 0 ct013 i (e0_3 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i))) ∧
    -- `mkBfvRefreshRoundResidues_eq` (`Q = 0, n = 1, t = 0`)
    mkBfvRefreshRoundResidues 1 0 1 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[0]], [[0]], [[-1]]⟩ ≠
      mkCtResidues (mkBfvRefreshCombine 0 ct111 z10
        (fun i => mkBfvRefreshShare0 0 ct111 i (z11 i) (z10 i) ⟨![0]⟩)
        (fun i => bfvRefreshShare1 0 (z10 i) (z10 i) (z10 i) (e1m i))) := by
  intro ct10z ct010m ct013 ct111 z10 z11 z12 e0_0 e0_3 e0_Z u1p u1m e1m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hL : (mkRefreshRoundResidues 1 0 2 0 (mkCtResidues ct10z) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩).body = [1] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct10z z12
        (fun i => mkRefreshShare0 0 ct10z i (z10 i) (u1m i) ⟨![0]⟩)
        (fun i => refreshShare1 0 (z12 i) (z12 i) (u1m i) ⟨![0]⟩))).body = [0] := by decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshRoundResidues 1 0 3 0 (mkCtResidues ct010m) []
        ⟨[], [], [], [], []⟩).body = [1] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct010m e0_3
        (fun i => mkRefreshShare0 0 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i)))).body = [2] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshRoundResidues 1 1 0 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[1]], [[0]], [[0]]⟩).body = [0] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct111 z10
        (fun i => mkRefreshShare0 0 ct111 i (z11 i) (u1p i) ⟨![0]⟩)
        (fun i => refreshShare1 0 (z10 i) (z10 i) (u1p i) ⟨![0]⟩))).body = [1] := by decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkRefreshRoundResidues 1 3 0 0 (mkCtResidues ct013) []
        ⟨[], [], [], [], []⟩).body = [0] := by decide +kernel
    have hR : (mkCtResidues (mkRefreshCombine ct013 e0_0
        (fun i => mkRefreshShare0 0 ct013 i (e0_3 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i)))).body = [1] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)
  · have hL : (mkBfvRefreshRoundResidues 1 0 1 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[0]], [[0]], [[-1]]⟩).body = [0] := by decide +kernel
    have hR : (mkCtResidues (mkBfvRefreshCombine 0 ct111 z10
        (fun i => mkBfvRefreshShare0 0 ct111 i (z11 i) (z10 i) ⟨![0]⟩)
        (fun i => bfvRefreshShare1 0 (z10 i) (z10 i) (z10 i) (e1m i)))).body = [1] := by
      decide +kernel
    exact fun h => absurd (hL ▸ hR ▸ congrArg MKCtResidues.body h) (by decide)

-- Guard separations for every retained disjunct of `mkRefreshBGVDecryptResidues_eq`:
-- `hq` (`n ≠ 0` and `2 < Q ∧ 2 < t`) and `hQ` (`n ≠ 0`, `2 < q`, and `2 < t`).
private example :
    let ct10z : MKCiphertext 1 1 0 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let ct010m : MKCiphertext 0 1 0 := { masks := Fin.elim0, body := ⟨![-1]⟩ }
    let ct013 : MKCiphertext 0 1 3 := { masks := Fin.elim0, body := ⟨![2]⟩ }
    let ct111 : MKCiphertext 1 1 1 := { masks := fun _ => ⟨![0]⟩, body := ⟨![0]⟩ }
    let z10 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => ⟨![0]⟩
    let z11 : Fin 1 → Negacyclic (ZMod 1) 1 := fun _ => ⟨![0]⟩
    let z12 : Fin 1 → Negacyclic (ZMod 2) 1 := fun _ => ⟨![0]⟩
    let e0_0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let e0_3 : Fin 0 → Negacyclic (ZMod 3) 1 := Fin.elim0
    let e0_Z : Fin 0 → Negacyclic ℤ 1 := Fin.elim0
    let u1m : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨![-1]⟩
    let e1z : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨![0]⟩
    let ctA := mkRefreshCombine ct10z z12
      (fun i => mkRefreshShare0 0 ct10z i (z10 i) (u1m i) (e1z i))
      (fun i => refreshShare1 0 (z12 i) (z12 i) (u1m i) (e1z i))
    let ctB := mkRefreshCombine ct111 z10
      (fun i => mkRefreshShare0 0 ct111 i (z11 i) (e1z i) (e1z i))
      (fun i => refreshShare1 0 (z10 i) (z10 i) (u1m i) (e1z i))
    mkRefreshBGVDecryptResidues 1 0 0 2 (mkCtResidues ct10z) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩ [[0]] ≠
      polyResidues (bgvDecrypt 0 ctA (fun i => mkPartial 0 ctA i (z12 i) (e1z i))).coeffs ∧
    mkRefreshBGVDecryptResidues 1 3 0 3 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] ≠
      polyResidues (bgvDecrypt 3 (mkRefreshCombine ct010m e0_3
        (fun i => mkRefreshShare0 3 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 3 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i))) e0_3).coeffs ∧
    mkRefreshBGVDecryptResidues 1 0 1 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩ [[0]] ≠
      polyResidues (bgvDecrypt 0 ctB (fun i => mkPartial 0 ctB i (z10 i) (e1z i))).coeffs ∧
    mkRefreshBGVDecryptResidues 1 0 3 0 (mkCtResidues ct013) [] ⟨[], [], [], [], []⟩ [] ≠
      polyResidues (bgvDecrypt 0 (mkRefreshCombine ct013 e0_0
        (fun i => mkRefreshShare0 0 ct013 i (e0_3 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i))) e0_0).coeffs ∧
    mkRefreshBGVDecryptResidues 1 3 0 0 (mkCtResidues ct010m) [] ⟨[], [], [], [], []⟩ [] ≠
      polyResidues (bgvDecrypt 3 (mkRefreshCombine ct010m e0_0
        (fun i => mkRefreshShare0 3 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 3 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i))) e0_0).coeffs := by
  intro ct10z ct010m ct013 ct111 z10 z11 z12 e0_0 e0_3 e0_Z u1m e1z ctA ctB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hL : mkRefreshBGVDecryptResidues 1 0 0 2 (mkCtResidues ct10z) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩ [[0]] = [1] := by decide +kernel
    have hR : polyResidues (bgvDecrypt 0 ctA
        (fun i => mkPartial 0 ctA i (z12 i) (e1z i))).coeffs = [0] := by decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : mkRefreshBGVDecryptResidues 1 3 0 3 (mkCtResidues ct010m) []
        ⟨[], [], [], [], []⟩ [] = [1] := by decide +kernel
    have hR : polyResidues (bgvDecrypt 3 (mkRefreshCombine ct010m e0_3
        (fun i => mkRefreshShare0 3 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 3 (e0_3 i) (e0_3 i) (e0_Z i) (e0_Z i))) e0_3).coeffs = [2] := by
      decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : mkRefreshBGVDecryptResidues 1 0 1 0 (mkCtResidues ct111) [[0]]
        ⟨[[0]], [[0]], [[-1]], [[0]], [[0]]⟩ [[0]] = [0] := by decide +kernel
    have hR : polyResidues (bgvDecrypt 0 ctB
        (fun i => mkPartial 0 ctB i (z10 i) (e1z i))).coeffs = [1] := by decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : mkRefreshBGVDecryptResidues 1 0 3 0 (mkCtResidues ct013) []
        ⟨[], [], [], [], []⟩ [] = [0] := by decide +kernel
    have hR : polyResidues (bgvDecrypt 0 (mkRefreshCombine ct013 e0_0
        (fun i => mkRefreshShare0 0 ct013 i (e0_3 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 0 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i))) e0_0).coeffs = [1] := by
      decide +kernel
    exact hL ▸ hR ▸ by decide
  · have hL : mkRefreshBGVDecryptResidues 1 3 0 0 (mkCtResidues ct010m) []
        ⟨[], [], [], [], []⟩ [] = [1] := by decide +kernel
    have hR : polyResidues (bgvDecrypt 3 (mkRefreshCombine ct010m e0_0
        (fun i => mkRefreshShare0 3 ct010m i (e0_0 i) (e0_Z i) (e0_Z i))
        (fun i => refreshShare1 3 (e0_0 i) (e0_0 i) (e0_Z i) (e0_Z i))) e0_0).coeffs = [2] := by
      decide +kernel
    exact hL ▸ hR ▸ by decide

end Cslib.Crypto.RLWE.MultiKey
