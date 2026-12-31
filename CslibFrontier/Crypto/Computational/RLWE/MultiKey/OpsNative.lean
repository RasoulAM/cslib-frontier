/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism.Native
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BFV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Native
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.DecryptNative

import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key RLWE Decryption, BFV/CKKS, and Automorphisms

Provides full-input polynomial-time native residue-list realizations, semantic equivalences
under zero-collapse guards, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime`
witnesses, and active/boundary/guard-separation witnesses for the multi-key Ring-LWE operations in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFV.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Automorphism.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], and [FanVercauteren2012]):

1. **1-round partial decryption, share combination, and BFV/BGV final decryption**
   (`mkPartialResidues`, `mkPartialsZip`, `mkCombineResidues`, `mkBFVDecryptResidues`,
   `mkBGVDecryptResidues`): reuses `ThresholdFHE.partialScaledResidues`,
   `ThresholdFHE.combineResidues`, `ThresholdFHE.bfvDecryptResidues`, and
   `ThresholdFHE.bgvDecryptResidues`, with `mkPartialsZip` calling `mkPartialResidues` linearly
   over zipped masks, shares, and smudging noise lists.
2. **BFV rescaled multiplication** (`mkBFVTensorMulResidues`, `mkBFVMulResidues`): reuses
   `valMinAbsResidue`, `negacyclicMulIntResidues`, `BFV.roundScaleResidues`, and `mkRelinResidues`.
3. **CKKS modulus rescaling and multiply-relinearize-rescale** (`mkRescaleResidues`,
   `mkCKKSMulRescaleResidues`): reuses `ZMod.modulusSwitchResidue` and `mkBGVMulResidues`.
4. **Galois automorphism and per-party key-switching** (`mkMapAutResidues`,
   `mkAutomorphKeySwitchResidues`): reuses `galoisAutomorphResidues` (exponent reduced modulo
   `2 * d`) and `keySwitchResidues`, with `mkAutomorphKeySwitchResidues` calling `mkMapAutResidues`.
5. **End-to-end pipelines** (`mkBFVEvalDecryptResidues`, `mkCKKSEvalAutRescaleResidues`,
   `mkBGVAutDecryptResidues`) and the named binary `enc_structure` parameter record
   `MKCKKSAutMulParams` / `encMKCKKSAutMulParams`.

## Scope

All native definitions are computable and reuse `MKCtResidues`, `MKQuadCtResidues`,
`MKRelinKeyResidues`, and their `enc_structure` encodings from
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean`. Only the ring degree `d` uses unary
`encUnary` (and `mkRescaleResidues` uses binary encodings exclusively with no `d` parameter);
party counts are derived from list lengths, and all moduli (`t`, `q`, `q'`), `η`, gadget
parameters (`b`, `ℓ`, `bAk`, `ellAk`), party index `i`, automorphism exponent `g`, keys, shares,
smudging noise lists, and ciphertexts use binary encodings (`encNat` / `encIntBin`).

Six semantic equivalences hold unconditionally for all `n, d, t, q, q', b, ℓ` (including `q = 0`,
`q' = 0`, `t ∈ {0, 1}`, `d = 0`, `n = 0`): `mkBFVDecryptResidues_eq`, `mkBFVTensorMulResidues_eq`,
`mkBFVMulResidues_eq`, `mkRescaleResidues_eq`, `mkCKKSMulRescaleResidues_eq`, and
`mkBFVEvalDecryptResidues_eq`. `mkCKKSEvalAutRescaleResidues_eq` holds unconditionally in
`n, d, q, q', b, ℓ, bAk, ellAk` assuming `Odd g`. The remaining seven carry zero-collapse `0 < q`
guards: `d ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q` (`mkPartialResidues_eq`),
`d ≠ 0 → n ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q` (`mkPartialsZip_eq`),
`d ≠ 0 → n ≠ 0 → 0 < q` (`mkCombineResidues_eq`),
`d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < t) → 0 < q` (`mkBGVDecryptResidues_eq`),
`1 < d → g % (2 * d) ≠ 1 → 0 < q` (`mkMapAutResidues_eq`),
`d ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < d ∧ g % (2 * d) ≠ 1)) → 0 < q`
(`mkAutomorphKeySwitchResidues_eq`), and
`d ≠ 0 → t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨ (1 < d ∧ g % (2 * d) ≠ 1) ∨ 2 < t) → 0 < q`
(`mkBGVAutDecryptResidues_eq`). All four automorphism theorems (`mkMapAutResidues_eq`,
`mkAutomorphKeySwitchResidues_eq`, `mkCKKSEvalAutRescaleResidues_eq`, and
`mkBGVAutDecryptResidues_eq`) assume `Odd g` (not `Nat.Coprime g d`). The pipeline witnesses
compose `mkBFVMulResidues`/`mkAutomorphKeySwitchResidues`, `mkPartialsZip`, and
`mkBFVDecryptResidues`/`mkBGVDecryptResidues` (or `mkBGVMulResidues`,
`mkAutomorphKeySwitchResidues`, and `mkRescaleResidues`). Noise bounds, smudging simulation, and
computational security reductions live in the algebraic modules. Headline theorems are collected in
`CslibFrontierResults.Entries.MultiKeyOpsNative`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKCKKSAutMulParams`,
  `Cslib.Crypto.RLWE.MultiKey.encMKCKKSAutMulParams`: gadget and automorphism exponent record and
  binary `enc_structure` encoding for `mkCKKSEvalAutRescaleResidues`.
* `Cslib.Crypto.RLWE.MultiKey.mkPartialResidues`, `Cslib.Crypto.RLWE.MultiKey.mkPartialsZip`,
  `Cslib.Crypto.RLWE.MultiKey.mkCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVDecryptResidues`: native 1-round partial decryption, linear
  zipped partywise partial decryption, share combination, and final BFV/BGV decryption.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVTensorMulResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVMulResidues`: native multi-key BFV rescaled tensor product and
  multiplication.
* `Cslib.Crypto.RLWE.MultiKey.mkRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescaleResidues`: native multi-key CKKS rescaling and
  multiply-relinearize-rescale.
* `Cslib.Crypto.RLWE.MultiKey.mkMapAutResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitchResidues`: native multi-key Galois automorphism
  and per-party automorphism key-switching.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVEvalDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSEvalAutRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVAutDecryptResidues`: end-to-end native multi-key pipelines.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkPartialResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkPartialsZip_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVTensorMulResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVMulResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkMapAutResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVEvalDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSEvalAutRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVAutDecryptResidues_eq`: semantic equivalences on canonical
  residue projections under zero-collapse guards.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkPartialResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkPartialsZip`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVTensorMulResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVMulResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCKKSMulRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkMapAutResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkAutomorphKeySwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVEvalDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCKKSEvalAutRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVAutDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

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

/-! ### 1. Parameter Records and Native Operations -/

/-- Gadget and automorphism exponent parameters for `mkCKKSEvalAutRescaleResidues`. -/
@[ext] structure MKCKKSAutMulParams where
  /-- Relinearization gadget bit-width. -/
  b : ℕ
  /-- Relinearization gadget digit count. -/
  ell : ℕ
  /-- Automorphism key-switching gadget bit-width. -/
  bAk : ℕ
  /-- Automorphism key-switching gadget digit count. -/
  ellAk : ℕ
  /-- Odd automorphism exponent `g`. -/
  g : ℕ
  deriving DecidableEq

/-- Binary encoding of `MKCKKSAutMulParams` via `enc_structure`. -/
enc_structure encMKCKKSAutMulParams : MKCKKSAutMulParams where
  b : encNat, ell : encNat, bAk : encNat, ellAk : encNat, g : encNat

/-- Native 1-round smudged multi-key partial decryption share for party `i`, reusing
`ThresholdFHE.partialScaledResidues`. -/
@[expose] def mkPartialResidues (d q η : ℕ) (ct : MKCtResidues) (i : ℕ)
    (s_i : List ℕ) (e_sm_i : List ℤ) : List ℕ :=
  ThresholdFHE.partialScaledResidues d q (η : ℤ) (ct.masks.getD i [], ct.body) s_i e_sm_i

/-- Linear residue-list realization of partywise `mkPartial`, zipping `ct.masks`, `s`, and `e_sm`
and delegating each entry to `mkPartialResidues`. -/
@[expose] def mkPartialsZip (d q η : ℕ) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List (List ℕ) :=
  (ct.masks.zip (s.zip e_sm)).map fun (m, si, ei) =>
    mkPartialResidues d q η ⟨[m], ct.body⟩ 0 si ei

/-- Native combination of multi-key partial decryption shares, reusing
`ThresholdFHE.combineResidues`. -/
@[expose] def mkCombineResidues (d q : ℕ) (ct : MKCtResidues)
    (shares : List (List ℕ)) : List ℕ :=
  ThresholdFHE.combineResidues d q ([], ct.body) shares

/-- Native final multi-key BFV decryption from partial decryption shares, reusing
`ThresholdFHE.bfvDecryptResidues`. -/
@[expose] def mkBFVDecryptResidues (d t q : ℕ) (ct : MKCtResidues)
    (shares : List (List ℕ)) : List ℕ :=
  ThresholdFHE.bfvDecryptResidues d t q ([], ct.body) shares

/-- Native final multi-key BGV decryption from partial decryption shares, reusing
`ThresholdFHE.bgvDecryptResidues`. -/
@[expose] def mkBGVDecryptResidues (d t q : ℕ) (ct : MKCtResidues)
    (shares : List (List ℕ)) : List ℕ :=
  ThresholdFHE.bgvDecryptResidues d t q ([], ct.body) shares

/-- Native multi-key BFV rescaled tensor product using centered integer lifts,
`negacyclicMulIntResidues`, and `BFV.roundScaleResidues`. -/
@[expose] def mkBFVTensorMulResidues (d t q : ℕ) (ct₁ ct₂ : MKCtResidues) : MKQuadCtResidues :=
  let a₁ := ct₁.masks.map fun m => (padResidues d q m).map (valMinAbsResidue q)
  let b₁ := (padResidues d q ct₁.body).map (valMinAbsResidue q)
  let a₂ := ct₂.masks.map fun m => (padResidues d q m).map (valMinAbsResidue q)
  let b₂ := (padResidues d q ct₂.body).map (valMinAbsResidue q)
  let c0 := BFV.roundScaleResidues d t q (negacyclicMulIntResidues d b₁ b₂)
  let c1 := (a₁.zip a₂).map fun p =>
    let s1 := negacyclicMulIntResidues d p.1 b₂
    let s2 := negacyclicMulIntResidues d p.2 b₁
    BFV.roundScaleResidues d t q ((s1.zip s2).map fun pair => -(pair.1 + pair.2))
  let c2 := a₁.map fun x => a₂.map fun y =>
    BFV.roundScaleResidues d t q (negacyclicMulIntResidues d x y)
  ⟨c0, c1, c2⟩

/-- Native multi-key BFV multiplication: `mkBFVTensorMulResidues` followed by `mkRelinResidues`. -/
@[expose] def mkBFVMulResidues (d t q b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (ct₁ ct₂ : MKCtResidues) : MKCtResidues :=
  mkRelinResidues d q b ℓ a' rks (mkBFVTensorMulResidues d t q ct₁ ct₂)

/-- Native coefficientwise multi-key CKKS modulus rescaling from `q` to `q'` via
`ZMod.modulusSwitchResidue` (independent of degree `d`). -/
@[expose] def mkRescaleResidues (q q' : ℕ) (ct : MKCtResidues) : MKCtResidues where
  masks := ct.masks.map fun p => p.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)
  body := ct.body.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)

/-- Native multi-key CKKS multiplication, non-interactive relinearization, and modulus rescaling
from `q` to `q'`, composing `mkBGVMulResidues` with `mkRescaleResidues`. -/
@[expose] def mkCKKSMulRescaleResidues (d q q' b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (ct₁ ct₂ : MKCtResidues) : MKCtResidues :=
  mkRescaleResidues q q' (mkBGVMulResidues d q b ℓ a' rks ct₁ ct₂)

/-- Native multi-key ring endomorphism `τ_g` (`g` reduced modulo `2 * d`, `0` at `d = 0`), reusing
`galoisAutomorphResidues`. -/
@[expose] def mkMapAutResidues (d q g : ℕ) (ct : MKCtResidues) : MKCtResidues :=
  let g' := if d = 0 then 0 else g % (2 * d)
  { masks := ct.masks.map (galoisAutomorphResidues d q g')
    body := galoisAutomorphResidues d q g' ct.body }

/-- Native non-interactive per-party multi-key automorphism key-switching, calling
`mkMapAutResidues` and `keySwitchResidues`. -/
@[expose] def mkAutomorphKeySwitchResidues (d q b ℓ g : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct : MKCtResidues) : MKCtResidues :=
  let mapped := mkMapAutResidues d q g ct
  let zero := List.replicate d 0
  let kss := (rotKeys.zip mapped.masks).map fun (ksk, m) =>
    keySwitchResidues d q b ℓ ksk (m, zero)
  { masks := kss.map Prod.fst
    body := addResidues q (padResidues d q mapped.body)
      ((kss.map Prod.snd).foldl (addResidues q) (List.replicate d 0)) }

/-- End-to-end native multi-key BFV pipeline: `mkBFVMulResidues`, `mkPartialsZip` (`η = 1`), and
`mkBFVDecryptResidues`. -/
@[expose] def mkBFVEvalDecryptResidues (d t q b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (ct₁ ct₂ : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let prod := mkBFVMulResidues d t q b ℓ a' rks ct₁ ct₂
  mkBFVDecryptResidues d t q prod (mkPartialsZip d q 1 prod s e_sm)

/-- End-to-end native multi-key CKKS pipeline: `mkBGVMulResidues`, `mkAutomorphKeySwitchResidues`,
and `mkRescaleResidues` from `q` to `q'`. -/
@[expose] def mkCKKSEvalAutRescaleResidues (d q q' : ℕ) (p : MKCKKSAutMulParams)
    (a' : List (List ℕ)) (rks : List MKRelinKeyResidues)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct₁ ct₂ : MKCtResidues) : MKCtResidues :=
  let prod := mkBGVMulResidues d q p.b p.ell a' rks ct₁ ct₂
  let aut := mkAutomorphKeySwitchResidues d q p.bAk p.ellAk p.g rotKeys prod
  mkRescaleResidues q q' aut

/-- End-to-end native multi-key BGV pipeline: `mkAutomorphKeySwitchResidues`, `mkPartialsZip`
(`η = t`), and `mkBGVDecryptResidues`. -/
@[expose] def mkBGVAutDecryptResidues (d t q b ℓ g : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let aut := mkAutomorphKeySwitchResidues d q b ℓ g rotKeys ct
  mkBGVDecryptResidues d t q aut (mkPartialsZip d q t aut s e_sm)

/-! ### 2. Semantic Equivalences -/

private theorem mkAutomorphKeySwitchResidues_lengths {d q b ℓ g : ℕ}
    {rotKeys : List (List (List ℕ × List ℕ))} {ct : MKCtResidues}
    (hm : ct.masks.length = rotKeys.length) :
    (mkAutomorphKeySwitchResidues d q b ℓ g rotKeys ct).masks.length = rotKeys.length ∧
      (∀ m ∈ (mkAutomorphKeySwitchResidues d q b ℓ g rotKeys ct).masks, m.length = d) ∧
      (mkAutomorphKeySwitchResidues d q b ℓ g rotKeys ct).body.length = d := by
  unfold mkAutomorphKeySwitchResidues mkMapAutResidues
  dsimp only
  refine ⟨by simp [hm], fun m hm' => ?_, by
    rw [length_addResidues, (by simp [padResidues] : (padResidues d q _).length = d),
      length_foldl_addResidues q d _ _ (by simp) fun _ hx => by
        obtain ⟨_, hx', rfl⟩ := List.mem_map.mp hx
        obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hx'
        rw [keySwitchResidues, keySwitchWithResidues, length_subResidues,
          (by simp [padResidues] : (padResidues d q _).length = d),
          (by simp [negacyclicInnerResidues] : (negacyclicInnerResidues d q _ _).length = d),
          min_self], min_self]⟩
  obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hm'
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hk
  rw [keySwitchResidues, keySwitchWithResidues, length_subResidues, List.length_replicate,
    (by simp [negacyclicInnerResidues] : (negacyclicInnerResidues d q _ _).length = d), min_self]

private theorem mkRescaleResidues_zero_of_lengths {n d q q' : ℕ} (hq : q = 0 ∨ q' = 0)
    {ct : MKCtResidues} (hlen : ct.masks.length = n)
    (hm : ∀ m ∈ ct.masks, m.length = d) (hb : ct.body.length = d) :
    mkRescaleResidues q q' ct = ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ := by
  have hmap (l : List ℕ) :
      l.map (fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)) =
        List.replicate l.length 0 :=
    List.ext_getElem (by simp) fun _ _ _ => by
      simp [Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one
        (q := q) (p := q') (by omega)]
  refine MKCtResidues.ext ?_ (by simp [mkRescaleResidues, hmap, hb])
  exact List.ext_getElem (by simp [mkRescaleResidues, hlen]) fun i hi _ => by
    simp only [mkRescaleResidues, List.getElem_map, List.getElem_replicate, hmap,
      hm _ (List.getElem_mem _)]

private theorem mkCtResidues_mkRescale_zero_of_or {n d q q' : ℕ} (hq : q = 0 ∨ q' = 0)
    (ct : MKCiphertext n d q) :
    mkCtResidues (mkRescale q q' ct) =
      ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ := by
  rw [mkRescale_eq_zero_of_le_one (q := q) (q' := q') (by omega) ct]
  exact MKCtResidues.ext (by simp [mkCtResidues, polyVecResidues, polyResidues_zero])
    (by simp [mkCtResidues, polyResidues_zero])

/-- `mkPartialResidues` agrees with `mkPartial` on canonical projections whenever
`d ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q`. -/
theorem mkPartialResidues_eq {n d q : ℕ} (η : ℕ)
    (hq : d ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q)
    (ct : MKCiphertext n d q) (i : Fin n)
    (s_i : Negacyclic (ZMod q) d) (e_sm_i : Negacyclic ℤ d) :
    mkPartialResidues d q η (mkCtResidues ct) i.val (polyResidues s_i.coeffs)
        (List.ofFn e_sm_i.coeffs) =
      polyResidues (mkPartial η ct i s_i e_sm_i).coeffs := by
  have hmask : (mkCtResidues ct).masks.getD i.val [] = polyResidues (ct.masks i).coeffs := by
    simp [mkCtResidues, polyVecResidues]
  rw [mkPartialResidues, hmask]
  exact ThresholdFHE.partialScaledResidues_eq (η : ℤ)
    (fun hd hc => hq hd (hc.imp id fun hne => by exact_mod_cast hne))
    ⟨ct.masks i, ct.body⟩ s_i e_sm_i

/-- `mkPartialsZip` agrees with partywise `mkPartial` on canonical projections whenever
`d ≠ 0 → n ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q`. -/
theorem mkPartialsZip_eq {n d q : ℕ} (η : ℕ)
    (hq : d ≠ 0 → n ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q)
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (e_sm : Fin n → Negacyclic ℤ d) :
    mkPartialsZip d q η (mkCtResidues ct)
        (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      List.ofFn fun i => polyResidues (mkPartial η ct i (s i) (e_sm i)).coeffs := by
  simp only [mkPartialsZip, mkCtResidues, polyVecResidues, Cslib.ForMathlib.List.zip3_ofFn,
    List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn <| funext fun i => by
    simpa [mkPartial, mkCtResidues, polyVecResidues] using
      mkPartialResidues_eq η (fun hd hc => hq hd (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hc)
        (⟨fun _ : Fin 1 => ct.masks i, ct.body⟩) 0 (s i) (e_sm i)

/-- `mkCombineResidues` agrees with `mkCombine` on canonical projections whenever
`d ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem mkCombineResidues_eq {n d q : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q)
    (ct : MKCiphertext n d q) (shares : Fin n → Negacyclic (ZMod q) d) :
    mkCombineResidues d q (mkCtResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs) =
      polyResidues (mkCombine ct shares).coeffs :=
  ThresholdFHE.combineResidues_eq hq ⟨0, ct.body⟩ shares

/-- Unconditional agreement between `mkBFVDecryptResidues` and `bfvDecrypt` (including `q = 0`,
`t ∈ {0, 1}`, `d = 0`, and `n = 0`). -/
theorem mkBFVDecryptResidues_eq {n d t q : ℕ}
    (ct : MKCiphertext n d q) (shares : Fin n → Negacyclic (ZMod q) d) :
    mkBFVDecryptResidues d t q (mkCtResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs) =
      polyResidues (bfvDecrypt t ct shares).coeffs :=
  ThresholdFHE.bfvDecryptResidues_eq ⟨0, ct.body⟩ shares

/-- `mkBGVDecryptResidues` agrees with `bgvDecrypt` on canonical projections whenever
`d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < t) → 0 < q`. -/
theorem mkBGVDecryptResidues_eq {n d t q : ℕ}
    (hq : d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < t) → 0 < q)
    (ct : MKCiphertext n d q) (shares : Fin n → Negacyclic (ZMod q) d) :
    mkBGVDecryptResidues d t q (mkCtResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs) =
      polyResidues (bgvDecrypt t ct shares).coeffs :=
  ThresholdFHE.bgvDecryptResidues_eq hq ⟨0, ct.body⟩ shares

/-- Unconditional agreement between `mkBFVTensorMulResidues` and `mkBFVTensorMul` for all
`n, d, t, q : ℕ` (including `q = 0`, `t ∈ {0, 1}`, `d = 0`, and `n = 0`). -/
theorem mkBFVTensorMulResidues_eq {n d t q : ℕ} (ct₁ ct₂ : MKCiphertext n d q) :
    mkBFVTensorMulResidues d t q (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkQuadCtResidues (mkBFVTensorMul t ct₁ ct₂) := by
  cases q with
  | zero =>
    have h0 (p : Negacyclic ℤ d) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
    have hrs (l : List ℤ) : BFV.roundScaleResidues d t 0 l = List.replicate d 0 := by
      simp [BFV.roundScaleResidues]
    refine MKQuadCtResidues.ext ?_ ?_ ?_
    · simp [mkBFVTensorMulResidues, mkQuadCtResidues, mkBFVTensorMul, hrs, h0, polyResidues_zero]
    · simp only [mkBFVTensorMulResidues, mkQuadCtResidues, mkCtResidues, mkBFVTensorMul,
        polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hrs,
        h0]
      exact congrArg List.ofFn <| funext fun _ => polyResidues_zero.symm
    · simp only [mkBFVTensorMulResidues, mkQuadCtResidues, mkCtResidues, mkBFVTensorMul,
        polyVecResidues, List.map_ofFn, Function.comp_def, hrs, h0]
      exact congrArg List.ofFn <| funext fun _ =>
        congrArg List.ofFn <| funext fun _ => polyResidues_zero.symm
  | succ q =>
    have hcl (p : Negacyclic (ZMod (q + 1)) d) :
        (padResidues d (q + 1) (polyResidues p.coeffs)).map (valMinAbsResidue (q + 1)) =
          List.ofFn (centerLiftPoly p).coeffs := by
      rw [padResidues_polyResidues, polyResidues, List.map_ofFn]
      exact congrArg List.ofFn <| funext fun i => by simp [valMinAbsResidue_val]
    refine MKQuadCtResidues.ext ?_ ?_ ?_
    · simp only [mkBFVTensorMulResidues, mkQuadCtResidues, mkCtResidues, mkBFVTensorMul, hcl,
        negacyclicMulIntResidues_ofFn, ← Negacyclic.coeffs_mul, BFV.roundScaleResidues_eq]
    · simp only [mkBFVTensorMulResidues, mkQuadCtResidues, mkCtResidues, mkBFVTensorMul,
        polyVecResidues, List.map_ofFn, Cslib.ForMathlib.List.zip_ofFn, Function.comp_def, hcl,
        negacyclicMulIntResidues_ofFn, ← Negacyclic.coeffs_mul]
      refine congrArg List.ofFn <| funext fun j => ?_
      rw [show (List.ofFn fun i =>
            -((centerLiftPoly (ct₁.masks j) * centerLiftPoly ct₂.body).coeffs i +
              (centerLiftPoly (ct₂.masks j) * centerLiftPoly ct₁.body).coeffs i)) =
          List.ofFn (-(centerLiftPoly (ct₁.masks j) * centerLiftPoly ct₂.body +
            centerLiftPoly (ct₂.masks j) * centerLiftPoly ct₁.body)).coeffs from
        congrArg List.ofFn <| funext fun _ => by
          simp [Negacyclic.coeffs_neg, Negacyclic.coeffs_add],
        BFV.roundScaleResidues_eq]
    · simp only [mkBFVTensorMulResidues, mkQuadCtResidues, mkCtResidues, mkBFVTensorMul,
        polyVecResidues, List.map_ofFn, Function.comp_def, hcl, negacyclicMulIntResidues_ofFn,
        ← Negacyclic.coeffs_mul, BFV.roundScaleResidues_eq]

/-- Unconditional agreement between `mkBFVMulResidues` and `mkBFVMul` for all
`n, d, t, q, b, ℓ : ℕ` (including `q = 0`, `t ∈ {0, 1}`, `d = 0`, `n = 0`, `b = 0`, `ℓ = 0`). -/
theorem mkBFVMulResidues_eq {n d t q ℓ : ℕ} (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkBFVMulResidues d t q b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkCtResidues (mkBFVMul t b a' rks ct₁ ct₂) := by
  cases q with
  | zero =>
    have h0 (p : Negacyclic ℤ d) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
    have hpd0 (j : Fin ℓ) : polyDecomp b ℓ (0 : Negacyclic (ZMod 0) d) j = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [polyDecomp]
    have hzt : mkBFVTensorMulResidues d t 0 (mkCtResidues ct₁) (mkCtResidues ct₂) =
        ⟨List.replicate d 0, List.replicate n (List.replicate d 0),
          List.replicate n (List.replicate n (List.replicate d 0))⟩ := by
      rw [mkBFVTensorMulResidues_eq]
      refine MKQuadCtResidues.ext ?_ ?_ ?_ <;>
        simp [mkQuadCtResidues, mkBFVTensorMul, polyVecResidues, h0, polyResidues_zero]
    rw [mkBFVMulResidues, hzt, mkRelinResidues_zero_ct n d 0 b ℓ _ _ (by simp)]
    refine MKCtResidues.ext ?_ ?_ <;>
      simp [mkCtResidues, mkBFVMul, mkBFVTensorMul, mkRelin, polyVecResidues, h0, hpd0,
        polyResidues_zero]
  | succ q =>
    rw [mkBFVMulResidues, mkBFVTensorMulResidues_eq,
      mkRelinResidues_eq (fun _ _ => Nat.succ_pos q), mkBFVMul]

/-- Unconditional agreement between `mkRescaleResidues` and `mkRescale` for all
`n, d, q, q' : ℕ` (including `d = 0`, `n = 0`, `q = 0`, and `q' = 0`). -/
theorem mkRescaleResidues_eq {n d q q' : ℕ} (ct : MKCiphertext n d q) :
    mkRescaleResidues q q' (mkCtResidues ct) = mkCtResidues (mkRescale q q' ct) := by
  have hmap (p : Negacyclic (ZMod q) d) :
      (polyResidues p.coeffs).map (fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)) =
        polyResidues (Negacyclic.ofCoeffs fun k => ZMod.modulusSwitch q' (p.coeffs k)).coeffs := by
    rw [polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      simpa only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs] using
        Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q q' (p.coeffs i)
  exact MKCtResidues.ext
    (by
      simp only [mkRescaleResidues, mkCtResidues, polyVecResidues, mkRescale, List.map_ofFn]
      exact congrArg List.ofFn <| funext fun j => hmap _)
    (by simp [mkRescaleResidues, mkCtResidues, mkRescale, hmap])

/-- Unconditional agreement between `mkCKKSMulRescaleResidues` and `mkCKKSMulRescale` for all
`n, d, q, q', b, ℓ : ℕ` (including `q = 0`, `q' = 0`, `d = 0`, `n = 0`, `b = 0`, `ℓ = 0`). -/
theorem mkCKKSMulRescaleResidues_eq {n d q q' ℓ : ℕ} (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkCKKSMulRescaleResidues d q q' b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkCtResidues (mkCKKSMulRescale q q' b a' rks ct₁ ct₂) := by
  by_cases hz : q = 0 ∨ q' = 0
  · obtain ⟨hlen, hm, hb⟩ := mkBGVMulResidues_lengths (b := b) a' rks ct₁ ct₂
    rw [mkCKKSMulRescaleResidues, mkRescaleResidues_zero_of_lengths hz hlen hm hb,
      mkCKKSMulRescale, mkCtResidues_mkRescale_zero_of_or hz]
  · push Not at hz
    have hpos : 0 < q := Nat.pos_of_ne_zero hz.1
    rw [mkCKKSMulRescaleResidues, mkBGVMulResidues_eq (fun _ _ => hpos), mkRescaleResidues_eq,
      mkCKKSMulRescale, bgvMul]

/-- `mkMapAutResidues` agrees with `MKCiphertext.mapAut` for odd `g` whenever
`1 < d → g % (2 * d) ≠ 1 → 0 < q` (holding unconditionally when `d ≤ 1` or `g % (2 * d) = 1`,
including `q = 0`). -/
theorem mkMapAutResidues_eq {n d q g : ℕ} (hq : 1 < d → g % (2 * d) ≠ 1 → 0 < q) (hg : Odd g)
    (ct : MKCiphertext n d q) :
    mkMapAutResidues d q g (mkCtResidues ct) = mkCtResidues (ct.mapAut g hg) := by
  cases d with
  | zero =>
    simp [mkMapAutResidues, mkCtResidues, polyVecResidues, galoisAutomorphResidues, polyResidues]
  | succ d =>
    have hga (p : Negacyclic (ZMod q) (d + 1)) :
        galoisAutomorphResidues (d + 1) q (g % (2 * (d + 1))) (polyResidues p.coeffs) =
          polyResidues (galoisAutomorph g hg p).coeffs := by
      by_cases h1 : 1 < d + 1 ∧ g % (2 * (d + 1)) ≠ 1
      · exact galoisAutomorphResidues_mod_polyResidues (fun _ => (hq h1.1 h1.2).ne') g hg p
      · have hg1 : g % (2 * (d + 1)) = 1 := by
          by_cases hd1 : 1 < d + 1
          · exact not_not.mp fun hne => h1 ⟨hd1, hne⟩
          · have : d = 0 := by omega
            subst this
            simpa using Nat.odd_iff.mp hg
        rw [hg1, galoisAutomorph_congr hg odd_one
            (by simpa [Nat.mod_eq_of_lt (by omega : 1 < 2 * (d + 1))] using hg1),
          galoisAutomorph_one]
        exact galoisAutomorphResidues_one (d + 1) q p.coeffs
    exact MKCtResidues.ext
      (by
        simp only [mkMapAutResidues, mkCtResidues, MKCiphertext.mapAut, polyVecResidues,
          List.map_ofFn]
        exact congrArg List.ofFn <| funext fun j => hga _)
      (by simp [mkMapAutResidues, mkCtResidues, MKCiphertext.mapAut, hga])

private theorem mkAutomorphKeySwitchResidues_eq_q0 {n d b ℓ g : ℕ} (hg : Odd g)
    (hnbl : n = 0 ∨ b = 0 ∨ ℓ = 0)
    (hmap : ∀ ct : MKCiphertext n d 0,
      mkMapAutResidues d 0 g (mkCtResidues ct) = mkCtResidues (ct.mapAut g hg))
    (rotKeys : Fin n → KeySwitchKey d 0 ℓ) (ct : MKCiphertext n d 0) :
    mkAutomorphKeySwitchResidues d 0 b ℓ g
        (List.ofFn fun i => kskResidues (rotKeys i)) (mkCtResidues ct) =
      mkCtResidues (mkAutomorphKeySwitch b ℓ g hg rotKeys ct) := by
  have hadd0 (p : Negacyclic (ZMod 0) d) :
      addResidues 0 (padResidues d 0 (polyResidues p.coeffs)) (List.replicate d 0) =
        polyResidues p.coeffs := by
    rw [padResidues_polyResidues]
    exact List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
      simp [addResidues, polyResidues]
  have hks0 (ksk : List (List ℕ × List ℕ)) (m : List ℕ) :
      keySwitchResidues d 0 b ℓ ksk (m, List.replicate d 0) =
        (List.replicate d 0, List.replicate d 0) :=
    keySwitchWithResidues_zero_q0 d _ ksk _
      (padResidues_eq_replicate_zero d 0 _ fun _ hx => List.eq_of_mem_replicate hx)
  rw [mkAutomorphKeySwitchResidues, hmap ct]
  rcases hnbl with rfl | hbl
  · refine MKCtResidues.ext (by simp [mkCtResidues, polyVecResidues]) ?_
    simpa [mkCtResidues, mkAutomorphKeySwitch, MKCiphertext.mapAut, polyVecResidues,
      materializePoly_eq] using hadd0 (galoisAutomorph g hg ct.body)
  · refine MKCtResidues.ext
      (by simp [mkCtResidues, mkAutomorphKeySwitch, MKCiphertext.mapAut, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        hks0, keySwitch_zero_of_or hbl, materializeCiphertext_eq, polyResidues_zero])
      (by
        simp only [mkCtResidues, mkAutomorphKeySwitch, MKCiphertext.mapAut, polyVecResidues,
          Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
          hks0, keySwitch_zero_of_or hbl, materializeCiphertext_eq,
          materializePoly_eq, Vector.getElem_ofFn, Finset.sum_const_zero, add_zero]
        rw [foldl_addResidues_replicate_zero d 0 _ fun _ hx => by
          obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
          rfl]
        exact hadd0 (galoisAutomorph g hg ct.body))

/-- `mkAutomorphKeySwitchResidues` agrees with `mkAutomorphKeySwitch` for odd `g` whenever
`d ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < d ∧ g % (2 * d) ≠ 1)) → 0 < q`. -/
theorem mkAutomorphKeySwitchResidues_eq {n d q b ℓ g : ℕ}
    (hq : d ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < d ∧ g % (2 * d) ≠ 1)) → 0 < q)
    (hg : Odd g) (rotKeys : Fin n → KeySwitchKey d q ℓ) (ct : MKCiphertext n d q) :
    mkAutomorphKeySwitchResidues d q b ℓ g
        (List.ofFn fun i => kskResidues (rotKeys i)) (mkCtResidues ct) =
      mkCtResidues (mkAutomorphKeySwitch b ℓ g hg rotKeys ct) := by
  by_cases hd : d = 0
  · subst hd
    exact MKCtResidues.ext
      (by simp [mkAutomorphKeySwitchResidues, mkMapAutResidues, mkCtResidues, polyVecResidues,
        galoisAutomorphResidues, keySwitchResidues, keySwitchWithResidues, subResidues,
        negacyclicInnerResidues, padResidues, polyResidues])
      (by simp [mkAutomorphKeySwitchResidues, mkMapAutResidues, mkCtResidues,
        galoisAutomorphResidues, padResidues, polyResidues, addResidues])
  by_cases hpos : 0 < q
  · have : NeZero q := ⟨hpos.ne'⟩
    have hks (i : Fin n) :
        keySwitchResidues d q b ℓ (kskResidues (rotKeys i))
          (polyResidues (galoisAutomorph g hg (ct.masks i)).coeffs, List.replicate d 0) =
        ctResidues (keySwitch b ℓ (rotKeys i) ⟨galoisAutomorph g hg (ct.masks i), 0⟩) := by
      simpa [ctResidues, polyResidues_zero] using
        keySwitchResidues_eq b (rotKeys i) ⟨galoisAutomorph g hg (ct.masks i), 0⟩
    have hsum : (List.ofFn fun i => polyResidues
          (keySwitch b ℓ (rotKeys i) ⟨galoisAutomorph g hg (ct.masks i), 0⟩).body.coeffs).foldl
          (addResidues q) (List.replicate d 0) =
        polyResidues (∑ i : Fin n, (keySwitch b ℓ (rotKeys i)
          ⟨galoisAutomorph g hg (ct.masks i), 0⟩).body).coeffs := by
      rw [show (List.ofFn fun i => polyResidues
            (keySwitch b ℓ (rotKeys i) ⟨galoisAutomorph g hg (ct.masks i), 0⟩).body.coeffs) =
          (List.ofFn fun i => (keySwitch b ℓ (rotKeys i)
            ⟨galoisAutomorph g hg (ct.masks i), 0⟩).body).map fun p => polyResidues p.coeffs by
          simp [List.map_ofFn, Function.comp_def],
        ← polyResidues_zero (q := q), ← Negacyclic.coeffs_zero,
        foldl_addResidues_eq _ (fun _ _ => hpos), zero_add, List.sum_ofFn]
    rw [mkAutomorphKeySwitchResidues, mkMapAutResidues_eq (fun _ _ => hpos) hg ct]
    exact MKCtResidues.ext
      (by simp [mkCtResidues, mkAutomorphKeySwitch, MKCiphertext.mapAut, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hks, ctResidues,
        materializeCiphertext_eq])
      (by simp [mkCtResidues, mkAutomorphKeySwitch, MKCiphertext.mapAut, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hks,
        padResidues_polyResidues, hsum, ctResidues, materializeCiphertext_eq, materializePoly_eq,
        addResidues_polyResidues])
  · have hq0 : q = 0 := by omega
    subst hq0
    refine mkAutomorphKeySwitchResidues_eq_q0 hg ?_
      (fun c => mkMapAutResidues_eq (fun h1 h2 => hq hd (Or.inr ⟨h1, h2⟩)) hg c) rotKeys ct
    by_contra hc
    push Not at hc
    exact hpos (hq hd (Or.inl hc))

/-- Unconditional agreement between `mkBFVEvalDecryptResidues` and
`bfvDecrypt t (mkBFVMul ...) (fun i => mkPartial 1 ...)` for all `n, d, t, q, b, ℓ : ℕ`. -/
theorem mkBFVEvalDecryptResidues_eq {n d t q ℓ : ℕ} (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (e_sm : Fin n → Negacyclic ℤ d) :
    mkBFVEvalDecryptResidues d t q b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkCtResidues ct₁) (mkCtResidues ct₂)
        (polyVecResidues fun i => (s i).coeffs) (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t (mkBFVMul t b a' rks ct₁ ct₂)
        fun i => mkPartial 1 (mkBFVMul t b a' rks ct₁ ct₂) i (s i) (e_sm i)).coeffs := by
  cases q with
  | zero =>
    refine List.ext_getElem
      (by simp [mkBFVEvalDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
        BFV.bfvDecryptResidues, ThresholdFHE.combineResidues, subResidues, padResidues,
        polyResidues]) fun _ _ _ => ?_
    simp [mkBFVEvalDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      BFV.bfvDecryptResidues, bfvDecrypt, BFV.decrypt, ZMod.modulusSwitchResidue,
      ZMod.modulusSwitch, polyResidues]
  | succ q =>
    rw [mkBFVEvalDecryptResidues]
    dsimp only
    rw [mkBFVMulResidues_eq, mkPartialsZip_eq 1 (fun _ _ _ => Nat.succ_pos q),
      mkBFVDecryptResidues_eq]

/-- `mkCKKSEvalAutRescaleResidues` agrees with
`mkRescale q q' (mkAutomorphKeySwitch ... (bgvMul ...))` unconditionally in
`n, d, q, q', b, ℓ, b_ak, ℓ_ak` for every odd `g`. -/
theorem mkCKKSEvalAutRescaleResidues_eq {n d q q' ℓ ℓ_ak : ℕ} (b b_ak g : ℕ) (hg : Odd g)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (rotKeys : Fin n → KeySwitchKey d q ℓ_ak) (ct₁ ct₂ : MKCiphertext n d q) :
    mkCKKSEvalAutRescaleResidues d q q' ⟨b, ℓ, b_ak, ℓ_ak, g⟩
        (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (List.ofFn fun i => kskResidues (rotKeys i))
        (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkCtResidues (mkRescale q q'
        (mkAutomorphKeySwitch b_ak ℓ_ak g hg rotKeys (bgvMul b a' rks ct₁ ct₂))) := by
  by_cases hz : q = 0 ∨ q' = 0
  · obtain ⟨hpLen, _, _⟩ := mkBGVMulResidues_lengths (b := b) a' rks ct₁ ct₂
    obtain ⟨haLen, hm, hb⟩ := mkAutomorphKeySwitchResidues_lengths
      (rotKeys := List.ofFn fun i => kskResidues (rotKeys i))
      (ct := mkBGVMulResidues d q b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkCtResidues ct₁) (mkCtResidues ct₂))
      (by simpa using hpLen)
    rw [mkCKKSEvalAutRescaleResidues,
      mkRescaleResidues_zero_of_lengths hz (by simpa using haLen) hm hb,
      mkCtResidues_mkRescale_zero_of_or hz]
  · push Not at hz
    have hpos : 0 < q := Nat.pos_of_ne_zero hz.1
    rw [mkCKKSEvalAutRescaleResidues]
    dsimp only
    rw [mkBGVMulResidues_eq (fun _ _ => hpos),
      mkAutomorphKeySwitchResidues_eq (fun _ _ => hpos) hg, mkRescaleResidues_eq]

private theorem mkBGVDecryptResidues_zero_q0_t0 {n d : ℕ} (ct : MKCiphertext n d 0)
    (hmask0 : ∀ i : Fin n, ct.masks i = 0)
    (s : Fin n → Negacyclic (ZMod 0) d) (e_sm : Fin n → Negacyclic ℤ d) :
    mkBGVDecryptResidues d 0 0 (mkCtResidues ct)
        (mkPartialsZip d 0 0 (mkCtResidues ct)
          (polyVecResidues fun i => (s i).coeffs) (List.ofFn fun i => List.ofFn (e_sm i).coeffs)) =
      polyResidues (bgvDecrypt 0 ct fun i => mkPartial 0 ct i (s i) (e_sm i)).coeffs := by
  have hmul0 (a : List ℕ) : negacyclicMulResidues d 0 (List.replicate d 0) a =
      List.replicate d 0 :=
    negacyclicMulResidues_zero_of_or d 0 _ a (Or.inl fun _ hx => List.eq_of_mem_replicate hx)
  have hsh0 : mkPartialsZip d 0 0 (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
      (List.ofFn fun i => List.ofFn (e_sm i).coeffs) = List.replicate n (List.replicate d 0) := by
    simp only [mkPartialsZip, mkCtResidues, polyVecResidues, Cslib.ForMathlib.List.zip3_ofFn,
      List.map_ofFn, Function.comp_def, hmask0]
    refine List.eq_replicate_iff.mpr ⟨by simp, fun _ hx => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    refine List.ext_getElem (by simp [mkPartialResidues, ThresholdFHE.partialScaledResidues,
      addResidues]) fun _ _ _ => ?_
    have hpz : padResidues d 0 (polyResidues (0 : Fin d → ZMod 0)) = List.replicate d 0 :=
      padResidues_eq_replicate_zero d 0 _ fun _ hx => by
        rw [polyResidues_zero] at hx
        exact List.eq_of_mem_replicate hx
    simp [mkPartialResidues, ThresholdFHE.partialScaledResidues, addResidues,
      Negacyclic.coeffs_zero, hpz, hmul0]
  rw [hsh0]
  have hcomb : ThresholdFHE.combineResidues d 0 ([], (mkCtResidues ct).body)
      (List.replicate n (List.replicate d 0)) = polyResidues ct.body.coeffs := by
    rw [ThresholdFHE.combineResidues,
      foldl_addResidues_replicate_zero d 0 _ fun _ hx => List.eq_of_mem_replicate hx,
      mkCtResidues, padResidues_polyResidues]
    exact List.ext_getElem (by simp [subResidues, polyResidues]) fun _ _ _ => by
      simp [subResidues, polyResidues]
  have hpadz : List.map (fun i => (if i < d then some 0 else none).getD 0) (List.range d) =
      List.replicate d 0 := by
    simpa [padResidues, List.getElem?_replicate] using
      padResidues_eq_replicate_zero d 0 (List.replicate d 0) fun _ hx => List.eq_of_mem_replicate hx
  refine List.ext_getElem
    (by simp [mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues, BGV.bgvDecryptResidues,
      ThresholdFHE.combineResidues, subResidues, padResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by
    simpa [mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues, BGV.bgvDecryptResidues,
      ThresholdFHE.combineResidues, subResidues, padResidues] using hi
  simp [mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues, BGV.bgvDecryptResidues, hcomb,
    bgvDecrypt, mkCombine, mkPartial, ThresholdFHE.partialScaled, hmask0, BGV.decrypt,
    Ciphertext.phase, castPoly_centerLiftPoly, polyResidues, valMinAbsResidue, hpadz,
    hmul0, padResidues, subResidues, hid, List.getElem?_replicate]

/-- `mkBGVAutDecryptResidues` agrees with
`bgvDecrypt t (mkAutomorphKeySwitch ...) (fun i => mkPartial t ...)` for odd `g` whenever
`d ≠ 0 → t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨ (1 < d ∧ g % (2 * d) ≠ 1) ∨ 2 < t) →
0 < q`. -/
theorem mkBGVAutDecryptResidues_eq {n d t q b ℓ g : ℕ}
    (hq : d ≠ 0 → t ≠ 1 →
      ((n ≠ 0 ∧ (t ≠ 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨ (1 < d ∧ g % (2 * d) ≠ 1) ∨ 2 < t) → 0 < q)
    (hg : Odd g) (rotKeys : Fin n → KeySwitchKey d q ℓ) (ct : MKCiphertext n d q)
    (s : Fin n → Negacyclic (ZMod q) d) (e_sm : Fin n → Negacyclic ℤ d) :
    mkBGVAutDecryptResidues d t q b ℓ g (List.ofFn fun i => kskResidues (rotKeys i))
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t (mkAutomorphKeySwitch b ℓ g hg rotKeys ct)
        fun i => mkPartial t (mkAutomorphKeySwitch b ℓ g hg rotKeys ct) i (s i) (e_sm i)).coeffs :=
  by
  by_cases hd : d = 0
  · subst hd
    simp [mkBGVAutDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues, polyResidues, ThresholdFHE.combineResidues, subResidues, padResidues]
  by_cases ht : t = 1
  · subst ht
    refine List.ext_getElem
      (by simp [mkBGVAutDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
        BGV.bgvDecryptResidues, ThresholdFHE.combineResidues, subResidues, padResidues,
        polyResidues, mkAutomorphKeySwitchResidues, mkMapAutResidues,
        galoisAutomorphResidues]) fun _ _ _ => ?_
    simp [mkBGVAutDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
  by_cases hpos : 0 < q
  · rw [mkBGVAutDecryptResidues]
    dsimp only
    rw [mkAutomorphKeySwitchResidues_eq (fun _ _ => hpos) hg,
      mkPartialsZip_eq t (fun _ _ _ => hpos), mkBGVDecryptResidues_eq (fun _ _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [mkBGVAutDecryptResidues]
    dsimp only
    rw [mkAutomorphKeySwitchResidues_eq (fun _ h => hq hd ht (h.elim
      (fun ⟨hn, hb, hℓ⟩ => Or.inl ⟨hn, Or.inr ⟨hb, hℓ⟩⟩)
      (fun hg' => Or.inr (Or.inl hg')))) hg rotKeys ct]
    by_cases hn : n = 0
    · subst hn
      simp only [polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
      exact mkBGVDecryptResidues_eq (fun _ _ h => h.elim (by omega) fun h2 =>
        hq hd ht (Or.inr (Or.inr h2))) _ _
    · have ht0 : t = 0 := by
        by_contra hne
        exact hpos (hq hd ht (Or.inl ⟨hn, Or.inl hne⟩))
      have hbl : b = 0 ∨ ℓ = 0 := by
        by_contra hc
        push Not at hc
        exact hpos (hq hd ht (Or.inl ⟨hn, Or.inr hc⟩))
      subst ht0
      exact mkBGVDecryptResidues_zero_q0_t0 _ (fun i => by
        simp [mkAutomorphKeySwitch, materializeCiphertext_eq, keySwitch_zero_of_or hbl]) s e_sm

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

/-- `mkPartialResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`η`, `ct`, `i`, `s_i`, and `e_sm_i`. -/
@[fun_prop]
theorem computableInPolyTime_mkPartialResidues {α : Type} {enc : α ↪ List Bool}
    {d q η i : α → ℕ} {ct : α → MKCtResidues} {s_i : α → List ℕ} {e_sm_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hi : ComputableInPolyTime i enc encNat) (hs : ComputableInPolyTime s_i enc (encList encNat))
    (he : ComputableInPolyTime e_sm_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => mkPartialResidues (d x) (q x) (η x) (ct x) (i x) (s_i x) (e_sm_i x))
      enc (encList encNat) := by
  have hm := ComputableInPolyTime.listGetD_binary (encA := encList encNat)
    (encL := encPolyVecResidues) ([] : List ℕ)
    (by realize_ppt : ComputableInPolyTime (fun x => (ct x).masks) enc encPolyVecResidues) hi
  realize_ppt [mkPartialResidues]

/-- `mkPartialsZip` is computable in uniform polynomial time with unary `d` and binary `q`, `η`,
`ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkPartialsZip {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime (fun x => mkPartialsZip (d x) (q x) (η x) (ct x) (s x) (e_sm x))
      enc encPolyVecResidues := by
  have hstep : ComputableInPolyTime
      (fun p : α × (List ℕ × List ℕ × List ℤ) =>
        mkPartialResidues (d p.1) (q p.1) (η p.1) ⟨[p.2.1], (ct p.1).body⟩ 0 p.2.2.1 p.2.2.2)
      (encProd enc (encProd (encList encNat) (encProd (encList encNat) (encList encIntBin))))
      (encList encNat) := by
    have hct1 : ComputableInPolyTime
        (fun p : α × (List ℕ × List ℕ × List ℤ) => MKCtResidues.mk [p.2.1] (ct p.1).body)
        (encProd enc (encProd (encList encNat) (encProd (encList encNat) (encList encIntBin))))
        encMKCtResidues :=
      encMKCtResidues_mk_polyTime (by realize_ppt) (by realize_ppt)
    have h0 : ComputableInPolyTime
        (fun _ : α × (List ℕ × List ℕ × List ℤ) => (0 : ℕ))
        (encProd enc (encProd (encList encNat) (encProd (encList encNat) (encList encIntBin))))
        encNat := ComputableInPolyTime.const 0
    exact computableInPolyTime_mkPartialResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      hct1 h0 (by realize_ppt) (by realize_ppt)
  have hzip := (ComputableInPolyTime.zip (encList encNat)
      (encProd (encList encNat) (encList encIntBin))).comp
    ((by realize_ppt : ComputableInPolyTime (fun x => (ct x).masks) enc encPolyVecResidues).prod
      ((ComputableInPolyTime.zip (encList encNat) (encList encIntBin)).comp (hs.prod he)))
  exact ComputableInPolyTime.mapWith hstep (by fun_prop) hzip

/-- `mkCombineResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ct`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_mkCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → MKCtResidues} {shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => mkCombineResidues (d x) (q x) (ct x) (shares x))
      enc (encList encNat) := by
  realize_ppt [mkCombineResidues]

/-- `mkBFVDecryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `ct`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_mkBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct : α → MKCtResidues} {shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => mkBFVDecryptResidues (d x) (t x) (q x) (ct x) (shares x))
      enc (encList encNat) := by
  realize_ppt [mkBFVDecryptResidues]

/-- `mkBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `ct`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct : α → MKCtResidues} {shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => mkBGVDecryptResidues (d x) (t x) (q x) (ct x) (shares x))
      enc (encList encNat) := by
  realize_ppt [mkBGVDecryptResidues]

/-- `mkBFVTensorMulResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkBFVTensorMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkBFVTensorMulResidues (d x) (t x) (q x) (ct₁ x) (ct₂ x))
      enc encMKQuadCtResidues := by
  realize_ppt [mkBFVTensorMulResidues]

/-- `mkBFVMulResidues` is computable in uniform polynomial time with unary `d` and binary `t`, `q`,
`b`, `ℓ`, `a'`, `rks`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkBFVMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {a' : α → List (List ℕ)} {rks : α → List MKRelinKeyResidues}
    {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkBFVMulResidues (d x) (t x) (q x) (b x) (ℓ x) (a' x) (rks x) (ct₁ x) (ct₂ x))
      enc encMKCtResidues := by
  realize_ppt [mkBFVMulResidues]

/-- `mkRescaleResidues` is computable in uniform polynomial time with all inputs binary (no degree
parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_mkRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {q q' : α → ℕ} {ct : α → MKCtResidues}
    (hq : ComputableInPolyTime q enc encNat) (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkRescaleResidues (q x) (q' x) (ct x))
      enc encMKCtResidues := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [mkRescaleResidues]

/-- `mkCKKSMulRescaleResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `q'`, `b`, `ℓ`, `a'`, `rks`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkCKKSMulRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ℓ : α → ℕ} {a' : α → List (List ℕ)} {rks : α → List MKRelinKeyResidues}
    {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkCKKSMulRescaleResidues (d x) (q x) (q' x) (b x) (ℓ x) (a' x) (rks x)
        (ct₁ x) (ct₂ x)) enc encMKCtResidues := by
  realize_ppt [mkCKKSMulRescaleResidues]

/-- `mkMapAutResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `g`,
and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkMapAutResidues {α : Type} {enc : α ↪ List Bool}
    {d q g : α → ℕ} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hg : ComputableInPolyTime g enc encNat) (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkMapAutResidues (d x) (q x) (g x) (ct x))
      enc encMKCtResidues := by
  have _ : ComputableInPolyTime (fun x => if d x = 0 then 0 else g x % (2 * d x)) enc encUnary := by
    rw [show (fun x => if d x = 0 then 0 else g x % (2 * d x)) =
        fun x => min (2 * d x) (g x % (2 * d x)) from funext fun x => by
      by_cases hdx : d x = 0
      · simp [hdx]
      · rw [ite_eq_right hdx]
        exact (Nat.min_eq_right
          (Nat.mod_lt (g x) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hdx))).le).symm]
    realize_ppt
  unfold mkMapAutResidues
  dsimp only
  realize_ppt

/-- `mkAutomorphKeySwitchResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b`, `ℓ`, `g`, `rotKeys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkAutomorphKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ g : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hg : ComputableInPolyTime g enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkAutomorphKeySwitchResidues (d x) (q x) (b x) (ℓ x) (g x) (rotKeys x) (ct x))
      enc encMKCtResidues := by
  have hm := computableInPolyTime_mkMapAutResidues hd hq hg hct
  have _ := computableInPolyTime_foldl_addResidues hd hq
    (by realize_ppt : ComputableInPolyTime
      (fun x => (((rotKeys x).zip (mkMapAutResidues (d x) (q x) (g x) (ct x)).masks).map
        fun (ksk, m) => keySwitchResidues (d x) (q x) (b x) (ℓ x) ksk
          (m, List.replicate (d x) 0)).map Prod.snd) enc encPolyVecResidues)
  unfold mkAutomorphKeySwitchResidues
  dsimp only
  realize_ppt

/-- `mkBFVEvalDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `b`, `ℓ`, `a'`, `rks`, `ct₁`, `ct₂`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBFVEvalDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {a' : α → List (List ℕ)} {rks : α → List MKRelinKeyResidues}
    {ct₁ ct₂ : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBFVEvalDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (a' x) (rks x)
        (ct₁ x) (ct₂ x) (s x) (e_sm x)) enc (encList encNat) := by
  have hprod := computableInPolyTime_mkBFVMulResidues hd ht hq hb hℓ ha' hrks h₁ h₂
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat := ComputableInPolyTime.const 1
  exact computableInPolyTime_mkBFVDecryptResidues hd ht hq hprod
    (computableInPolyTime_mkPartialsZip hd hq h1 hprod hs he)

/-- `mkCKKSEvalAutRescaleResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `q'`, `p`, `a'`, `rks`, `rotKeys`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkCKKSEvalAutRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {p : α → MKCKKSAutMulParams} {a' : α → List (List ℕ)}
    {rks : α → List MKRelinKeyResidues} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hp : ComputableInPolyTime p enc encMKCKKSAutMulParams)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkCKKSEvalAutRescaleResidues (d x) (q x) (q' x) (p x) (a' x) (rks x)
        (rotKeys x) (ct₁ x) (ct₂ x)) enc encMKCtResidues :=
  computableInPolyTime_mkRescaleResidues hq hq'
    (computableInPolyTime_mkAutomorphKeySwitchResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hrot
      (computableInPolyTime_mkBGVMulResidues hd hq (by realize_ppt) (by realize_ppt)
        ha' hrks h₁ h₂))

/-- `mkBGVAutDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `b`, `ℓ`, `g`, `rotKeys`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVAutDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ g : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hg : ComputableInPolyTime g enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBGVAutDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (g x) (rotKeys x)
        (ct x) (s x) (e_sm x)) enc (encList encNat) := by
  have haut := computableInPolyTime_mkAutomorphKeySwitchResidues hd hq hb hℓ hg hrot hct
  exact computableInPolyTime_mkBGVDecryptResidues hd ht hq haut
    (computableInPolyTime_mkPartialsZip hd hq ht haut hs he)

/-! ### 4. Active, Boundary, and Guard-Separation Witnesses -/

private def opsWitPoly (a b c d : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def opsWitIntPoly (a b c d : ℤ) : Negacyclic ℤ 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def opsWitCt₁ : MKCiphertext 2 4 17 where
  masks := ![opsWitPoly 1 3 5 7, opsWitPoly 2 4 6 8]
  body := opsWitPoly 9 11 13 15

private def opsWitCt₂ : MKCiphertext 2 4 17 where
  masks := ![opsWitPoly 4 1 9 2, opsWitPoly 3 8 5 12]
  body := opsWitPoly 6 10 2 14

private def opsWitA' : Fin 2 → Negacyclic (ZMod 17) 4 :=
  ![opsWitPoly 5 2 1 6, opsWitPoly 3 7 4 9]

private def opsWitRks : Fin 2 → MKRelinKey 4 17 2 :=
  ![{ bVec := ![opsWitPoly 1 2 3 4, opsWitPoly 5 6 7 8]
      dVec := ![opsWitPoly 2 5 1 9, opsWitPoly 4 3 8 2]
      fVec := ![opsWitPoly 7 1 4 3, opsWitPoly 6 2 9 5] },
    { bVec := ![opsWitPoly 3 1 6 2, opsWitPoly 8 4 2 7]
      dVec := ![opsWitPoly 9 2 5 1, opsWitPoly 1 7 3 6]
      fVec := ![opsWitPoly 4 8 3 5, opsWitPoly 2 6 1 9] }]

private def opsWitRotKeys : Fin 2 → KeySwitchKey 4 17 2 :=
  ![⟨![⟨opsWitPoly 1 4 2 3, opsWitPoly 5 2 6 1⟩, ⟨opsWitPoly 3 1 7 4, opsWitPoly 2 8 3 5⟩]⟩,
    ⟨![⟨opsWitPoly 2 3 5 1, opsWitPoly 4 6 1 7⟩, ⟨opsWitPoly 6 2 4 3, opsWitPoly 1 5 2 8⟩]⟩]

private def opsWitS : Fin 2 → Negacyclic (ZMod 17) 4 :=
  ![opsWitPoly 1 0 1 16, opsWitPoly 16 1 0 1]

private def opsWitEsm : Fin 2 → Negacyclic ℤ 4 :=
  ![opsWitIntPoly 1 (-1) 2 0, opsWitIntPoly 0 1 (-2) 1]

-- Active `n = 2, d = 4, q = 17, q' = 7, t = 5, b = 2, ℓ = 2, g = 3, η = 2` pinned outputs.
private example :
    let sh0 := mkPartialResidues 4 17 2 (mkCtResidues opsWitCt₁) 0
      (polyResidues (opsWitS 0).coeffs) (List.ofFn (opsWitEsm 0).coeffs)
    let sh1 := mkPartialResidues 4 17 2 (mkCtResidues opsWitCt₁) 1
      (polyResidues (opsWitS 1).coeffs) (List.ofFn (opsWitEsm 1).coeffs)
    let shAlg : Fin 2 → Negacyclic (ZMod 17) 4 :=
      fun i => mkPartial 2 opsWitCt₁ i (opsWitS i) (opsWitEsm i)
    sh0 = [1, 16, 0, 9] ∧ sh0 = polyResidues (shAlg 0).coeffs ∧
      sh1 = [3, 11, 3, 2] ∧ sh1 = polyResidues (shAlg 1).coeffs ∧
      mkPartialsZip 4 17 2 (mkCtResidues opsWitCt₁)
        (polyVecResidues fun i => (opsWitS i).coeffs)
        (List.ofFn fun i => List.ofFn (opsWitEsm i).coeffs) = [sh0, sh1] ∧
      mkCombineResidues 4 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [5, 1, 10, 4] ∧
      polyResidues (mkCombine opsWitCt₁ shAlg).coeffs = [5, 1, 10, 4] ∧
      mkBFVDecryptResidues 4 5 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [1, 0, 3, 1] ∧
      polyResidues (bfvDecrypt 5 opsWitCt₁ shAlg).coeffs = [1, 0, 3, 1] ∧
      mkBGVDecryptResidues 4 5 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [0, 1, 3, 4] ∧
      polyResidues (bgvDecrypt 5 opsWitCt₁ shAlg).coeffs = [0, 1, 3, 4] := by
  intro sh0 sh1 shAlg
  have h0 : sh0 = [1, 16, 0, 9] := by decide
  have h1 : sh1 = [3, 11, 3, 2] := by decide
  have h0eq : sh0 = polyResidues (shAlg 0).coeffs := mkPartialResidues_eq 2 (by decide) _ 0 _ _
  have h1eq : sh1 = polyResidues (shAlg 1).coeffs := mkPartialResidues_eq 2 (by decide) _ 1 _ _
  have hsh : [sh0, sh1] = List.ofFn fun i => polyResidues (shAlg i).coeffs := by
    simp [List.ofFn_succ, h0eq, h1eq]
  have hc : mkCombineResidues 4 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [5, 1, 10, 4] := by decide
  have hbfv : mkBFVDecryptResidues 4 5 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [1, 0, 3, 1] := by
    decide
  have hbgv : mkBGVDecryptResidues 4 5 17 (mkCtResidues opsWitCt₁) [sh0, sh1] = [0, 1, 3, 4] := by
    decide
  have hzp : mkPartialsZip 4 17 2 (mkCtResidues opsWitCt₁)
      (polyVecResidues fun i => (opsWitS i).coeffs)
      (List.ofFn fun i => List.ofFn (opsWitEsm i).coeffs) = [sh0, sh1] := by
    rw [mkPartialsZip_eq 2 (by decide), hsh]
  refine ⟨h0, h0eq, h1, h1eq, hzp, hc, ?_, hbfv, ?_, hbgv, ?_⟩
  · rw [← mkCombineResidues_eq (by decide) opsWitCt₁ shAlg, ← hsh]
    exact hc
  · rw [← mkBFVDecryptResidues_eq opsWitCt₁ shAlg, ← hsh]
    exact hbfv
  · rw [← mkBGVDecryptResidues_eq (by decide) opsWitCt₁ shAlg, ← hsh]
    exact hbgv

private example :
    let aL := polyVecResidues fun m => (opsWitA' m).coeffs
    let rL := List.ofFn fun i => mkRelinKeyResidues (opsWitRks i)
    let rotL := List.ofFn fun i => kskResidues (opsWitRotKeys i)
    let sL := polyVecResidues fun i => (opsWitS i).coeffs
    let eL := List.ofFn fun i => List.ofFn (opsWitEsm i).coeffs
    let qOut : MKQuadCtResidues :=
      ⟨[13, 4, 16, 8], [[16, 8, 11, 8], [2, 7, 5, 6]],
        [[[9, 0, 0, 3], [15, 2, 6, 4]], [[12, 4, 16, 3], [14, 5, 12, 7]]]⟩
    let bfvOut : MKCtResidues := ⟨[[5, 8, 6, 16], [3, 10, 8, 16]], [1, 0, 6, 7]⟩
    let rsOut : MKCtResidues := ⟨[[0, 1, 2, 3], [1, 2, 2, 3]], [4, 5, 5, 6]⟩
    let ckksOut : MKCtResidues := ⟨[[1, 6, 4, 6], [4, 5, 1, 5]], [4, 3, 5, 5]⟩
    let mapOut : MKCtResidues := ⟨[[1, 7, 12, 3], [2, 8, 11, 4]], [9, 15, 4, 11]⟩
    let autOut : MKCtResidues := ⟨[[11, 8, 2, 12], [10, 12, 5, 5]], [13, 3, 14, 5]⟩
    let pipeCOut : MKCtResidues := ⟨[[4, 5, 4, 2], [6, 1, 6, 4]], [2, 6, 0, 5]⟩
    mkBFVTensorMulResidues 4 5 17 (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) = qOut ∧
      mkQuadCtResidues (mkBFVTensorMul 5 opsWitCt₁ opsWitCt₂) = qOut ∧
      mkBFVMulResidues 4 5 17 2 2 aL rL (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) =
        bfvOut ∧
      mkCtResidues (mkBFVMul 5 2 opsWitA' opsWitRks opsWitCt₁ opsWitCt₂) = bfvOut ∧
      mkRescaleResidues 17 7 (mkCtResidues opsWitCt₁) = rsOut ∧
      mkCtResidues (mkRescale 17 7 opsWitCt₁) = rsOut ∧
      mkCKKSMulRescaleResidues 4 17 7 2 2 aL rL
          (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) = ckksOut ∧
      mkCtResidues (mkCKKSMulRescale 17 7 2 opsWitA' opsWitRks opsWitCt₁ opsWitCt₂) = ckksOut ∧
      mkMapAutResidues 4 17 3 (mkCtResidues opsWitCt₁) = mapOut ∧
      mkCtResidues (opsWitCt₁.mapAut 3 (by decide)) = mapOut ∧
      mkAutomorphKeySwitchResidues 4 17 2 2 3 rotL (mkCtResidues opsWitCt₁) = autOut ∧
      mkCtResidues (mkAutomorphKeySwitch 2 2 3 (by decide) opsWitRotKeys opsWitCt₁) = autOut ∧
      mkBFVEvalDecryptResidues 4 5 17 2 2 aL rL (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂)
          sL eL = [1, 0, 3, 3] ∧
      polyResidues (bfvDecrypt 5 (mkBFVMul 5 2 opsWitA' opsWitRks opsWitCt₁ opsWitCt₂)
          fun i => mkPartial 1 (mkBFVMul 5 2 opsWitA' opsWitRks opsWitCt₁ opsWitCt₂) i
            (opsWitS i) (opsWitEsm i)).coeffs = [1, 0, 3, 3] ∧
      mkCKKSEvalAutRescaleResidues 4 17 7 ⟨2, 2, 2, 2, 3⟩ aL rL rotL
          (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) = pipeCOut ∧
      mkCtResidues (mkRescale 17 7 (mkAutomorphKeySwitch 2 2 3 (by decide) opsWitRotKeys
          (bgvMul 2 opsWitA' opsWitRks opsWitCt₁ opsWitCt₂))) = pipeCOut ∧
      mkBGVAutDecryptResidues 4 5 17 2 2 3 rotL (mkCtResidues opsWitCt₁) sL eL = [1, 0, 4, 3] ∧
      polyResidues (bgvDecrypt 5 (mkAutomorphKeySwitch 2 2 3 (by decide) opsWitRotKeys opsWitCt₁)
          fun i => mkPartial 5 (mkAutomorphKeySwitch 2 2 3 (by decide) opsWitRotKeys opsWitCt₁) i
            (opsWitS i) (opsWitEsm i)).coeffs = [1, 0, 4, 3] := by
  intro aL rL rotL sL eL qOut bfvOut rsOut ckksOut mapOut autOut pipeCOut
  have hBT : mkBFVTensorMulResidues 4 5 17 (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) =
      qOut := MKQuadCtResidues.ext (by decide) (by decide) (by decide)
  have hBM : mkBFVMulResidues 4 5 17 2 2 aL rL (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) =
      bfvOut := MKCtResidues.ext (by decide) (by decide)
  have hRS : mkRescaleResidues 17 7 (mkCtResidues opsWitCt₁) = rsOut :=
    MKCtResidues.ext (by decide) (by decide)
  have hCM : mkCKKSMulRescaleResidues 4 17 7 2 2 aL rL
      (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) = ckksOut :=
    MKCtResidues.ext (by decide) (by decide)
  have hMA : mkMapAutResidues 4 17 3 (mkCtResidues opsWitCt₁) = mapOut :=
    MKCtResidues.ext (by decide) (by decide)
  have hAK : mkAutomorphKeySwitchResidues 4 17 2 2 3 rotL (mkCtResidues opsWitCt₁) = autOut :=
    MKCtResidues.ext (by decide) (by decide)
  have hPB : mkBFVEvalDecryptResidues 4 5 17 2 2 aL rL (mkCtResidues opsWitCt₁)
      (mkCtResidues opsWitCt₂) sL eL = [1, 0, 3, 3] := by decide
  have hPC : mkCKKSEvalAutRescaleResidues 4 17 7 ⟨2, 2, 2, 2, 3⟩ aL rL rotL
      (mkCtResidues opsWitCt₁) (mkCtResidues opsWitCt₂) = pipeCOut :=
    MKCtResidues.ext (by decide) (by decide)
  have hPG : mkBGVAutDecryptResidues 4 5 17 2 2 3 rotL (mkCtResidues opsWitCt₁) sL eL =
      [1, 0, 4, 3] := by decide
  exact ⟨hBT, (mkBFVTensorMulResidues_eq _ _).symm.trans hBT,
    hBM, (mkBFVMulResidues_eq 2 opsWitA' opsWitRks _ _).symm.trans hBM,
    hRS, (mkRescaleResidues_eq _).symm.trans hRS,
    hCM, (mkCKKSMulRescaleResidues_eq 2 opsWitA' opsWitRks _ _).symm.trans hCM,
    hMA, (mkMapAutResidues_eq (by decide) (by decide) _).symm.trans hMA,
    hAK, (mkAutomorphKeySwitchResidues_eq (by decide) (by decide) _ _).symm.trans hAK,
    hPB, (mkBFVEvalDecryptResidues_eq 2 opsWitA' opsWitRks _ _ _ _).symm.trans hPB,
    hPC, (mkCKKSEvalAutRescaleResidues_eq 2 2 3 (by decide) opsWitA' opsWitRks _ _ _).symm.trans
      hPC,
    hPG, (mkBGVAutDecryptResidues_eq (by decide) (by decide) _ _ _ _).symm.trans hPG⟩

-- Zero-corner agreements (`d = 0`, `n = 0`, `t = 1`, `d = 1 ∧ η = 0`, `d = 1 ∧ t ∈ {0, 2}`,
-- `d = 2 ∧ g = 5`, `b = 0`, `ℓ = 0`, and `d = 1 ∧ t = 0 ∧ n = 1 ∧ b = 0 ∧ ℓ = 1`).
private example :
    let ct00 : MKCiphertext 0 0 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩
    let ct10 : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![-2]], Negacyclic.ofCoeffs ![3]⟩
    let ct01 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-5]⟩
    let ct20 : MKCiphertext 0 2 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1, 2]⟩
    let rk01 : Fin 0 → KeySwitchKey 1 0 0 := Fin.elim0
    let rk11 : Fin 1 → KeySwitchKey 1 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let rk10 : Fin 1 → KeySwitchKey 1 0 0 := fun _ => ⟨Fin.elim0⟩
    let s01 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![4]
    let e01 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let s71 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![7]
    mkPartialResidues 1 0 0 (mkCtResidues ct10) 0 (polyResidues s01.coeffs)
        (List.ofFn e01.coeffs) =
      polyResidues (mkPartial 0 ct10 0 s01 e01).coeffs ∧
    mkPartialsZip 1 0 0 (mkCtResidues ct10) [polyResidues s01.coeffs]
        [List.ofFn e01.coeffs] =
      List.ofFn (fun i => polyResidues (mkPartial 0 ct10 i (![s01] i) (![e01] i)).coeffs) ∧
    mkCombineResidues 0 0 (mkCtResidues ct00) [] =
      polyResidues (mkCombine ct00 Fin.elim0).coeffs ∧
    mkCombineResidues 1 0 (mkCtResidues ct01) [] =
      polyResidues (mkCombine ct01 Fin.elim0).coeffs ∧
    mkBGVDecryptResidues 1 1 0 (mkCtResidues ct10) [polyResidues s71.coeffs] =
      polyResidues (bgvDecrypt 1 ct10 ![s71]).coeffs ∧
    mkBGVDecryptResidues 1 0 0 (mkCtResidues ct01) [] =
      polyResidues (bgvDecrypt 0 ct01 Fin.elim0).coeffs ∧
    mkBGVDecryptResidues 1 2 0 (mkCtResidues ct01) [] =
      polyResidues (bgvDecrypt 2 ct01 Fin.elim0).coeffs ∧
    mkMapAutResidues 1 0 3 (mkCtResidues ct10) =
      mkCtResidues (ct10.mapAut 3 (by decide)) ∧
    mkMapAutResidues 2 0 5 (mkCtResidues ct20) =
      mkCtResidues (ct20.mapAut 5 (by decide)) ∧
    mkAutomorphKeySwitchResidues 1 0 2 0 3 (List.ofFn fun i => kskResidues (rk01 i))
        (mkCtResidues ct01) =
      mkCtResidues (mkAutomorphKeySwitch 2 0 3 (by decide) rk01 ct01) ∧
    mkAutomorphKeySwitchResidues 1 0 0 1 3 (List.ofFn fun i => kskResidues (rk11 i))
        (mkCtResidues ct10) =
      mkCtResidues (mkAutomorphKeySwitch 0 1 3 (by decide) rk11 ct10) ∧
    mkAutomorphKeySwitchResidues 1 0 1 0 3 (List.ofFn fun i => kskResidues (rk10 i))
        (mkCtResidues ct10) =
      mkCtResidues (mkAutomorphKeySwitch 1 0 3 (by decide) rk10 ct10) ∧
    mkBGVAutDecryptResidues 1 2 0 2 0 3 (List.ofFn fun i => kskResidues (rk01 i))
        (mkCtResidues ct01) [] [] =
      polyResidues (bgvDecrypt 2 (mkAutomorphKeySwitch 2 0 3 (by decide) rk01 ct01)
        Fin.elim0).coeffs ∧
    mkBGVAutDecryptResidues 1 0 0 0 1 3 (List.ofFn fun i => kskResidues (rk11 i))
        (mkCtResidues ct10) [polyResidues s01.coeffs] [List.ofFn e01.coeffs] =
      polyResidues (bgvDecrypt 0 (mkAutomorphKeySwitch 0 1 3 (by decide) rk11 ct10)
        fun i => mkPartial 0 (mkAutomorphKeySwitch 0 1 3 (by decide) rk11 ct10) i
          (![s01] i) (![e01] i)).coeffs := by
  intro ct00 ct10 ct01 ct20 rk01 rk11 rk10 s01 e01 s71
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mkPartialResidues_eq 0 (fun _ hc => hc.elim (by omega) (by omega)) ct10 0 s01 e01
  · simpa [polyVecResidues, List.ofFn_succ] using
      mkPartialsZip_eq 0 (fun _ _ hc => hc.elim (by omega) (by omega)) ct10 ![s01] ![e01]
  · exact mkCombineResidues_eq (fun h _ => absurd rfl h) ct00 Fin.elim0
  · exact mkCombineResidues_eq (fun _ h => absurd rfl h) ct01 Fin.elim0
  · simpa using mkBGVDecryptResidues_eq (fun _ h _ => absurd rfl h) ct10 ![s71]
  · simpa using mkBGVDecryptResidues_eq (fun _ _ h => h.elim (by omega) (by omega)) ct01 Fin.elim0
  · simpa using mkBGVDecryptResidues_eq (fun _ _ h => h.elim (by omega) (by omega)) ct01 Fin.elim0
  · exact mkMapAutResidues_eq (by omega) (by decide) ct10
  · exact mkMapAutResidues_eq (by omega) (by decide) ct20
  · exact mkAutomorphKeySwitchResidues_eq (fun _ h => h.elim (by omega) (by omega)) (by decide)
      rk01 ct01
  · exact mkAutomorphKeySwitchResidues_eq (fun _ h => h.elim (by omega) (by omega)) (by decide)
      rk11 ct10
  · exact mkAutomorphKeySwitchResidues_eq (fun _ h => h.elim (by omega) (by omega)) (by decide)
      rk10 ct10
  · exact mkBGVAutDecryptResidues_eq (fun _ _ h => by rcases h with h | h | h <;> omega)
      (by decide) rk01 ct01 Fin.elim0 Fin.elim0
  · simpa [polyVecResidues, List.ofFn_succ] using
      mkBGVAutDecryptResidues_eq (fun _ _ h => by rcases h with h | h | h <;> omega)
        (by decide) rk11 ct10 ![s01] ![e01]

-- Guard-separation witnesses at `q = 0` for every disjunct of every kept guard.
private example :
    let ct1 : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![0]⟩
    let ct1m : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![0]⟩
    let ct1b : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![1]⟩
    let ct2 : MKCiphertext 0 2 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1]⟩
    let ct2m : MKCiphertext 1 2 0 := ⟨![Negacyclic.ofCoeffs ![0, 1]], Negacyclic.ofCoeffs ![0, 0]⟩
    let ct3 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let s1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![0]
    let s1p : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
    let s2 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![0, 1]
    let e1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![-1]
    let e1p : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let e2 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 0]
    let rk1 : Fin 1 → KeySwitchKey 1 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let rk01 : Fin 0 → KeySwitchKey 1 0 0 := Fin.elim0
    let rk02 : Fin 0 → KeySwitchKey 2 0 0 := Fin.elim0
    mkPartialResidues 1 0 1 (mkCtResidues ct1) 0 (polyResidues s1.coeffs) (List.ofFn e1.coeffs) ≠
      polyResidues (mkPartial 1 ct1 0 s1 e1).coeffs ∧
    mkPartialResidues 2 0 0 (mkCtResidues ct2m) 0 (polyResidues s2.coeffs) (List.ofFn e2.coeffs) ≠
      polyResidues (mkPartial 0 ct2m 0 s2 e2).coeffs ∧
    mkPartialsZip 1 0 1 (mkCtResidues ct1) [polyResidues s1.coeffs] [List.ofFn e1.coeffs] ≠
      List.ofFn (fun i => polyResidues (mkPartial 1 ct1 i (![s1] i) (![e1] i)).coeffs) ∧
    mkPartialsZip 2 0 0 (mkCtResidues ct2m) [polyResidues s2.coeffs] [List.ofFn e2.coeffs] ≠
      List.ofFn (fun i => polyResidues (mkPartial 0 ct2m i (![s2] i) (![e2] i)).coeffs) ∧
    mkCombineResidues 1 0 (mkCtResidues ct1) [polyResidues s1p.coeffs] ≠
      polyResidues (mkCombine ct1 ![s1p]).coeffs ∧
    mkBGVDecryptResidues 1 0 0 (mkCtResidues ct1) [polyResidues s1p.coeffs] ≠
      polyResidues (bgvDecrypt 0 ct1 ![s1p]).coeffs ∧
    mkBGVDecryptResidues 1 3 0 (mkCtResidues ct3) [] ≠
      polyResidues (bgvDecrypt 3 ct3 Fin.elim0).coeffs ∧
    mkMapAutResidues 2 0 3 (mkCtResidues ct2) ≠ mkCtResidues (ct2.mapAut 3 (by decide)) ∧
    mkAutomorphKeySwitchResidues 1 0 1 1 3 (List.ofFn fun i => kskResidues (rk1 i))
        (mkCtResidues ct1m) ≠
      mkCtResidues (mkAutomorphKeySwitch 1 1 3 (by decide) rk1 ct1m) ∧
    mkAutomorphKeySwitchResidues 2 0 1 0 3 (List.ofFn fun i => kskResidues (rk02 i))
        (mkCtResidues ct2) ≠
      mkCtResidues (mkAutomorphKeySwitch 1 0 3 (by decide) rk02 ct2) ∧
    mkBGVAutDecryptResidues 1 0 0 1 1 3 (List.ofFn fun i => kskResidues (rk1 i))
        (mkCtResidues ct1m) [polyResidues s1p.coeffs] [List.ofFn e1p.coeffs] ≠
      polyResidues (bgvDecrypt 0 (mkAutomorphKeySwitch 1 1 3 (by decide) rk1 ct1m)
        fun i => mkPartial 0 (mkAutomorphKeySwitch 1 1 3 (by decide) rk1 ct1m) i
          (![s1p] i) (![e1p] i)).coeffs ∧
    mkBGVAutDecryptResidues 1 2 0 0 1 3 (List.ofFn fun i => kskResidues (rk1 i))
        (mkCtResidues ct1b) [polyResidues s1.coeffs] [List.ofFn e1p.coeffs] ≠
      polyResidues (bgvDecrypt 2 (mkAutomorphKeySwitch 0 1 3 (by decide) rk1 ct1b)
        fun i => mkPartial 2 (mkAutomorphKeySwitch 0 1 3 (by decide) rk1 ct1b) i
          (![s1] i) (![e1p] i)).coeffs ∧
    mkBGVAutDecryptResidues 2 0 0 1 0 3 (List.ofFn fun i => kskResidues (rk02 i))
        (mkCtResidues ct2) [] [] ≠
      polyResidues (bgvDecrypt 0 (mkAutomorphKeySwitch 1 0 3 (by decide) rk02 ct2)
        Fin.elim0).coeffs ∧
    mkBGVAutDecryptResidues 1 3 0 1 0 3 (List.ofFn fun i => kskResidues (rk01 i))
        (mkCtResidues ct3) [] [] ≠
      polyResidues (bgvDecrypt 3 (mkAutomorphKeySwitch 1 0 3 (by decide) rk01 ct3)
        Fin.elim0).coeffs := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    by decide, by decide, by decide, by decide⟩

end Cslib.Crypto.RLWE.MultiKey
