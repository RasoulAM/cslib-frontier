/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.DecryptNative

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Collective Threshold RLWE Protocols

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for all ten additive
`n`-of-`n` multiparty key-generation and switching operations in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean`, reusing
`ThresholdFHE.partialScaledResidues`, `ThresholdFHE.combineResidues`,
`galoisAutomorphResidues`, `negacyclicMulResidues`, `ctMulConstResidues`, `ctAddResidues`,
`addResidues`, `subResidues`, `scaleResidues`, `padResidues`, `powMod`, `encCtResidues`,
`encKeySwitchKeyResidues`, and `encPolyVecResidues` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012]):

1. **1-round collective public key (`collectivePKResidues`)**: pads `a` and folds `addResidues q`
   across share bodies. Agrees under `d ≠ 0 → 1 < n → 0 < q` (including `n = 0` and `n = 1` at
   `q = 0`).
2. **1-round collective automorphism key (`collectiveAutKeyShareResidues`,
   `collectiveAutKeyResidues`)**: reduces `k` modulo `2 * d` before calling
   `galoisAutomorphResidues` and uses `powMod q 2 (j * b)` via linear `zip`, keeping both `k` and
   `b` in binary (`encNat`); derives `ℓ` from `a.length`. Agrees under `d ≠ 0 → ℓ ≠ 0 → 0 < q`
   and `d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q`, respectively.
3. **2-round collective relinearization key (`sumKeySwitchKeysResidues`, `rkgRound1ShareResidues`,
   `rkgRound2ShareResidues`)**: componentwise linear `foldl` of `ctAddResidues q` starting from
   `ℓ` zero ciphertexts, and linear `zip` round-1 / round-2 share builders reusing `powMod` and
   `ctMulConstResidues` (deriving `ℓ` from list lengths on both rounds).
4. **1-round `PCKS` and `CKS` (`pcksShareResidues`, `pcksCombineResidues`, `cksShareResidues`,
   `cksCombineResidues`)**: reuses `partialScaledResidues` and `combineResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean`.

## Scope

Provides the canonical total linear `zip`/`foldl` native residue-list realizations for every
deterministic protocol in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean`,
including `PCKS` and `CKS`, with no `PublicKey/` dependency. Consumed directly by the fail-closed
word-level protocols and end-to-end `PCKS`/`CKS` evaluators in
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean`,
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/CollectiveEvalKeys.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/CollectiveRKG.lean`, whose headline theorems are
registered in `CslibFrontierResults.Entries.ThresholdCollectiveRLWE`, and also hosts the bundled
`CollectiveRkgParty` / `CollectiveRkgShares` / `collectiveRkgKeyResidues` helper reused by
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ComparePolyEvalNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKSNative.lean`.

Reuses `encCtResidues`, `encKeySwitchKeyResidues`, `encPolyVecResidues`, `encList encNat`, and
`encList encIntBin` directly (no new encoding abbreviations or bare nested data tuples). Only the
ring degree `d` is encoded in unary `encUnary` (plus `ℓ` in `sumKeySwitchKeysResidues` to size the
`n = 0` identity key and in `collectiveRkgKeyResidues`). Moduli `q`, scales `η`, bit-widths `b`,
Galois indices `k`, polynomials, keys, shares, and ciphertexts all use binary encodings. All
definitions are computable. Noise bounds, smudging, and security reductions belong to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean` and separate modules.

No `CslibFrontierResults/` entry is claimed directly for this module. Downstream consumer
headlines are registered in `CslibFrontierResults.Entries.ThresholdCollectiveRLWE`.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectivePKResidues`: native 1-round collective public key.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyResidues`: native 1-round collective
  automorphism key share and aggregation.
* `Cslib.Crypto.RLWE.ThresholdFHE.sumKeySwitchKeysResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound1ShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound2ShareResidues`: native componentwise key-switching key
  aggregation and 2-round collective relinearization key shares.
* `Cslib.Crypto.RLWE.ThresholdFHE.pcksShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.pcksCombineResidues`: native 1-round public-key switching share
  and combiner.
* `Cslib.Crypto.RLWE.ThresholdFHE.cksShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksCombineResidues`: native 1-round collective key-switching
  share and combiner.
* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveRkgParty`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encCollectiveRkgParty`,
  `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveRkgShares`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encCollectiveRkgShares`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgSharesResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgKeyResidues`: bundled collective public-key and
  2-round relinearization-key share records, binary encodings, projection, and key builder.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.collectivePKResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyShareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.sumKeySwitchKeysResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound1ShareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound2ShareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.pcksShareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.pcksCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksShareResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgKeyResidues_eq`: exact semantic equivalences on
  canonical residue lists with pointwise zero-collapse guards.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_collectivePKResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_collectiveAutKeyShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_collectiveAutKeyResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_sumKeySwitchKeysResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_rkgRound1ShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_rkgRound2ShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_pcksShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_pcksCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_cksShareResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_cksCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_collectiveRkgKeyResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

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
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Collective Key-Generation and Switching Operations -/

/-- Native residue-list realization of `collectivePK`, padding the common mask `a` and folding
`addResidues q` across party share bodies. -/
@[expose] def collectivePKResidues (d q : ℕ) (a : List ℕ)
    (shares : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  (padResidues d q a, (shares.map Prod.snd).foldl (addResidues q) (List.replicate d 0))

/-- Native residue-list realization of `collectiveAutKeyShare`, reducing `k` modulo `2 * d` before
applying `galoisAutomorphResidues` and scaling by `powMod q 2 (j * b)` via linear `zip` (deriving
`ℓ` from `a.length`). -/
@[expose] def collectiveAutKeyShareResidues (d q η b k : ℕ) (a : List (List ℕ))
    (s_i : List ℕ) (e_i : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let k' := if d = 0 then 0 else k % (2 * d)
  let sPad := padResidues d q s_i
  let sAut := galoisAutomorphResidues d q k' sPad
  ((a.zip e_i).zip (List.range a.length)).map fun ((aj, ej), j) =>
    let aPad := padResidues d q aj
    let term := addResidues q (negacyclicMulResidues d q aPad sPad)
      (scaleResidues q η (padResidues d q ej))
    (aPad, addResidues q term (scaleResidues q (powMod q 2 (j * b)) sAut))

/-- Native residue-list realization of `collectiveAutKey`, summing share bodies column-wise via
`foldl` and pairing with padded masks from `a` (deriving `ℓ` from `a.length`). -/
@[expose] def collectiveAutKeyResidues (d q : ℕ) (a : List (List ℕ))
    (shares : List (List (List ℕ × List ℕ))) : List (List ℕ × List ℕ) :=
  let bodies := shares.foldl
    (fun acc sh => (acc.zip sh).map fun (b, c) => addResidues q b c.2)
    (List.replicate a.length (List.replicate d 0))
  (a.zip bodies).map fun (aj, bj) => (padResidues d q aj, bj)

/-- Native residue-list realization of `sumKeySwitchKeys`, summing `ℓ`-entry key-switching key
shares column-wise via `foldl` of `ctAddResidues q`. -/
@[expose] def sumKeySwitchKeysResidues (d q ℓ : ℕ)
    (shares : List (List (List ℕ × List ℕ))) : List (List ℕ × List ℕ) :=
  shares.foldl
    (fun acc sh => (acc.zip sh).map fun (c₁, c₂) => ctAddResidues q c₁ c₂)
    (List.replicate ℓ (List.replicate d 0, List.replicate d 0))

/-- Native residue-list realization of `rkgRound1Share`, encrypting `2^(j * b) • s_i` under `pk`
using `powMod q 2 (j * b)` and linear `zip` (deriving `ℓ` from `u_i.length`). -/
@[expose] def rkgRound1ShareResidues (d q η b : ℕ) (pk : List ℕ × List ℕ) (s_i : List ℕ)
    (u_i e₀_i e₁_i : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let aPad := padResidues d q pk.1
  let bPad := padResidues d q pk.2
  let sPad := padResidues d q s_i
  ((u_i.zip (e₀_i.zip e₁_i)).zip (List.range u_i.length)).map fun ((uj, e₀j, e₁j), j) =>
    let uPad := padResidues d q uj
    let c₀ := addResidues q (negacyclicMulResidues d q aPad uPad)
      (scaleResidues q η (padResidues d q e₀j))
    let c₁ := addResidues q (negacyclicMulResidues d q bPad uPad)
      (scaleResidues q η (padResidues d q e₁j))
    (c₀, addResidues q c₁ (scaleResidues q (powMod q 2 (j * b)) sPad))

/-- Native residue-list realization of `rkgRound2Share`, multiplying each entry of `h0` by `s_i`
and adding a fresh encryption of `0` under `pk` via linear `zip`. -/
@[expose] def rkgRound2ShareResidues (d q η : ℕ) (pk : List ℕ × List ℕ)
    (h0 : List (List ℕ × List ℕ)) (s_i : List ℕ)
    (r_i e₂_i e₃_i : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let aPad := padResidues d q pk.1
  let bPad := padResidues d q pk.2
  let sPad := padResidues d q s_i
  ((h0.zip r_i).zip (e₂_i.zip e₃_i)).map fun ((hj, rj), (e₂j, e₃j)) =>
    let rPad := padResidues d q rj
    let c₀ := addResidues q (negacyclicMulResidues d q aPad rPad)
      (scaleResidues q η (padResidues d q e₂j))
    let c₁ := addResidues q (negacyclicMulResidues d q bPad rPad)
      (scaleResidues q η (padResidues d q e₃j))
    ctAddResidues q (ctMulConstResidues d q sPad hj) (c₀, c₁)

/-- Native residue-list realization of `pcksShare`, encrypting `-(ct.mask * s_i)` under `pk'`. -/
@[expose] def pcksShareResidues (d q η : ℕ) (pk' ct : List ℕ × List ℕ)
    (s_i u_i e₀_i e₁_i : List ℕ) : List ℕ × List ℕ :=
  let aPad := padResidues d q pk'.1
  let bPad := padResidues d q pk'.2
  let uPad := padResidues d q u_i
  let c₀ := addResidues q (negacyclicMulResidues d q aPad uPad)
    (scaleResidues q η (padResidues d q e₀_i))
  let c₁ := addResidues q (negacyclicMulResidues d q bPad uPad)
    (scaleResidues q η (padResidues d q e₁_i))
  let cMask := negacyclicMulResidues d q (padResidues d q ct.1) (padResidues d q s_i)
  (c₀, subResidues q c₁ cMask)

/-- Native residue-list realization of `pcksCombine`, folding `addResidues q` across share masks
(from `0`) and share bodies (from `padResidues d q ct.2`). -/
@[expose] def pcksCombineResidues (d q : ℕ) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  ((shares.map Prod.fst).foldl (addResidues q) (List.replicate d 0),
    (shares.map Prod.snd).foldl (addResidues q) (padResidues d q ct.2))

/-- Native residue-list realization of `cksShare`, reusing `partialScaledResidues` at scale `η`
and secret difference `s_i - s'_i`. -/
@[expose] def cksShareResidues (d q η : ℕ) (ct : List ℕ × List ℕ)
    (s_i s'_i : List ℕ) (e_sm_i : List ℤ) : List ℕ :=
  partialScaledResidues d q (η : ℤ) ct
    (subResidues q (padResidues d q s_i) (padResidues d q s'_i)) e_sm_i

/-- Native residue-list realization of `cksCombine`, reusing `combineResidues` for the body. -/
@[expose] def cksCombineResidues (d q : ℕ) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) : List ℕ × List ℕ :=
  (padResidues d q ct.1, combineResidues d q ct shares)

/-! ### 2. Exact Semantic Equivalences -/

private theorem encTermRes_eq {d q : ℕ} [NeZero q] (η : ℕ)
    (a u e : Negacyclic (ZMod q) d) :
    addResidues q (negacyclicMulResidues d q (polyResidues a.coeffs) (polyResidues u.coeffs))
        (scaleResidues q η (polyResidues e.coeffs)) =
      polyResidues (a * u + (η : ZMod q) • e).coeffs := by
  have hmul : negacyclicMulResidues d q (polyResidues a.coeffs) (polyResidues u.coeffs) =
      polyResidues (a * u).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs u.coeffs
  have hsc : scaleResidues q η (polyResidues e.coeffs) =
      polyResidues ((η : ZMod q) • e).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul] using
      scaleResidues_polyResidues η e.coeffs
  rw [hmul, hsc, addResidues_polyResidues, ← Negacyclic.coeffs_add]

private theorem foldl_zip_add_proj_eq (q : ℕ) (rsel : List ℕ × List ℕ → List ℕ)
    (xs : List (List (List ℕ × List ℕ))) (acc : List (List ℕ)) :
    xs.foldl (fun a sh => (a.zip sh).map fun x => addResidues q x.1 (rsel x.2)) acc =
      (xs.map (List.map rsel)).foldl
        (fun a sh => (a.zip sh).map fun x => addResidues q x.1 x.2) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons sh xs ih =>
    have hstep : (acc.zip sh).map (fun x => addResidues q x.1 (rsel x.2)) =
        (acc.zip (sh.map rsel)).map (fun x => addResidues q x.1 x.2) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    exact (congrArg (fun a => xs.foldl _ a) hstep).trans (ih _)

private theorem foldl_ctAdd_split (q : ℕ) (xs : List (List (List ℕ × List ℕ)))
    (am ab : List (List ℕ)) :
    xs.foldl (fun acc sh => (acc.zip sh).map fun x => ctAddResidues q x.1 x.2) (am.zip ab) =
      ((xs.map (List.map Prod.fst)).foldl
        (fun a sh => (a.zip sh).map fun x => addResidues q x.1 x.2) am).zip
      ((xs.map (List.map Prod.snd)).foldl
        (fun a sh => (a.zip sh).map fun x => addResidues q x.1 x.2) ab) := by
  induction xs generalizing am ab with
  | nil => rfl
  | cons sh xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    have hz : ((am.zip ab).zip sh).map (fun x => ctAddResidues q x.1 x.2) =
        ((am.zip (sh.map Prod.fst)).map fun x => addResidues q x.1 x.2).zip
          ((ab.zip (sh.map Prod.snd)).map fun x => addResidues q x.1 x.2) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [ctAddResidues]
    rw [hz]
    exact ih _ _

private theorem foldl_zip_addResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q)
    (fs : Fin n → Fin ℓ → Negacyclic (ZMod q) d) :
    (List.ofFn fun i => List.ofFn fun j => polyResidues (fs i j).coeffs).foldl
      (fun acc sh => (acc.zip sh).map fun (b, c) => addResidues q b c)
      (List.replicate ℓ (List.replicate d 0)) =
    List.ofFn fun j => polyResidues (∑ i : Fin n, fs i j).coeffs := by
  by_cases hd : d = 0
  · subst hd
    have hstep (xs : List (Fin ℓ → Negacyclic (ZMod q) 0)) (acc : List (List ℕ))
        (hacc : acc = List.replicate ℓ []) :
        (xs.map fun f => List.ofFn fun j => polyResidues (f j).coeffs).foldl
          (fun a sh => (a.zip sh).map fun (b, c) => addResidues q b c) acc =
        List.replicate ℓ [] := by
      induction xs generalizing acc with
      | nil => exact hacc
      | cons f xs ih =>
        subst hacc
        refine ih _ (List.ext_getElem (by simp) fun _ _ _ => ?_)
        simp [addResidues, polyResidues]
    simpa [polyResidues, List.map_ofFn, Function.comp_def] using
      hstep (List.ofFn fs) (List.replicate ℓ []) rfl
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      have hnil (xs : List (List (List ℕ))) :
          xs.foldl (fun a sh => (a.zip sh).map fun (b, c) => addResidues q b c) [] = [] := by
        induction xs with
        | nil => rfl
        | cons _ xs ih => exact ih
      simpa using hnil _
    · match n with
      | 0 => simp [polyResidues]
      | 1 =>
        simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
          Fin.sum_univ_one]
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [List.getElem_map, List.getElem_zip, List.getElem_replicate, List.getElem_ofFn]
        simpa [ctResidues] using congrArg Prod.snd (foldl_addResidues_ctOfFn (n := 1)
          (fun _ h => absurd h (by decide))
          (fun _ => (⟨0, fs 0 ⟨j, by simpa using hj⟩⟩ : Ciphertext d q)))
      | n' + 2 =>
        have : NeZero q := ⟨(hq hd hℓ (by omega)).ne'⟩
        have step (xs : List (Fin ℓ → Negacyclic (ZMod q) d))
            (acc : Fin ℓ → Negacyclic (ZMod q) d) :
            (xs.map fun g => List.ofFn fun j => polyResidues (g j).coeffs).foldl
              (fun a sh => (a.zip sh).map fun (b, c) => addResidues q b c)
              (List.ofFn fun j => polyResidues (acc j).coeffs) =
            List.ofFn fun j => polyResidues (acc j + (xs.map fun g => g j).sum).coeffs := by
          induction xs generalizing acc with
          | nil => simp
          | cons g xs ih =>
            simp only [List.map_cons, List.foldl_cons, Cslib.ForMathlib.List.zip_ofFn,
              List.map_ofFn, Function.comp_def, addResidues_polyResidues,
              ← Negacyclic.coeffs_add, List.sum_cons, ← add_assoc]
            exact ih (fun j => acc j + g j)
        have hrep : List.replicate ℓ (List.replicate d 0) =
            List.ofFn fun _ : Fin ℓ => polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
          List.ext_getElem (by simp) fun _ _ _ => by simp [polyResidues]
        rw [hrep]
        simpa only [List.map_ofFn, Function.comp_def, Pi.zero_apply, zero_add, List.sum_ofFn] using
          step (List.ofFn fs) 0

private theorem foldl_zip_kskProj_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q)
    (shares : Fin n → KeySwitchKey d q ℓ) (sel : Ciphertext d q → Negacyclic (ZMod q) d)
    (rsel : List ℕ × List ℕ → List ℕ)
    (hsel : ∀ ct : Ciphertext d q, rsel (ctResidues ct) = polyResidues (sel ct).coeffs) :
    (kskFamilyResidues shares).foldl
      (fun a sh => (a.zip sh).map fun x => addResidues q x.1 (rsel x.2))
      (List.replicate ℓ (List.replicate d 0)) =
    List.ofFn fun j => polyResidues (∑ i : Fin n, sel ((shares i).entries j)).coeffs := by
  have hcongr (xs : List (KeySwitchKey d q ℓ)) (acc : List (List ℕ)) :
      (xs.map kskResidues).foldl
        (fun a sh => (a.zip sh).map fun x => addResidues q x.1 (rsel x.2)) acc =
      (xs.map fun sh => List.ofFn fun j => polyResidues (sel (sh.entries j)).coeffs).foldl
        (fun a sh => (a.zip sh).map fun (u, c) => addResidues q u c) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons sh xs ih =>
      have hstep : (acc.zip (kskResidues sh)).map (fun x => addResidues q x.1 (rsel x.2)) =
          (acc.zip (List.ofFn fun j => polyResidues (sel (sh.entries j)).coeffs)).map
            (fun (u, c) => addResidues q u c) :=
        List.ext_getElem (by simp [kskResidues]) fun _ _ _ => by simp [kskResidues, hsel]
      exact (congrArg (fun a => (xs.map kskResidues).foldl _ a) hstep).trans (ih _)
  rw [show kskFamilyResidues shares = (List.ofFn shares).map kskResidues by
      simp [kskFamilyResidues, Function.comp_def], hcongr]
  simpa only [List.map_ofFn, Function.comp_def] using
    foldl_zip_addResidues_eq hq (fun i j => sel ((shares i).entries j))

/-- `collectivePKResidues` agrees with `ctResidues ∘ collectivePK` whenever
`d ≠ 0 → 1 < n → 0 < q` (including `d = 0`, `n = 0`, and `n = 1` at `q = 0`). -/
theorem collectivePKResidues_eq {d q n : ℕ} (hq : d ≠ 0 → 1 < n → 0 < q)
    (a : Negacyclic (ZMod q) d) (shares : Fin n → Ciphertext d q) :
    collectivePKResidues d q (polyResidues a.coeffs) (List.ofFn fun i => ctResidues (shares i)) =
      ctResidues (collectivePK a shares) := by
  exact Prod.ext (padResidues_polyResidues a.coeffs)
    (by
      simpa only [collectivePKResidues, collectivePK, ctResidues] using
        congrArg Prod.snd (foldl_addResidues_ctOfFn hq shares))

/-- `collectiveAutKeyShareResidues` agrees with `kskResidues ∘ collectiveAutKeyShare` whenever
`d ≠ 0 → ℓ ≠ 0 → 0 < q` (including `d = 0` and `ℓ = 0` at `q = 0`). -/
theorem collectiveAutKeyShareResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 0 < q)
    (η b k : ℕ) (hk : Odd k) (a : Fin ℓ → Negacyclic (ZMod q) d)
    (s_i : Negacyclic (ZMod q) d) (e_i : Fin ℓ → Negacyclic (ZMod q) d) :
    collectiveAutKeyShareResidues d q η b k (List.ofFn fun j => polyResidues (a j).coeffs)
        (polyResidues s_i.coeffs) (List.ofFn fun j => polyResidues (e_i j).coeffs) =
      kskResidues (collectiveAutKeyShare η b k hk a s_i e_i) := by
  by_cases hd : d = 0
  · subst hd
    simp only [collectiveAutKeyShareResidues, kskResidues, ctResidues,
      Cslib.ForMathlib.List.zip_ofFn, polyResidues, addResidues, negacyclicMulResidues,
      scaleResidues, padResidues]
    refine List.ext_getElem (by simp) fun _ _ _ => by simp
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      simp [collectiveAutKeyShareResidues, kskResidues]
    · have : NeZero q := ⟨(hq hd hℓ).ne'⟩
      have haut : galoisAutomorphResidues d q (if d = 0 then 0 else k % (2 * d))
          (polyResidues s_i.coeffs) =
          polyResidues (galoisAutomorph k hk s_i).coeffs := by
        rw [ite_eq_right hd]
        exact galoisAutomorphResidues_mod_polyResidues (fun _ => (hq hd hℓ).ne') k hk s_i
      dsimp only [collectiveAutKeyShareResidues, kskResidues]
      rw [padResidues_polyResidues, haut, List.length_ofFn, Cslib.ForMathlib.List.zip_ofFn]
      refine List.ext_getElem (by simp) fun j _ _ => ?_
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getElem_range,
        ctResidues, collectiveAutKeyShare, Ciphertext.mask_add, Ciphertext.body_add, add_zero,
        PublicKey.keyGenDet, padResidues_polyResidues, encTermRes_eq,
        powMod_of_ne_zero (hq hd hℓ).ne']
      refine Prod.ext rfl ?_
      rw [scaleResidues_polyResidues, addResidues_polyResidues, ← Negacyclic.coeffs_smul,
        ← Negacyclic.coeffs_add, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

/-- `collectiveAutKeyResidues` agrees with `kskResidues ∘ collectiveAutKey` whenever
`d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q` (including `d = 0`, `ℓ = 0`, `n = 0`, and `n = 1` at `q = 0`). -/
theorem collectiveAutKeyResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q)
    (a : Fin ℓ → Negacyclic (ZMod q) d) (shares : Fin n → KeySwitchKey d q ℓ) :
    collectiveAutKeyResidues d q (List.ofFn fun j => polyResidues (a j).coeffs)
        (kskFamilyResidues shares) =
      kskResidues (collectiveAutKey a shares) := by
  have hbody := foldl_zip_kskProj_eq hq shares Ciphertext.body Prod.snd (fun _ => rfl)
  dsimp only [collectiveAutKeyResidues, kskResidues] at hbody ⊢
  rw [List.length_ofFn, hbody, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => Prod.ext (padResidues_polyResidues (a j).coeffs) rfl)

/-- `sumKeySwitchKeysResidues` agrees with `kskResidues ∘ sumKeySwitchKeys` whenever
`d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q` (including `d = 0`, `ℓ = 0`, `n = 0`, and `n = 1` at `q = 0`). -/
theorem sumKeySwitchKeysResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 1 < n → 0 < q)
    (shares : Fin n → KeySwitchKey d q ℓ) :
    sumKeySwitchKeysResidues d q ℓ (kskFamilyResidues shares) =
      kskResidues (sumKeySwitchKeys shares) := by
  have hm := foldl_zip_kskProj_eq hq shares Ciphertext.mask Prod.fst (fun _ => rfl)
  have hb := foldl_zip_kskProj_eq hq shares Ciphertext.body Prod.snd (fun _ => rfl)
  rw [foldl_zip_add_proj_eq] at hm hb
  dsimp only [sumKeySwitchKeysResidues, kskResidues] at hm hb ⊢
  rw [show List.replicate ℓ (List.replicate d 0, List.replicate d 0) =
      (List.replicate ℓ (List.replicate d 0)).zip (List.replicate ℓ (List.replicate d 0)) by
        simp, foldl_ctAdd_split, hm, hb, Cslib.ForMathlib.List.zip_ofFn]
  rfl

/-- `rkgRound1ShareResidues` agrees with `kskResidues ∘ rkgRound1Share` whenever
`d ≠ 0 → ℓ ≠ 0 → 0 < q` (including `d = 0` and `ℓ = 0` at `q = 0`). -/
theorem rkgRound1ShareResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 0 < q)
    (η b : ℕ) (pk : Ciphertext d q) (s_i : Negacyclic (ZMod q) d)
    (u_i e₀_i e₁_i : Fin ℓ → Negacyclic (ZMod q) d) :
    rkgRound1ShareResidues d q η b (ctResidues pk) (polyResidues s_i.coeffs)
        (List.ofFn fun j => polyResidues (u_i j).coeffs)
        (List.ofFn fun j => polyResidues (e₀_i j).coeffs)
        (List.ofFn fun j => polyResidues (e₁_i j).coeffs) =
      kskResidues (rkgRound1Share η b pk s_i u_i e₀_i e₁_i) := by
  by_cases hd : d = 0
  · subst hd
    simp only [rkgRound1ShareResidues, kskResidues, ctResidues,
      Cslib.ForMathlib.List.zip_ofFn, polyResidues, addResidues, negacyclicMulResidues,
      scaleResidues, padResidues]
    refine List.ext_getElem (by simp) fun _ _ _ => by simp
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      simp [rkgRound1ShareResidues, kskResidues]
    · have : NeZero q := ⟨(hq hd hℓ).ne'⟩
      dsimp only [rkgRound1ShareResidues, kskResidues, ctResidues]
      rw [List.length_ofFn, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn]
      refine List.ext_getElem (by simp) fun _ _ _ => ?_
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getElem_range,
        rkgRound1Share, PublicKey.encryptDet, padResidues_polyResidues, encTermRes_eq,
        powMod_of_ne_zero (hq hd hℓ).ne']
      refine Prod.ext rfl ?_
      rw [scaleResidues_polyResidues, addResidues_polyResidues, ← Negacyclic.coeffs_smul,
        ← Negacyclic.coeffs_add, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

/-- `rkgRound2ShareResidues` agrees with `kskResidues ∘ rkgRound2Share` whenever
`d ≠ 0 → ℓ ≠ 0 → 0 < q` (including `d = 0` and `ℓ = 0` at `q = 0`). -/
theorem rkgRound2ShareResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 0 < q)
    (η : ℕ) (pk : Ciphertext d q) (h0 : KeySwitchKey d q ℓ) (s_i : Negacyclic (ZMod q) d)
    (r_i e₂_i e₃_i : Fin ℓ → Negacyclic (ZMod q) d) :
    rkgRound2ShareResidues d q η (ctResidues pk) (kskResidues h0) (polyResidues s_i.coeffs)
        (List.ofFn fun j => polyResidues (r_i j).coeffs)
        (List.ofFn fun j => polyResidues (e₂_i j).coeffs)
        (List.ofFn fun j => polyResidues (e₃_i j).coeffs) =
      kskResidues (rkgRound2Share η pk h0 s_i r_i e₂_i e₃_i) := by
  by_cases hd : d = 0
  · subst hd
    simp only [rkgRound2ShareResidues, kskResidues, ctResidues, ctAddResidues, ctMulConstResidues,
      Cslib.ForMathlib.List.zip_ofFn, polyResidues, addResidues, negacyclicMulResidues,
      scaleResidues, padResidues]
    refine List.ext_getElem (by simp) fun _ _ _ => by simp
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      simp [rkgRound2ShareResidues, kskResidues]
    · have : NeZero q := ⟨(hq hd hℓ).ne'⟩
      dsimp only [rkgRound2ShareResidues, kskResidues, ctResidues]
      rw [Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      simp only [Function.comp_def, padResidues_polyResidues, encTermRes_eq,
        rkgRound2Share, PublicKey.encryptDet, add_zero]
      rw [show (polyResidues (h0.entries j).mask.coeffs, polyResidues (h0.entries j).body.coeffs) =
        ctResidues (h0.entries j) from rfl, ctMulConstResidues_eq]
      exact ctAddResidues_eq ((h0.entries j).mulConst s_i)
        ⟨pk.mask * r_i j + (η : ZMod q) • e₂_i j, pk.body * r_i j + (η : ZMod q) • e₃_i j⟩

/-- `pcksShareResidues` agrees with `ctResidues ∘ pcksShare` whenever `d ≠ 0 → 0 < q` (including
`d = 0` at `q = 0`). -/
theorem pcksShareResidues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q) (η : ℕ)
    (pk' ct : Ciphertext d q) (s_i u_i e₀_i e₁_i : Negacyclic (ZMod q) d) :
    pcksShareResidues d q η (ctResidues pk') (ctResidues ct) (polyResidues s_i.coeffs)
        (polyResidues u_i.coeffs) (polyResidues e₀_i.coeffs) (polyResidues e₁_i.coeffs) =
      ctResidues (pcksShare η pk' ct s_i u_i e₀_i e₁_i) := by
  by_cases hd : d = 0
  · subst hd
    simp [pcksShareResidues, ctResidues, polyResidues, addResidues, subResidues,
      negacyclicMulResidues, scaleResidues, padResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s_i.coeffs) =
        polyResidues (ct.mask * s_i).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (hq hd) ct.mask.coeffs s_i.coeffs
    dsimp only [pcksShareResidues, pcksShare, PublicKey.encryptDet, ctResidues]
    simp only [padResidues_polyResidues, encTermRes_eq, hmul, subResidues_polyResidues,
      sub_eq_add_neg, Negacyclic.coeffs_add, Negacyclic.coeffs_neg]

/-- `pcksCombineResidues` agrees with `ctResidues ∘ pcksCombine` whenever `d ≠ 0 → n ≠ 0 → 0 < q`
(including `d = 0` and `n = 0` at `q = 0`). -/
theorem pcksCombineResidues_eq {d q n : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (shares : Fin n → Ciphertext d q) :
    pcksCombineResidues d q (ctResidues ct) (List.ofFn fun i => ctResidues (shares i)) =
      ctResidues (pcksCombine ct shares) := by
  by_cases hd : d = 0
  · subst hd
    have hnil (m : ℕ) : (List.replicate m ([] : List ℕ)).foldl (addResidues q) [] = [] := by
      simpa using foldl_addResidues_replicate_zero 0 q (List.replicate m ([] : List ℕ))
        (fun _ hx => List.eq_of_mem_replicate hx)
    simp [pcksCombineResidues, pcksCombine, ctResidues, polyResidues, padResidues, hnil]
  · by_cases hn : n = 0
    · subst hn
      refine Prod.ext (by simp [pcksCombineResidues, pcksCombine, ctResidues, polyResidues]) ?_
      simp only [pcksCombineResidues, pcksCombine, ctResidues, List.ofFn_zero, List.map_nil,
        List.foldl_nil, Fin.sum_univ_zero, add_zero]
      exact padResidues_polyResidues ct.body.coeffs
    · have : NeZero q := ⟨(hq hd hn).ne'⟩
      have hmask := foldl_addResidues_eq (List.ofFn fun i => (shares i).mask)
        (fun _ _ => hq hd hn) 0
      have hbody := foldl_addResidues_eq (List.ofFn fun i => (shares i).body)
        (fun _ _ => hq hd hn) ct.body
      rw [show polyResidues (0 : Negacyclic (ZMod q) d).coeffs = List.replicate d 0 from
        polyResidues_zero] at hmask
      dsimp only [pcksCombineResidues, pcksCombine, ctResidues]
      rw [padResidues_polyResidues]
      simp only [List.map_ofFn, Function.comp_def, zero_add, List.sum_ofFn] at hmask hbody ⊢
      exact Prod.ext hmask hbody

/-- `cksShareResidues` agrees with `polyResidues ∘ cksShare` whenever `d ≠ 0 → 0 < q` (including
`d = 0` at `q = 0`). -/
theorem cksShareResidues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q) (η : ℕ)
    (ct : Ciphertext d q) (s_i s'_i : Negacyclic (ZMod q) d) (e_sm_i : Negacyclic ℤ d) :
    cksShareResidues d q η (ctResidues ct) (polyResidues s_i.coeffs) (polyResidues s'_i.coeffs)
        (List.ofFn e_sm_i.coeffs) =
      polyResidues (cksShare η ct s_i s'_i e_sm_i).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [cksShareResidues, partialScaledResidues, polyResidues, addResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    dsimp only [cksShareResidues, cksShare]
    simp only [padResidues_polyResidues, subResidues_polyResidues, ← Negacyclic.coeffs_sub]
    exact partialScaledResidues_eq (η : ℤ) (fun _ _ => hq hd) ct (s_i - s'_i) e_sm_i

/-- `cksCombineResidues` agrees with `ctResidues ∘ cksCombine` whenever `d ≠ 0 → n ≠ 0 → 0 < q`
(including `d = 0` and `n = 0` at `q = 0`). -/
theorem cksCombineResidues_eq {d q n : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (shares : Fin n → Negacyclic (ZMod q) d) :
    cksCombineResidues d q (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs) =
      ctResidues (cksCombine ct shares) :=
  Prod.ext (padResidues_polyResidues ct.mask.coeffs) (combineResidues_eq hq ct shares)

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `collectivePKResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`a`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_collectivePKResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List ℕ} {shares : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encKeySwitchKeyResidues) :
    ComputableInPolyTime (fun x => collectivePKResidues (d x) (q x) (a x) (shares x))
      enc encCtResidues := by
  have hsum := computableInPolyTime_foldl_addResidues hd hq
    (show ComputableInPolyTime (fun x => (shares x).map Prod.snd) enc encPolyVecResidues by
      realize_ppt)
  unfold collectivePKResidues
  realize_ppt

/-- `collectiveAutKeyShareResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `η`, `b`, `k`, `a`, `s_i`, and `e_i`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveAutKeyShareResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b k : α → ℕ} {a e_i : α → List (List ℕ)} {s_i : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (he : ComputableInPolyTime e_i enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => collectiveAutKeyShareResidues (d x) (q x) (η x) (b x) (k x) (a x) (s_i x) (e_i x))
      enc encKeySwitchKeyResidues := by
  have h2d : ComputableInPolyTime (fun x => 2 * d x) enc encUnary := by realize_ppt
  have hk' : ComputableInPolyTime (fun x => if d x = 0 then 0 else k x % (2 * d x)) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' h2d
      (by realize_ppt : ComputableInPolyTime (fun x => if d x = 0 then 0 else k x % (2 * d x))
        enc encNat)).of_enc_eq fun x => congrArg encUnary <|
      by by_cases h0 : d x = 0
         · simp [h0]
         · simp [h0, (Nat.mod_lt _ (by omega : 0 < 2 * d x)).le]
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he' => computableInPolyTime_powMod hM (.const 2) he'
  realize_ppt [collectiveAutKeyShareResidues]

/-- `collectiveAutKeyResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `a`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveAutKeyResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List (List ℕ)} {shares : α → List (List (List ℕ × List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hsh : ComputableInPolyTime shares enc (encList encKeySwitchKeyResidues)) :
    ComputableInPolyTime (fun x => collectiveAutKeyResidues (d x) (q x) (a x) (shares x))
      enc encKeySwitchKeyResidues := by
  have hℓ : ComputableInPolyTime (fun x => (a x).length) enc encUnary := by realize_ppt
  have hbodies : ComputableInPolyTime
      (fun x => (shares x).foldl
        (fun acc sh => (acc.zip sh).map fun p => addResidues (q x) p.1 p.2.2)
        (List.replicate (a x).length (List.replicate (d x) 0)))
      enc encPolyVecResidues :=
    (computableInPolyTime_foldl_zipAdd hd hq hℓ
      (show ComputableInPolyTime (fun x => (shares x).map (List.map Prod.snd))
        enc (encList encPolyVecResidues) by realize_ppt)).of_enc_eq fun x =>
      congrArg encPolyVecResidues
        (foldl_zip_add_proj_eq (q x) Prod.snd (shares x)
          (List.replicate (a x).length (List.replicate (d x) 0)))
  unfold collectiveAutKeyResidues
  realize_ppt

/-- `sumKeySwitchKeysResidues` is computable in uniform polynomial time with unary `d`, `ℓ` and
binary `q` and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_sumKeySwitchKeysResidues {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ} {shares : α → List (List (List ℕ × List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hsh : ComputableInPolyTime shares enc (encList encKeySwitchKeyResidues)) :
    ComputableInPolyTime (fun x => sumKeySwitchKeysResidues (d x) (q x) (ℓ x) (shares x))
      enc encKeySwitchKeyResidues := by
  have hm := computableInPolyTime_foldl_zipAdd hd hq hℓ
    (show ComputableInPolyTime (fun x => (shares x).map (List.map Prod.fst))
      enc (encList encPolyVecResidues) by realize_ppt)
  have hb := computableInPolyTime_foldl_zipAdd hd hq hℓ
    (show ComputableInPolyTime (fun x => (shares x).map (List.map Prod.snd))
      enc (encList encPolyVecResidues) by realize_ppt)
  refine (show ComputableInPolyTime (fun x =>
      ((shares x).map (List.map Prod.fst)).foldl
          (fun a sh => (a.zip sh).map fun p => addResidues (q x) p.1 p.2)
          (List.replicate (ℓ x) (List.replicate (d x) 0)) |>.zip
      (((shares x).map (List.map Prod.snd)).foldl
          (fun a sh => (a.zip sh).map fun p => addResidues (q x) p.1 p.2)
          (List.replicate (ℓ x) (List.replicate (d x) 0))))
      enc encKeySwitchKeyResidues by realize_ppt).of_enc_eq fun x =>
    congrArg encKeySwitchKeyResidues <| by
      dsimp only [sumKeySwitchKeysResidues]
      rw [show List.replicate (ℓ x) (List.replicate (d x) 0, List.replicate (d x) 0) =
          (List.replicate (ℓ x) (List.replicate (d x) 0)).zip
            (List.replicate (ℓ x) (List.replicate (d x) 0)) by simp, foldl_ctAdd_split]

/-- `rkgRound1ShareResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `η`, `b`, `pk`, `s_i`, `u_i`, `e₀_i`, and `e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_rkgRound1ShareResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b : α → ℕ} {pk : α → List ℕ × List ℕ} {s_i : α → List ℕ}
    {u_i e₀_i e₁_i : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hpk : ComputableInPolyTime pk enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc encPolyVecResidues)
    (he₀ : ComputableInPolyTime e₀_i enc encPolyVecResidues)
    (he₁ : ComputableInPolyTime e₁_i enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rkgRound1ShareResidues (d x) (q x) (η x) (b x) (pk x) (s_i x)
        (u_i x) (e₀_i x) (e₁_i x))
      enc encKeySwitchKeyResidues := by
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (.const 2) he
  realize_ppt [rkgRound1ShareResidues]

/-- `rkgRound2ShareResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `η`, `pk`, `h0`, `s_i`, `r_i`, `e₂_i`, and `e₃_i`. -/
@[fun_prop]
theorem computableInPolyTime_rkgRound2ShareResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {pk : α → List ℕ × List ℕ}
    {h0 : α → List (List ℕ × List ℕ)} {s_i : α → List ℕ}
    {r_i e₂_i e₃_i : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hpk : ComputableInPolyTime pk enc encCtResidues)
    (hh0 : ComputableInPolyTime h0 enc encKeySwitchKeyResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hr : ComputableInPolyTime r_i enc encPolyVecResidues)
    (he₂ : ComputableInPolyTime e₂_i enc encPolyVecResidues)
    (he₃ : ComputableInPolyTime e₃_i enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rkgRound2ShareResidues (d x) (q x) (η x) (pk x) (h0 x) (s_i x)
        (r_i x) (e₂_i x) (e₃_i x))
      enc encKeySwitchKeyResidues := by
  realize_ppt [rkgRound2ShareResidues]

/-- `pcksShareResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`η`, `pk'`, `ct`, `s_i`, `u_i`, `e₀_i`, and `e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_pcksShareResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {pk' ct : α → List ℕ × List ℕ} {s_i u_i e₀_i e₁_i : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hpk' : ComputableInPolyTime pk' enc encCtResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he₀ : ComputableInPolyTime e₀_i enc (encList encNat))
    (he₁ : ComputableInPolyTime e₁_i enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => pcksShareResidues (d x) (q x) (η x) (pk' x) (ct x) (s_i x) (u_i x) (e₀_i x)
        (e₁_i x))
      enc encCtResidues := by
  realize_ppt [pcksShareResidues]

/-- `pcksCombineResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ct`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_pcksCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encKeySwitchKeyResidues) :
    ComputableInPolyTime (fun x => pcksCombineResidues (d x) (q x) (ct x) (shares x))
      enc encCtResidues := by
  have hmask := computableInPolyTime_foldl_addResidues hd hq
    (show ComputableInPolyTime (fun x => (shares x).map Prod.fst) enc encPolyVecResidues by
      realize_ppt)
  have hbody : ComputableInPolyTime
      (fun x => ((shares x).map Prod.snd).foldl (addResidues (q x))
        (padResidues (d x) (q x) (ct x).2))
      enc (encList encNat) :=
    (computableInPolyTime_foldl_addResidues hd hq
      (show ComputableInPolyTime
        (fun x => padResidues (d x) (q x) (ct x).2 :: (shares x).map Prod.snd)
        enc encPolyVecResidues by realize_ppt)).of_enc_eq fun x =>
      congrArg (encList encNat) <| by
        simp only [List.foldl_cons]
        refine congrArg (fun acc => ((shares x).map Prod.snd).foldl (addResidues (q x)) acc) ?_
        refine List.ext_getElem (by simp [addResidues, padResidues]) fun _ _ _ => ?_
        simp only [addResidues, padResidues, List.getElem_map, List.getElem_zip,
          List.getElem_replicate, List.getElem_range, zero_add]
        cases q x with
        | zero => simp
        | succ q' => simp
  unfold pcksCombineResidues
  realize_ppt

/-- `cksShareResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`η`, `ct`, `s_i`, `s'_i`, and `e_sm_i`. -/
@[fun_prop]
theorem computableInPolyTime_cksShareResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {ct : α → List ℕ × List ℕ} {s_i s'_i : α → List ℕ}
    {e_sm_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (hs' : ComputableInPolyTime s'_i enc (encList encNat))
    (he : ComputableInPolyTime e_sm_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => cksShareResidues (d x) (q x) (η x) (ct x) (s_i x) (s'_i x) (e_sm_i x))
      enc (encList encNat) := by
  unfold cksShareResidues
  realize_ppt

/-- `cksCombineResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ct`, and `shares`. -/
@[fun_prop]
theorem computableInPolyTime_cksCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => cksCombineResidues (d x) (q x) (ct x) (shares x))
      enc encCtResidues := by
  unfold cksCombineResidues
  realize_ppt

/-! ### 4. Concrete Witnesses and Guard Separations -/

private def witPoly4 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def witA4 : Negacyclic (ZMod 17) 4 := witPoly4 3 7 11 5
private def witAVec4 : Fin 2 → Negacyclic (ZMod 17) 4 := ![witPoly4 2 4 6 8, witPoly4 1 3 5 7]
private def witS4 : Fin 2 → Negacyclic (ZMod 17) 4 := ![witPoly4 1 2 0 1, witPoly4 0 1 3 2]
private def witS4' : Fin 2 → Negacyclic (ZMod 17) 4 := ![witPoly4 2 0 1 3, witPoly4 1 2 2 0]
private def witE4 : Fin 2 → Negacyclic (ZMod 17) 4 := ![witPoly4 1 0 2 1, witPoly4 2 1 0 3]
private def witEVec4 : Fin 2 → Fin 2 → Negacyclic (ZMod 17) 4 :=
  ![![witPoly4 1 1 0 2, witPoly4 0 2 1 1], ![witPoly4 2 0 1 0, witPoly4 1 2 3 1]]
private def witCt4 : Ciphertext 4 17 := ⟨witPoly4 4 9 13 2, witPoly4 6 1 15 8⟩
private def witPK4 : Ciphertext 4 17 :=
  collectivePK witA4 (fun i => PublicKey.keyGenDet 3 (witS4 i) witA4 (witE4 i))
private def witAutShares4 : Fin 2 → KeySwitchKey 4 17 2 :=
  fun i => collectiveAutKeyShare 3 2 5 (by decide) witAVec4 (witS4 i) (witEVec4 i)
private def witH04 : KeySwitchKey 4 17 2 :=
  sumKeySwitchKeys fun i =>
    rkgRound1Share 3 2 witPK4 (witS4 i) (witEVec4 i) (witEVec4 i) (witEVec4 i)
private def witR2Shares4 : Fin 2 → KeySwitchKey 4 17 2 :=
  fun i => rkgRound2Share 3 witPK4 witH04 (witS4 i) (witEVec4 i) (witEVec4 i) (witEVec4 i)
private def witPCKSShares4Vec : Vector (Ciphertext 4 17) 2 :=
  #v[pcksShare 3 witPK4 witCt4 (witS4 0) (witE4 0) (witE4 0) (witE4 0),
     pcksShare 3 witPK4 witCt4 (witS4 1) (witE4 1) (witE4 1) (witE4 1)]
private def witESm4 : Fin 2 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, -1, 0, 2], Negacyclic.ofCoeffs ![-1, 1, 1, 0]]
private def witCKSShares4 : Fin 2 → Negacyclic (ZMod 17) 4 :=
  fun i => cksShare 3 witCt4 (witS4 i) (witS4' i) (witESm4 i)

-- Pinned concrete outputs (`n = 2, d = 4, q = 17, b = 2, ℓ = 2, η = 3, k = 5`) for all ten ops.
private example :
    collectivePKResidues 4 17 (polyResidues witA4.coeffs)
        (List.ofFn fun i => ctResidues (PublicKey.keyGenDet 3 (witS4 i) witA4 (witE4 i))) =
      ([3, 7, 11, 5], [11, 5, 15, 12]) ∧
    collectiveAutKeyShareResidues 4 17 3 2 5 (List.ofFn fun j => polyResidues (witAVec4 j).coeffs)
        (polyResidues (witS4 0).coeffs) (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      [([2, 4, 6, 8], [3, 3, 6, 10]), ([1, 3, 5, 7], [5, 15, 7, 0])] ∧
    collectiveAutKeyResidues 4 17 (List.ofFn fun j => polyResidues (witAVec4 j).coeffs)
        (kskFamilyResidues witAutShares4) =
      [([2, 4, 6, 8], [9, 2, 6, 13]), ([1, 3, 5, 7], [14, 4, 3, 11])] ∧
    sumKeySwitchKeysResidues 4 17 2 (kskFamilyResidues witR2Shares4) =
      [([5, 10, 3, 9], [8, 13, 14, 16]), ([7, 16, 15, 3], [11, 14, 13, 4])] ∧
    rkgRound1ShareResidues 4 17 3 2 (ctResidues witPK4) (polyResidues (witS4 0).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      [([4, 8, 8, 11], [10, 8, 13, 5]), ([6, 13, 15, 1], [11, 9, 12, 2])] ∧
    rkgRound2ShareResidues 4 17 3 (ctResidues witPK4) (kskResidues witH04)
        (polyResidues (witS4 0).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      [([4, 16, 16, 14], [4, 16, 0, 13]), ([5, 9, 8, 5], [5, 6, 0, 1])] ∧
    pcksShareResidues 4 17 3 (ctResidues witPK4) (ctResidues witCt4) (polyResidues (witS4 0).coeffs)
        (polyResidues (witE4 0).coeffs) (polyResidues (witE4 0).coeffs)
        (polyResidues (witE4 0).coeffs) =
      ([11, 3, 1, 8], [5, 13, 2, 4]) ∧
    pcksCombineResidues 4 17 (ctResidues witCt4)
        (List.ofFn fun i => ctResidues (witPCKSShares4Vec.get i)) =
      ([14, 7, 15, 13], [3, 4, 16, 11]) ∧
    cksShareResidues 4 17 3 (ctResidues witCt4) (polyResidues (witS4 0).coeffs)
        (polyResidues (witS4' 0).coeffs) (List.ofFn (witESm4 0).coeffs) =
      [9, 7, 5, 13] ∧
    cksCombineResidues 4 17 (ctResidues witCt4)
        (List.ofFn fun i => polyResidues (witCKSShares4 i).coeffs) =
      ([4, 9, 13, 2], [16, 15, 12, 10]) := by
  decide +kernel

-- Active agreement witnesses (`n = 2, d = 4, q = 17, b = 2, ℓ = 2, η = 3, k = 5`) linking all
-- ten native operations to their algebraic specifications.
private example :
    collectivePKResidues 4 17 (polyResidues witA4.coeffs)
        (List.ofFn fun i => ctResidues (PublicKey.keyGenDet 3 (witS4 i) witA4 (witE4 i))) =
      ctResidues witPK4 ∧
    collectiveAutKeyShareResidues 4 17 3 2 5 (List.ofFn fun j => polyResidues (witAVec4 j).coeffs)
        (polyResidues (witS4 0).coeffs) (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      kskResidues (witAutShares4 0) ∧
    collectiveAutKeyResidues 4 17 (List.ofFn fun j => polyResidues (witAVec4 j).coeffs)
        (kskFamilyResidues witAutShares4) =
      kskResidues (collectiveAutKey witAVec4 witAutShares4) ∧
    sumKeySwitchKeysResidues 4 17 2 (kskFamilyResidues witR2Shares4) =
      kskResidues (sumKeySwitchKeys witR2Shares4) ∧
    rkgRound1ShareResidues 4 17 3 2 (ctResidues witPK4) (polyResidues (witS4 0).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      kskResidues (rkgRound1Share 3 2 witPK4 (witS4 0) (witEVec4 0) (witEVec4 0) (witEVec4 0)) ∧
    rkgRound2ShareResidues 4 17 3 (ctResidues witPK4) (kskResidues witH04)
        (polyResidues (witS4 0).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs)
        (List.ofFn fun j => polyResidues (witEVec4 0 j).coeffs) =
      kskResidues (witR2Shares4 0) ∧
    pcksShareResidues 4 17 3 (ctResidues witPK4) (ctResidues witCt4) (polyResidues (witS4 0).coeffs)
        (polyResidues (witE4 0).coeffs) (polyResidues (witE4 0).coeffs)
        (polyResidues (witE4 0).coeffs) =
      ctResidues (witPCKSShares4Vec.get 0) ∧
    pcksCombineResidues 4 17 (ctResidues witCt4)
        (List.ofFn fun i => ctResidues (witPCKSShares4Vec.get i)) =
      ctResidues (pcksCombine witCt4 witPCKSShares4Vec.get) ∧
    cksShareResidues 4 17 3 (ctResidues witCt4) (polyResidues (witS4 0).coeffs)
        (polyResidues (witS4' 0).coeffs) (List.ofFn (witESm4 0).coeffs) =
      polyResidues (witCKSShares4 0).coeffs ∧
    cksCombineResidues 4 17 (ctResidues witCt4)
        (List.ofFn fun i => polyResidues (witCKSShares4 i).coeffs) =
      ctResidues (cksCombine witCt4 witCKSShares4) :=
  ⟨collectivePKResidues_eq (fun _ _ => by decide) _ _,
    collectiveAutKeyShareResidues_eq (fun _ _ => by decide) 3 2 5 (by decide) _ _ _,
    collectiveAutKeyResidues_eq (fun _ _ _ => by decide) _ _,
    sumKeySwitchKeysResidues_eq (fun _ _ _ => by decide) _,
    rkgRound1ShareResidues_eq (fun _ _ => by decide) 3 2 _ _ _ _ _,
    rkgRound2ShareResidues_eq (fun _ _ => by decide) 3 _ _ _ _ _ _,
    pcksShareResidues_eq (fun _ => by decide) 3 _ _ _ _ _ _,
    pcksCombineResidues_eq (fun _ _ => by decide) _ _,
    cksShareResidues_eq (fun _ => by decide) 3 _ _ _ _,
    cksCombineResidues_eq (fun _ _ => by decide) _ _⟩

-- Zero-corner boundaries: `d = 0, q = 0`, `ℓ = 0, q = 0`, `n = 0, q = 0`, and `n = 1, q = 0`
-- (with negative coefficient `-1` on `n = 1` verifying `(-1 : ZMod 0).val = 1`).
private example :
    collectivePKResidues 0 0 (polyResidues (0 : Negacyclic (ZMod 0) 0).coeffs)
        (List.ofFn fun i => ctResidues ((Fin.elim0 : Fin 0 → Ciphertext 0 0) i)) =
      ctResidues (collectivePK 0 (Fin.elim0 : Fin 0 → Ciphertext 0 0)) ∧
    collectivePKResidues 1 0
        (polyResidues (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn fun i => ctResidues
          ((![⟨0, Negacyclic.ofCoeffs ![-1]⟩] : Fin 1 → Ciphertext 1 0) i)) =
      ctResidues (collectivePK (Negacyclic.ofCoeffs ![-1])
        (![⟨0, Negacyclic.ofCoeffs ![-1]⟩] : Fin 1 → Ciphertext 1 0)) ∧
    collectiveAutKeyShareResidues 1 0 3 2 5 (List.ofFn (Fin.elim0 : Fin 0 → List ℕ))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn (Fin.elim0 : Fin 0 → List ℕ)) =
      kskResidues (collectiveAutKeyShare 3 2 5 (by decide) Fin.elim0
        (0 : Negacyclic (ZMod 0) 1) Fin.elim0) ∧
    collectiveAutKeyResidues 1 0 (List.ofFn fun _ : Fin 1 => polyResidues
          (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs)
        (kskFamilyResidues (fun _ : Fin 1 =>
          (⟨![⟨0, Negacyclic.ofCoeffs ![-1]⟩]⟩ : KeySwitchKey 1 0 1))) =
      kskResidues (collectiveAutKey
        ![Negacyclic.ofCoeffs ![-1]]
        (![⟨![⟨0, Negacyclic.ofCoeffs ![-1]⟩]⟩] : Fin 1 → KeySwitchKey 1 0 1)) ∧
    sumKeySwitchKeysResidues 1 0 1
        (kskFamilyResidues (fun _ : Fin 1 =>
          (⟨![⟨Negacyclic.ofCoeffs ![-1], Negacyclic.ofCoeffs ![-1]⟩]⟩ : KeySwitchKey 1 0 1))) =
      kskResidues (sumKeySwitchKeys
        (![⟨![⟨Negacyclic.ofCoeffs ![-1], Negacyclic.ofCoeffs ![-1]⟩]⟩] :
          Fin 1 → KeySwitchKey 1 0 1)) ∧
    rkgRound1ShareResidues 1 0 3 2 (ctResidues (⟨0, 0⟩ : Ciphertext 1 0))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) [] [] [] =
      kskResidues (rkgRound1Share 3 2 (⟨0, 0⟩ : Ciphertext 1 0) 0
        Fin.elim0 Fin.elim0 Fin.elim0) ∧
    rkgRound2ShareResidues 1 0 3 (ctResidues (⟨0, 0⟩ : Ciphertext 1 0))
        (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 1 0 0))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) [] [] [] =
      kskResidues (rkgRound2Share 3 (⟨0, 0⟩ : Ciphertext 1 0) ⟨Fin.elim0⟩ 0
        Fin.elim0 Fin.elim0 Fin.elim0) ∧
    pcksShareResidues 0 0 3 (ctResidues (⟨0, 0⟩ : Ciphertext 0 0))
        (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) [] [] [] [] =
      ctResidues (pcksShare 3 (⟨0, 0⟩ : Ciphertext 0 0) ⟨0, 0⟩ 0 0 0 0) ∧
    pcksCombineResidues 1 0 (ctResidues (⟨0, Negacyclic.ofCoeffs ![-1]⟩ : Ciphertext 1 0)) [] =
      ctResidues (pcksCombine (⟨0, Negacyclic.ofCoeffs ![-1]⟩ : Ciphertext 1 0) Fin.elim0) ∧
    cksShareResidues 0 0 3 (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) [] [] [] =
      polyResidues (cksShare 3 (⟨0, 0⟩ : Ciphertext 0 0) 0 0 0).coeffs ∧
    cksCombineResidues 1 0 (ctResidues (⟨Negacyclic.ofCoeffs ![-1], 0⟩ : Ciphertext 1 0)) [] =
      ctResidues (cksCombine (⟨Negacyclic.ofCoeffs ![-1], 0⟩ : Ciphertext 1 0) Fin.elim0) :=
  ⟨collectivePKResidues_eq (fun h _ => absurd rfl h) _ _,
    collectivePKResidues_eq (fun _ h => absurd h (by decide)) _ _,
    collectiveAutKeyShareResidues_eq (fun _ h => absurd rfl h) 3 2 5 (by decide) _ _ _,
    collectiveAutKeyResidues_eq (fun _ _ h => absurd h (by decide)) _ _,
    sumKeySwitchKeysResidues_eq (fun _ _ h => absurd h (by decide)) _,
    rkgRound1ShareResidues_eq (fun _ h => absurd rfl h) 3 2 _ _ _ _ _,
    rkgRound2ShareResidues_eq (fun _ h => absurd rfl h) 3 _ _ _ _ _ _,
    pcksShareResidues_eq (fun h => absurd rfl h) 3 _ _ _ _ _ _,
    pcksCombineResidues_eq (fun _ h => absurd rfl h) _ _,
    cksShareResidues_eq (fun h => absurd rfl h) 3 _ _ _ _,
    cksCombineResidues_eq (fun _ h => absurd rfl h) _ _⟩

-- Guard separations at `q = 0` for all ten `*_eq` theorems.
private example :
    collectivePKResidues 1 0 (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn fun i => ctResidues
          ((![⟨0, Negacyclic.ofCoeffs ![1]⟩, ⟨0, Negacyclic.ofCoeffs ![-1]⟩] :
            Fin 2 → Ciphertext 1 0) i)) ≠
      ctResidues (collectivePK 0
        (![⟨0, Negacyclic.ofCoeffs ![1]⟩, ⟨0, Negacyclic.ofCoeffs ![-1]⟩] :
          Fin 2 → Ciphertext 1 0)) ∧
    collectiveAutKeyShareResidues 1 0 1 0 1
        [polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs]
        (polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs)
        [polyResidues (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs] ≠
      kskResidues (collectiveAutKeyShare 1 0 1 odd_one
        (![Negacyclic.ofCoeffs ![1]] : Fin 1 → Negacyclic (ZMod 0) 1)
        (Negacyclic.ofCoeffs ![1]) ![Negacyclic.ofCoeffs ![-1]]) ∧
    collectiveAutKeyResidues 1 0
        [polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs]
        (kskFamilyResidues
          (![⟨![⟨0, Negacyclic.ofCoeffs ![1]⟩]⟩, ⟨![⟨0, Negacyclic.ofCoeffs ![-1]⟩]⟩] :
            Fin 2 → KeySwitchKey 1 0 1)) ≠
      kskResidues (collectiveAutKey ![0]
        (![⟨![⟨0, Negacyclic.ofCoeffs ![1]⟩]⟩, ⟨![⟨0, Negacyclic.ofCoeffs ![-1]⟩]⟩] :
          Fin 2 → KeySwitchKey 1 0 1)) ∧
    sumKeySwitchKeysResidues 1 0 1
        (kskFamilyResidues
          (![⟨![⟨Negacyclic.ofCoeffs ![1], 0⟩]⟩, ⟨![⟨Negacyclic.ofCoeffs ![-1], 0⟩]⟩] :
            Fin 2 → KeySwitchKey 1 0 1)) ≠
      kskResidues (sumKeySwitchKeys
        (![⟨![⟨Negacyclic.ofCoeffs ![1], 0⟩]⟩, ⟨![⟨Negacyclic.ofCoeffs ![-1], 0⟩]⟩] :
          Fin 2 → KeySwitchKey 1 0 1)) ∧
    rkgRound1ShareResidues 1 0 1 0
        (ctResidues (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        [polyResidues (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs]
        [polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs]
        [polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs] ≠
      kskResidues (rkgRound1Share 1 0 (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0) 0
        ![Negacyclic.ofCoeffs ![-1]] ![Negacyclic.ofCoeffs ![1]] ![0]) ∧
    rkgRound2ShareResidues 1 0 1
        (ctResidues (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0))
        (kskResidues (⟨![⟨0, 0⟩]⟩ : KeySwitchKey 1 0 1))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        [polyResidues (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs]
        [polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs]
        [polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs] ≠
      kskResidues (rkgRound2Share 1 (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0) ⟨![⟨0, 0⟩]⟩ 0
        ![Negacyclic.ofCoeffs ![-1]] ![Negacyclic.ofCoeffs ![1]] ![0]) ∧
    pcksShareResidues 1 0 1
        (ctResidues (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0))
        (ctResidues (⟨0, 0⟩ : Ciphertext 1 0))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        (polyResidues (Negacyclic.ofCoeffs ![-1] : Negacyclic (ZMod 0) 1).coeffs)
        (polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs)
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) ≠
      ctResidues (pcksShare 1 (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0) ⟨0, 0⟩ 0
        (Negacyclic.ofCoeffs ![-1]) (Negacyclic.ofCoeffs ![1]) 0) ∧
    pcksCombineResidues 1 0 (ctResidues (⟨0, Negacyclic.ofCoeffs ![1]⟩ : Ciphertext 1 0))
        [ctResidues (⟨0, Negacyclic.ofCoeffs ![-1]⟩ : Ciphertext 1 0)] ≠
      ctResidues (pcksCombine (⟨0, Negacyclic.ofCoeffs ![1]⟩ : Ciphertext 1 0)
        (![⟨0, Negacyclic.ofCoeffs ![-1]⟩] : Fin 1 → Ciphertext 1 0)) ∧
    cksShareResidues 1 0 0 (ctResidues (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0))
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
        (polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn (0 : Negacyclic ℤ 1).coeffs) ≠
      polyResidues (cksShare 0 (⟨Negacyclic.ofCoeffs ![1], 0⟩ : Ciphertext 1 0) 0
        (Negacyclic.ofCoeffs ![1]) 0).coeffs ∧
    cksCombineResidues 1 0 (ctResidues (⟨0, 0⟩ : Ciphertext 1 0))
        [polyResidues (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 0) 1).coeffs] ≠
      ctResidues (cksCombine ⟨0, 0⟩
        (![Negacyclic.ofCoeffs ![1]] : Fin 1 → Negacyclic (ZMod 0) 1)) := by
  decide

/-! ### 5. Bundled Collective Public-Key and RKG Key Builder -/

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

end Cslib.Crypto.RLWE.ThresholdFHE
