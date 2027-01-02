/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for 1-Round Threshold BFV and BGV Decryption

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the 1-round threshold
BFV and BGV partial decryption, combination, final decryption, and mod-`Q` collective refresh
operations in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean`, reusing
`BFV.bfvDecryptResidues`, `BGV.bgvDecryptResidues`, `foldl_addResidues_eq`, `intResidues_castPoly`,
`computableInPolyTime_foldl_addResidues`, `negacyclicMulResidues`, `addResidues`, `subResidues`,
`padResidues`, and `encCtResidues` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012]):

1. **Scaled partial decryption (`partialScaledResidues`, `additivePartialsZip`)**: realizes
   `partialScaled` directly (with 1-line agreement corollaries for `bfvPartial` at `scale = 1` and
   `bgvPartial` at `scale = t`; no redundant wrapper definitions), plus `additivePartialsZip` to
   zip party shares with smudging noise lists padded with `[]`. Agrees under
   `d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q` (`d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q` for
   `additivePartialsZip`, `d ≠ 0 → 0 < q` for `bfvPartial`, and `d ≠ 0 → (1 < d ∨ t ≠ 0) → 0 < q`
   for `bgvPartial`).
2. **Share combination (`combineResidues`)**: folds `addResidues q` across participating partial
   shares and subtracts from `padResidues d q ct.2`. Agrees over `Finset.univ` under
   `d ≠ 0 → k ≠ 0 → 0 < q` (including `k = 0` and `d = 0` at `q = 0`).
3. **Threshold decryption (`bfvDecryptResidues`, `bgvDecryptResidues`)**: delegates directly to
   `BFV.bfvDecryptResidues` and `BGV.bgvDecryptResidues` on `⟨0, combine ...⟩`.
   `bfvDecryptResidues_eq` is unconditional (including `q = 0`, `t = 0`, `t = 1`, `d = 0`, and
   `k = 0`); `bgvDecryptResidues_eq` holds under `d ≠ 0 → t ≠ 1 → (k ≠ 0 ∨ 2 < t) → 0 < q`.
4. **Collective refresh share components (`refreshShare1Residues`, `bfvRefreshShare1Residues`)**:
   realizes the mod-`Q` 1-round refresh shares `refreshShare1` and `bfvRefreshShare1`, agreeing
   under `d ≠ 0 → 0 < Q` (unconditional in `η` and `t`, including `t = 0` and `t = 1`).

## Scope

Reuses `encCtResidues`, `encPolyVecResidues`, `encIntPolyList`, `encList encNat`, and
`encList encIntBin` directly (no new encoding abbreviations). Only the ring degree `d` is encoded
in unary `encUnary`; moduli `t`, `q`, `Q`, scales `scale`, `η`, polynomials, keys, shares, and
ciphertexts use binary encodings. All definitions are computable. Noise bounds, smudging, replicated
access-structure sharing, and security reductions belong to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean` and separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.partialScaledResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additivePartialsZip`: native scaled partial decryption share
  and partywise additive share zipping.
* `Cslib.Crypto.RLWE.ThresholdFHE.combineResidues`: native partial share combiner.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvDecryptResidues`: native threshold BFV and BGV decryption.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare1Residues`: native mod-`Q` collective refresh
  share components.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.partialScaledResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.partialScaledResidues_bfvPartial_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.partialScaledResidues_bgvPartial_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additivePartialsZip_eq`: agreement under
  `d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q`, `d ≠ 0 → 0 < q`, `d ≠ 0 → (1 < d ∨ t ≠ 0) → 0 < q`, and
  `d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.combineResidues_eq`: agreement over `Finset.univ` under
  `d ≠ 0 → k ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvDecryptResidues_eq`: unconditional BFV agreement and BGV
  agreement under `d ≠ 0 → t ≠ 1 → (k ≠ 0 ∨ 2 < t) → 0 < q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare1Residues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare1Residues_eq`: agreement under `d ≠ 0 → 0 < Q`
  (unconditional in `η` and `t`).
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_partialScaledResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_additivePartialsZip`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_combineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_bfvDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_bgvDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_refreshShare1Residues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_bfvRefreshShare1Residues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvDeltaMap_eq`: maps `u mod t` by `M / t` to
  `((BFV.delta M t : ℤ) • BFV.plainLift u).coeffs`.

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

/-! ### 1. Native Threshold Decryption and Collective Refresh Operations -/

/-- Native residue-list realization of `partialScaled`, computing
`ct.mask * s_i + castPoly (scale • e_sm)` modulo `q` (right-padding a short `e_sm` with zeros to
length `d`). -/
@[expose] def partialScaledResidues (d q : ℕ) (scale : ℤ) (ct : List ℕ × List ℕ)
    (s_i : List ℕ) (e_sm : List ℤ) : List ℕ :=
  let prod := negacyclicMulResidues d q (padResidues d q ct.1) (padResidues d q s_i)
  let noise := e_sm.map (fun c => (scale * c % (q : ℤ)).toNat) ++
    List.replicate (d - e_sm.length) 0
  addResidues q prod noise

/-- Linear residue-list realization of partywise additive `partialScaled`, zipping `shares` with
`eSm` padded with `[]` to `shares.length`. -/
@[expose] def additivePartialsZip (d q : ℕ) (scale : ℤ) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List (List ℕ) :=
  let ePad := eSm ++ List.replicate (shares.length - eSm.length) []
  (shares.zip ePad).map fun p => partialScaledResidues d q scale ct p.1 p.2

/-- Native residue-list realization of `combine` over an explicit list of participating partial
shares, computing `ct.body - ∑ partials` modulo `q`. -/
@[expose] def combineResidues (d q : ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  subResidues q (padResidues d q ct.2)
    (partials.foldl (addResidues q) (List.replicate d 0))

/-- Native residue-list realization of `ThresholdFHE.bfvDecrypt`, delegating directly to
`BFV.bfvDecryptResidues` on `⟨0, combineResidues d q ct partials⟩`. -/
@[expose] def bfvDecryptResidues (d t q : ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  BFV.bfvDecryptResidues d t q (List.replicate d 0)
    (List.replicate d 0, combineResidues d q ct partials)

/-- Native residue-list realization of `ThresholdFHE.bgvDecrypt`, delegating directly to
`BGV.bgvDecryptResidues` on `⟨0, combineResidues d q ct partials⟩`. -/
@[expose] def bgvDecryptResidues (d t q : ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  BGV.bgvDecryptResidues d t q (List.replicate d 0)
    (List.replicate d 0, combineResidues d q ct partials)

/-- Native residue-list realization of `refreshShare1`, computing
`a' * s'_i - castPoly u_i + castPoly (η • e₁_i)` modulo `Q` (right-padding short `u_i` or `e₁_i`
with zeros to length `d`). -/
@[expose] def refreshShare1Residues (d Q η : ℕ) (a' s'_i : List ℕ)
    (u_i e₁_i : List ℤ) : List ℕ :=
  let prod := negacyclicMulResidues d Q (padResidues d Q a') (padResidues d Q s'_i)
  let uRes := u_i.map (fun c => (c % (Q : ℤ)).toNat) ++ List.replicate (d - u_i.length) 0
  let eRes := e₁_i.map (fun c => ((η : ℤ) * c % (Q : ℤ)).toNat) ++
    List.replicate (d - e₁_i.length) 0
  addResidues Q (subResidues Q prod uRes) eRes

/-- Native residue-list realization of `bfvRefreshShare1`, reducing `u_i` modulo `t`, scaling by
`Q / t`, and delegating to `refreshShare1Residues d Q 1`. -/
@[expose] def bfvRefreshShare1Residues (d t Q : ℕ) (a' s'_i u_i : List ℕ)
    (e₁_i : List ℤ) : List ℕ :=
  let delta := Q / t
  refreshShare1Residues d Q 1 a' s'_i
    (u_i.map fun r => (delta : ℤ) * ((r % t : ℕ) : ℤ)) e₁_i

/-! ### 2. Exact Semantic Equivalences -/

/-- `partialScaledResidues` agrees with `partialScaled` on canonical residue lists whenever
`d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q` (at `d = 0`, or at `d = 1` with `scale = 0`, both sides
agree even when `q = 0`). -/
theorem partialScaledResidues_eq {d q : ℕ} (scale : ℤ)
    (hq : d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    partialScaledResidues d q scale (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn e_sm.coeffs) =
      polyResidues (partialScaled scale ct s_i e_sm).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [partialScaledResidues, polyResidues, addResidues]
  · by_cases h1 : d = 1 ∧ q = 0 ∧ scale = 0
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      have ha : (padResidues 1 0 (ctResidues ct).1) = [(ct.mask.coeffs 0).val] := by
        simp [padResidues, ctResidues, polyResidues]
      have hb : (padResidues 1 0 (polyResidues s_i.coeffs)) = [(s_i.coeffs 0).val] := by
        simp [padResidues, polyResidues]
      have hmul_val :
          negacyclicMulResidues 1 0 [(ct.mask.coeffs 0).val] [(s_i.coeffs 0).val] =
            [(ct.mask.coeffs 0).val * (s_i.coeffs 0).val] := by
        refine List.ext_getElem (by simp [negacyclicMulResidues]) fun i hi _ => ?_
        have hi0 : i = 0 := by simpa [negacyclicMulResidues] using hi
        subst hi0
        simp only [negacyclicMulResidues, List.getElem_map, List.getElem_range, List.take_succ_cons,
          List.take_zero, List.map_cons, List.map_nil, Nat.cast_zero, Int.emod_zero]
        rw [getD_mulZJet_of_lt (by decide : 0 < 2 * 1),
          getD_mulZJet_of_lt (by decide : 1 + 0 < 2 * 1)]
        simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_ofCoeffList,
          ← Int.natCast_mul, -Nat.cast_mul]
      simp only [partialScaledResidues, ha, hb, hmul_val, List.length_ofFn, Nat.sub_self,
        List.replicate_zero, List.append_nil, zero_mul, List.map_ofFn, partialScaled, zero_smul,
        map_zero, add_zero]
      simp only [addResidues, polyResidues, Negacyclic.coeffs_mul, List.ofFn_succ, List.ofFn_zero,
        Fin.isValue, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        Nat.cast_zero, Int.emod_zero, Int.toNat_zero, List.cons.injEq, and_true,
        Function.comp_apply, add_zero, Nat.mod_zero]
      simp only [negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, Fin.val_zero, Matrix.of_apply, show (0 : ℕ) ≤ 0 from le_rfl, tsub_self]
      exact (Int.natAbs_mul (ct.mask.coeffs 0) (s_i.coeffs 0)).symm
    · have hpos : 0 < q := by
        by_cases hcond : 1 < d ∨ scale ≠ 0
        · exact hq hd hcond
        · push Not at hcond
          have hd1 : d = 1 := by omega
          exact Nat.pos_of_ne_zero fun hq0 => h1 ⟨hd1, hq0, hcond.2⟩
      have : NeZero q := ⟨hpos.ne'⟩
      have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s_i.coeffs)
          = polyResidues (ct.mask * s_i).coeffs := by
        simpa only [polyResidues, Negacyclic.coeffs_mul] using
          negacyclicMulResidues_ofFn hpos ct.mask.coeffs s_i.coeffs
      have he : (List.ofFn e_sm.coeffs).map (fun c => (scale * c % (q : ℤ)).toNat) =
          polyResidues (castPoly (q := q) (scale • e_sm)).coeffs := by
        simpa only [List.map_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
          Function.comp_def] using intResidues_castPoly (fun _ => hpos) (scale • e_sm)
      dsimp only [partialScaledResidues, ctResidues, partialScaled]
      simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
        Negacyclic.ofCoeffs_coeffs, List.length_ofFn, Nat.sub_self, List.replicate_zero,
        List.append_nil]
      rw [hmul, he, addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `partialScaledResidues` at `scale = 1` agrees with `bfvPartial` whenever `d ≠ 0 → 0 < q`. -/
theorem partialScaledResidues_bfvPartial_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    partialScaledResidues d q 1 (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn e_sm.coeffs) =
      polyResidues (bfvPartial ct s_i e_sm).coeffs := by
  simpa only [bfvPartial, partialScaled, one_smul] using
    partialScaledResidues_eq 1 (fun hd _ => hq hd) ct s_i e_sm

/-- `partialScaledResidues` at `scale = t` agrees with `bgvPartial t` whenever
`d ≠ 0 → (1 < d ∨ t ≠ 0) → 0 < q`. -/
theorem partialScaledResidues_bgvPartial_eq {d q : ℕ} (t : ℕ)
    (hq : d ≠ 0 → (1 < d ∨ t ≠ 0) → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    partialScaledResidues d q (t : ℤ) (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn e_sm.coeffs) =
      polyResidues (bgvPartial t ct s_i e_sm).coeffs :=
  partialScaledResidues_eq (t : ℤ)
    (fun hd hc => hq hd (hc.imp id fun hne => by exact_mod_cast hne)) ct s_i e_sm

/-- `additivePartialsZip` agrees with partywise `partialScaled` on canonical residue lists
whenever `d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q`. -/
theorem additivePartialsZip_eq {d q n : ℕ} (scale : ℤ)
    (hq : d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q) (ct : Ciphertext d q)
    (shares : Fin n → Negacyclic (ZMod q) d) (eSm : Fin n → Negacyclic ℤ d) :
    additivePartialsZip d q scale (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn fun i => polyResidues (partialScaled scale ct (shares i) (eSm i)).coeffs := by
  dsimp only [additivePartialsZip]
  simp only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  exact partialScaledResidues_eq scale (fun hd h => hq hd (by omega) h) ct
    (shares ⟨i, hin⟩) (eSm ⟨i, hin⟩)

/-- `combineResidues` agrees with `combine Finset.univ` on canonical residue lists whenever
`d ≠ 0 → k ≠ 0 → 0 < q` (at `d = 0` or `k = 0`, both sides agree even when `q = 0`). -/
theorem combineResidues_eq {d q k : ℕ} (hq : d ≠ 0 → k ≠ 0 → 0 < q) (ct : Ciphertext d q)
    (partials : Fin k → Negacyclic (ZMod q) d) :
    combineResidues d q (ctResidues ct) (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (combine Finset.univ ct partials).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [combineResidues, polyResidues, subResidues, padResidues]
  · by_cases hk : k = 0
    · subst hk
      refine List.ext_getElem
        (by simp [combineResidues, subResidues, padResidues, polyResidues]) fun i hi _ => ?_
      have hid : i < d := by simpa [combineResidues, subResidues, padResidues] using hi
      simp only [combineResidues, ctResidues, combine, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, List.ofFn_zero, List.foldl_nil, subResidues, padResidues, polyResidues,
        List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_replicate,
        List.getElem_ofFn, List.getD_ofFn_of_lt _ hid 0, Nat.cast_zero, sub_zero]
      cases q with
      | zero => simp
      | succ q' =>
        have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
        rw [Nat.mod_eq_of_lt (ZMod.val_lt _),
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ZMod.val_lt _),
          Int.toNat_natCast]
    · have : NeZero q := ⟨(hq hd hk).ne'⟩
      have hfold : (List.ofFn fun i => polyResidues (partials i).coeffs).foldl
            (addResidues q) (List.replicate d 0) =
          polyResidues (∑ i : Fin k, partials i).coeffs := by
        have h := foldl_addResidues_eq (List.ofFn partials) (fun _ _ => hq hd hk) 0
        rw [show polyResidues (0 : Negacyclic (ZMod q) d).coeffs = List.replicate d 0 from
          polyResidues_zero] at h
        simpa only [List.map_ofFn, Function.comp_def, zero_add, List.sum_ofFn] using h
      dsimp only [combineResidues, ctResidues, combine]
      simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
        Negacyclic.ofCoeffs_coeffs]
      rw [hfold, subResidues_polyResidues, ← Negacyclic.coeffs_sub]

/-- Unconditional agreement between `ThresholdFHE.bfvDecryptResidues` and
`ThresholdFHE.bfvDecrypt` over `Finset.univ` (including `q = 0`, `t = 0`, `t = 1`, `d = 0`, and
`k = 0`). -/
theorem bfvDecryptResidues_eq {d t q k : ℕ} (ct : Ciphertext d q)
    (partials : Fin k → Negacyclic (ZMod q) d) :
    bfvDecryptResidues d t q (ctResidues ct) (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (bfvDecrypt t Finset.univ ct partials).coeffs := by
  cases q with
  | zero =>
    refine List.ext_getElem
      (by simp [bfvDecryptResidues, BFV.bfvDecryptResidues, combineResidues, subResidues,
        padResidues, polyResidues]) fun _ _ _ => ?_
    simp [bfvDecryptResidues, BFV.bfvDecryptResidues, bfvDecrypt, BFV.decrypt,
      ZMod.modulusSwitchResidue, ZMod.modulusSwitch, polyResidues]
  | succ q' =>
    have hpos : 0 < q' + 1 := Nat.succ_pos q'
    rw [bfvDecryptResidues, combineResidues_eq (fun _ _ => hpos),
      show (List.replicate d 0, polyResidues (combine Finset.univ ct partials).coeffs) =
        ctResidues (⟨0, combine Finset.univ ct partials⟩ : Ciphertext d (q' + 1)) from
        Prod.ext polyResidues_zero.symm rfl,
      show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod (q' + 1)) d).coeffs from
        polyResidues_zero.symm]
    exact BFV.bfvDecryptResidues_eq 0 ⟨0, combine Finset.univ ct partials⟩

/-- `ThresholdFHE.bgvDecryptResidues` agrees with `ThresholdFHE.bgvDecrypt` over `Finset.univ`
whenever `d ≠ 0 → t ≠ 1 → (k ≠ 0 ∨ 2 < t) → 0 < q` (holding unconditionally when `d = 0`,
`t = 1`, or `q = 0` with `k = 0` and `t ∈ {0, 2}`). -/
theorem bgvDecryptResidues_eq {d t q k : ℕ} (hq : d ≠ 0 → t ≠ 1 → (k ≠ 0 ∨ 2 < t) → 0 < q)
    (ct : Ciphertext d q) (partials : Fin k → Negacyclic (ZMod q) d) :
    bgvDecryptResidues d t q (ctResidues ct) (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (bgvDecrypt t Finset.univ ct partials).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvDecryptResidues, BGV.bgvDecryptResidues, combineResidues, subResidues, padResidues,
      polyResidues]
  · by_cases ht : t = 1
    · subst ht
      refine List.ext_getElem
        (by simp [bgvDecryptResidues, BGV.bgvDecryptResidues, combineResidues, subResidues,
          padResidues, polyResidues]) fun _ _ _ => ?_
      simp [bgvDecryptResidues, BGV.bgvDecryptResidues, polyResidues,
        Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases hq0 : q = 0 ∧ k = 0 ∧ (t = 0 ∨ t = 2)
      · rcases hq0 with ⟨rfl, rfl, rfl | rfl⟩ <;>
        · have hpad0 := padResidues_eq_replicate_zero d 0 (List.replicate d 0)
            fun _ hx => List.eq_of_mem_replicate hx
          have hpad_b : padResidues d 0 (polyResidues ct.body.coeffs) =
              polyResidues ct.body.coeffs :=
            List.ext_getElem (by simp [padResidues, polyResidues]) fun j hj _ => by
              have hjd : j < d := by simpa [padResidues] using hj
              simp only [padResidues, polyResidues, List.getElem_map, List.getElem_range,
                List.getElem_ofFn, Nat.mod_zero, List.getD_ofFn_of_lt _ hjd 0]
          have hsub := subResidues_polyResidues_replicate_zero ct.body.coeffs
          dsimp only [bgvDecryptResidues, BGV.bgvDecryptResidues, combineResidues, ctResidues]
          rw [hpad0,
            negacyclicMulResidues_zero_of_or d 0 _ _
              (Or.inl fun _ hx => List.eq_of_mem_replicate hx),
            List.ofFn_zero, List.foldl_nil, hpad_b, hsub, hpad_b, hsub]
          refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
          have hid : i < d := by simpa [polyResidues] using hi
          simp only [bgvDecrypt, BGV.decrypt, combine, Finset.univ_eq_empty, Finset.sum_empty,
            sub_zero, Ciphertext.phase, mul_zero, polyResidues, List.getElem_map,
            List.getElem_ofFn, ↓reduceIte, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
            coeffs_centerLiftPoly]
          rw [show ∀ r, valMinAbsResidue 0 r = (r : ℤ) from fun _ => rfl]
          first
          | rfl
          | (let z : ℤ := ct.body.coeffs ⟨i, hid⟩
             have h2 : ((z.natAbs : ℤ) % 2).toNat = (z % 2).toNat := by omega
             rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
             change ((z.natAbs : ℤ) % (2 : ℤ)).toNat = (z : ZMod 2).val
             have hv : ((z : ZMod 2).val : ℤ) = z % (2 : ℤ) := ZMod.val_intCast z
             rw [← hv, Int.toNat_natCast] at h2
             exact h2)
      · have hpos : 0 < q := by
          by_cases hcond : k ≠ 0 ∨ 2 < t
          · exact hq hd ht hcond
          · push Not at hcond
            exact Nat.pos_of_ne_zero fun hqz => hq0 ⟨hqz, hcond.1, by omega⟩
        have : NeZero q := ⟨hpos.ne'⟩
        rw [bgvDecryptResidues, combineResidues_eq (fun _ _ => hpos),
          show (List.replicate d 0, polyResidues (combine Finset.univ ct partials).coeffs) =
            ctResidues (⟨0, combine Finset.univ ct partials⟩ : Ciphertext d q) from
            Prod.ext polyResidues_zero.symm rfl,
          show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs from
            polyResidues_zero.symm]
        exact BGV.bgvDecryptResidues_eq 0 ⟨0, combine Finset.univ ct partials⟩

/-- `refreshShare1Residues` agrees with `refreshShare1` on canonical residue lists whenever
`d ≠ 0 → 0 < Q` (at `d = 0`, both sides equal `[]` even when `Q = 0`). -/
theorem refreshShare1Residues_eq {d Q : ℕ} (hQ : d ≠ 0 → 0 < Q) (η : ℕ)
    (a' s'_i : Negacyclic (ZMod Q) d) (u_i e₁_i : Negacyclic ℤ d) :
    refreshShare1Residues d Q η (polyResidues a'.coeffs) (polyResidues s'_i.coeffs)
        (List.ofFn u_i.coeffs) (List.ofFn e₁_i.coeffs) =
      polyResidues (refreshShare1 η a' s'_i u_i e₁_i).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [refreshShare1Residues, polyResidues, addResidues, subResidues]
  · have : NeZero Q := ⟨(hQ hd).ne'⟩
    have hmul : negacyclicMulResidues d Q (polyResidues a'.coeffs) (polyResidues s'_i.coeffs) =
        polyResidues (a' * s'_i).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (hQ hd) a'.coeffs s'_i.coeffs
    have hu : (List.ofFn u_i.coeffs).map (fun c => (c % (Q : ℤ)).toNat) =
        polyResidues (castPoly (q := Q) u_i).coeffs := intResidues_castPoly hQ u_i
    have he : (List.ofFn e₁_i.coeffs).map (fun c => ((η : ℤ) * c % (Q : ℤ)).toNat) =
        polyResidues (castPoly (q := Q) ((η : ℤ) • e₁_i)).coeffs := by
      simpa only [List.map_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
        Function.comp_def] using intResidues_castPoly hQ ((η : ℤ) • e₁_i)
    dsimp only [refreshShare1Residues, refreshShare1]
    simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      Negacyclic.ofCoeffs_coeffs, List.length_ofFn, Nat.sub_self, List.replicate_zero,
      List.append_nil]
    rw [hmul, hu, he, subResidues_polyResidues, ← Negacyclic.coeffs_sub,
      addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- Mapping canonical mod-`t` residues `r` to `((M / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)` produces
`List.ofFn ((BFV.delta M t : ℤ) • BFV.plainLift u).coeffs` for all `d, t, M : ℕ`. -/
theorem bfvDeltaMap_eq {d t M : ℕ} (u : Negacyclic (ZMod t) d) :
    (polyResidues u.coeffs).map (fun r => ((M / t : ℕ) : ℤ) * ((r % t : ℕ) : ℤ)) =
      List.ofFn ((BFV.delta M t : ℤ) • BFV.plainLift u).coeffs := by
  refine List.ext_getElem (by simp [polyResidues]) fun i _ _ => ?_
  simp only [List.getElem_map, polyResidues, List.getElem_ofFn, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift, BFV.delta]
  cases t with
  | zero => simp
  | succ t' =>
    have : NeZero (t' + 1) := ⟨Nat.succ_ne_zero t'⟩
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `bfvRefreshShare1Residues` agrees with `bfvRefreshShare1` on canonical residue lists whenever
`d ≠ 0 → 0 < Q` (unconditional in `t`, including `t = 0` and `t = 1`). -/
theorem bfvRefreshShare1Residues_eq {d t Q : ℕ} (hQ : d ≠ 0 → 0 < Q)
    (a' s'_i : Negacyclic (ZMod Q) d) (u_i : Negacyclic (ZMod t) d) (e₁_i : Negacyclic ℤ d) :
    bfvRefreshShare1Residues d t Q (polyResidues a'.coeffs) (polyResidues s'_i.coeffs)
        (polyResidues u_i.coeffs) (List.ofFn e₁_i.coeffs) =
      polyResidues (bfvRefreshShare1 t a' s'_i u_i e₁_i).coeffs := by
  dsimp only [bfvRefreshShare1Residues]
  rw [bfvRefreshShare1, bfvDeltaMap_eq]
  exact refreshShare1Residues_eq hQ 1 a' s'_i ((BFV.delta Q t : ℤ) • BFV.plainLift u_i) e₁_i

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `partialScaledResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `scale`, `ct`, `s_i`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_partialScaledResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {scale : α → ℤ} {ct : α → List ℕ × List ℕ}
    {s_i : α → List ℕ} {e_sm : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => partialScaledResidues (d x) (q x) (scale x) (ct x) (s_i x) (e_sm x))
      enc (encList encNat) := by
  unfold partialScaledResidues
  realize_ppt

/-- `additivePartialsZip` is computable in uniform polynomial time with unary `d` and binary `q`,
`scale`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_additivePartialsZip {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {scale : α → ℤ} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => additivePartialsZip (d x) (q x) (scale x) (ct x) (shares x) (eSm x))
      enc encPolyVecResidues := by
  unfold additivePartialsZip
  realize_ppt

/-- `combineResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_combineResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => combineResidues (d x) (q x) (ct x) (partials x))
      enc (encList encNat) := by
  have hsum := computableInPolyTime_foldl_addResidues hd hq hp
  unfold combineResidues
  realize_ppt

/-- `ThresholdFHE.bfvDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_bfvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => bfvDecryptResidues (d x) (t x) (q x) (ct x) (partials x))
      enc (encList encNat) := by
  have hcomb := computableInPolyTime_combineResidues hd hq hct hp
  unfold bfvDecryptResidues
  realize_ppt

/-- `ThresholdFHE.bgvDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_bgvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => bgvDecryptResidues (d x) (t x) (q x) (ct x) (partials x))
      enc (encList encNat) := by
  have hcomb := computableInPolyTime_combineResidues hd hq hct hp
  unfold bgvDecryptResidues
  realize_ppt

/-- `refreshShare1Residues` is computable in uniform polynomial time with unary `d` and binary `Q`,
`η`, `a'`, `s'_i`, `u_i`, and `e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_refreshShare1Residues {α : Type} {enc : α ↪ List Bool}
    {d Q η : α → ℕ} {a' s'_i : α → List ℕ} {u_i e₁_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hη : ComputableInPolyTime η enc encNat)
    (ha : ComputableInPolyTime a' enc (encList encNat))
    (hs : ComputableInPolyTime s'_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encIntBin))
    (he : ComputableInPolyTime e₁_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => refreshShare1Residues (d x) (Q x) (η x) (a' x) (s'_i x) (u_i x) (e₁_i x))
      enc (encList encNat) := by
  unfold refreshShare1Residues
  realize_ppt

/-- `bfvRefreshShare1Residues` is computable in uniform polynomial time with unary `d` and binary
`t`, `Q`, `a'`, `s'_i`, `u_i`, and `e₁_i`. -/
@[fun_prop]
theorem computableInPolyTime_bfvRefreshShare1Residues {α : Type} {enc : α ↪ List Bool}
    {d t Q : α → ℕ} {a' s'_i u_i : α → List ℕ} {e₁_i : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (ha : ComputableInPolyTime a' enc (encList encNat))
    (hs : ComputableInPolyTime s'_i enc (encList encNat))
    (hu : ComputableInPolyTime u_i enc (encList encNat))
    (he : ComputableInPolyTime e₁_i enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => bfvRefreshShare1Residues (d x) (t x) (Q x) (a' x) (s'_i x) (u_i x) (e₁_i x))
      enc (encList encNat) := by
  unfold bfvRefreshShare1Residues
  realize_ppt

/-! ### 4. Concrete Active, Boundary, and Separation Witnesses -/

-- Active 3-party witness (`d = 4`, `t = 5`, `q = 37`, `k = 3`, nonzero signed smudging noise and
-- refresh inputs) pinning exact outputs and agreement for all six operations.
private example :
    let p4 (a b c e : ℕ) : Negacyclic (ZMod 37) 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let z4 (a b c e : ℤ) : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let u4 (a b c e : ℕ) : Negacyclic (ZMod 5) 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let ct : Ciphertext 4 37 := ⟨p4 2 1 3 0, p4 15 22 7 31⟩
    let s : Fin 3 → Negacyclic (ZMod 37) 4 := ![p4 1 0 2 1, p4 3 1 0 2, p4 0 2 1 1]
    let eSm : Fin 3 → Negacyclic ℤ 4 := ![z4 1 (-1) 0 2, z4 0 1 (-1) 1, z4 (-1) 0 1 0]
    let bfvParts := fun i : Fin 3 => bfvPartial ct (s i) (eSm i)
    let bgvParts := fun i : Fin 3 => bgvPartial 5 ct (s i) (eSm i)
    let a' : Negacyclic (ZMod 37) 4 := p4 5 1 2 3
    let u := z4 2 (-1) 3 0
    let uT := u4 1 3 0 4
    let ctL : List ℕ × List ℕ := ([2, 1, 3, 0], [15, 22, 7, 31])
    let s0L := [1, 0, 2, 1]
    let e0L : List ℤ := [1, -1, 0, 2]
    let bfvPartsL := List.ofFn fun i : Fin 3 => polyResidues (bfvParts i).coeffs
    let bgvPartsL := List.ofFn fun i : Fin 3 => polyResidues (bgvParts i).coeffs
    let a'L := [5, 1, 2, 3]
    let uL : List ℤ := [2, -1, 3, 0]
    let uTL := [1, 3, 0, 4]
    partialScaledResidues 4 37 1 ctL s0L e0L = [33, 34, 7, 6] ∧
    partialScaledResidues 4 37 5 ctL s0L e0L = [0, 30, 7, 14] ∧
    combineResidues 4 37 ctL bfvPartsL = [20, 24, 23, 8] ∧
    bfvDecryptResidues 4 5 37 ctL bfvPartsL = [3, 3, 3, 1] ∧
    bgvDecryptResidues 4 5 37 ctL bgvPartsL = [3, 2, 1, 1] ∧
    refreshShare1Residues 4 37 5 a'L s0L uL e0L = [3, 26, 6, 20] ∧
    bfvRefreshShare1Residues 4 5 37 a'L s0L uTL e0L = [31, 8, 9, 21] ∧
    partialScaledResidues 4 37 1 ctL s0L e0L =
      polyResidues (bfvPartial ct (s 0) (eSm 0)).coeffs ∧
    partialScaledResidues 4 37 5 ctL s0L e0L =
      polyResidues (bgvPartial 5 ct (s 0) (eSm 0)).coeffs ∧
    combineResidues 4 37 ctL bfvPartsL =
      polyResidues (combine Finset.univ ct bfvParts).coeffs ∧
    bfvDecryptResidues 4 5 37 ctL bfvPartsL =
      polyResidues (bfvDecrypt 5 Finset.univ ct bfvParts).coeffs ∧
    bgvDecryptResidues 4 5 37 ctL bgvPartsL =
      polyResidues (bgvDecrypt 5 Finset.univ ct bgvParts).coeffs ∧
    refreshShare1Residues 4 37 5 a'L s0L uL e0L =
      polyResidues (refreshShare1 5 a' (s 0) u (eSm 0)).coeffs ∧
    bfvRefreshShare1Residues 4 5 37 a'L s0L uTL e0L =
      polyResidues (bfvRefreshShare1 5 a' (s 0) uT (eSm 0)).coeffs := by
  intro p4 z4 u4 ct s eSm bfvParts bgvParts a' u uT ctL s0L e0L bfvPartsL bgvPartsL a'L uL uTL
  have hct : ctResidues ct = ctL := by decide +kernel
  have hs0 : polyResidues (s 0).coeffs = s0L := by decide +kernel
  have he0 : List.ofFn (eSm 0).coeffs = e0L := by decide +kernel
  have ha' : polyResidues a'.coeffs = a'L := by decide +kernel
  have hu : List.ofFn u.coeffs = uL := by decide +kernel
  have huT : polyResidues uT.coeffs = uTL := by decide +kernel
  have hbfvP : bfvPartsL = [[33, 34, 7, 6], [4, 0, 9, 8], [32, 1, 5, 9]] := by decide +kernel
  have hbgvP : bgvPartsL = [[0, 30, 7, 14], [4, 4, 5, 12], [28, 1, 9, 9]] := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel,
    by
      rw [hbfvP]
      decide +kernel,
    by
      rw [hbfvP]
      decide +kernel,
    by
      rw [hbgvP]
      decide +kernel,
    by decide +kernel, by decide +kernel,
    by
      have h := partialScaledResidues_bfvPartial_eq (by decide) ct (s 0) (eSm 0)
      rw [hct, hs0, he0] at h
      exact h,
    by
      have h := partialScaledResidues_bgvPartial_eq 5 (by decide) ct (s 0) (eSm 0)
      rw [hct, hs0, he0] at h
      exact h,
    by
      have h := combineResidues_eq (by decide) ct bfvParts
      rw [hct] at h
      exact h,
    by
      have h := bfvDecryptResidues_eq (t := 5) ct bfvParts
      rw [hct] at h
      exact h,
    by
      have h := bgvDecryptResidues_eq (t := 5) (by decide) ct bgvParts
      rw [hct] at h
      exact h,
    by
      have h := refreshShare1Residues_eq (by decide) 5 a' (s 0) u (eSm 0)
      rw [ha', hs0, hu, he0] at h
      exact h,
    by
      have h := bfvRefreshShare1Residues_eq (by decide) a' (s 0) uT (eSm 0)
      rw [ha', hs0, huT, he0] at h
      exact h⟩

-- Boundary witnesses (`d = 0` at `q = 0`, `k = 0` combine/BFV at `q = 0`, `t = 1` BGV at `q = 0`,
-- `t = 0` BFV refresh at `Q = 37`) and concrete `≠` separations for every kept guard.
private example :
    let ct0 : Ciphertext 0 0 := ⟨0, 0⟩
    let ct1 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![1]⟩
    let ctZ : Ciphertext 1 0 := ⟨0, 0⟩
    let p1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
    let pZ : Fin 1 → Negacyclic (ZMod 0) 1 := ![p1]
    let zm1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![-1]
    let z1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let p37 : Negacyclic (ZMod 37) 1 := Negacyclic.ofCoeffs ![1]
    let u0 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![3]
    partialScaledResidues 0 0 1 ([], []) [] [] =
      polyResidues (partialScaled 1 ct0 0 0).coeffs ∧
    combineResidues 0 0 ([], []) [] = polyResidues (combine Finset.univ ct0 Fin.elim0).coeffs ∧
    combineResidues 1 0 ([1], [1]) [] = polyResidues (combine Finset.univ ct1 Fin.elim0).coeffs ∧
    bfvDecryptResidues 1 2 0 ([1], [1]) [] =
      polyResidues (bfvDecrypt 2 Finset.univ ct1 Fin.elim0).coeffs ∧
    bfvDecryptResidues 1 0 0 ([1], [1]) [] =
      polyResidues (bfvDecrypt 0 Finset.univ ct1 Fin.elim0).coeffs ∧
    bgvDecryptResidues 1 1 0 ([1], [1]) [] =
      polyResidues (bgvDecrypt 1 Finset.univ ct1 Fin.elim0).coeffs ∧
    refreshShare1Residues 0 0 0 [] [] [] [] =
      polyResidues (refreshShare1 0 (0 : Negacyclic (ZMod 0) 0) 0 0 0).coeffs ∧
    bfvRefreshShare1Residues 1 0 37 [1] [1] [3] [0] =
      polyResidues (bfvRefreshShare1 0 p37 p37 u0 0).coeffs ∧
    partialScaledResidues 1 0 1 ([0], [0]) [0] [-1] ≠
      polyResidues (partialScaled 1 ctZ 0 zm1).coeffs ∧
    combineResidues 1 0 ([0], [0]) [[1]] ≠
      polyResidues (combine Finset.univ ctZ pZ).coeffs ∧
    bgvDecryptResidues 1 2 0 ([0], [0]) [[1]] ≠
      polyResidues (bgvDecrypt 2 Finset.univ ctZ pZ).coeffs ∧
    bgvDecryptResidues 1 0 0 ([0], [0]) [[1]] ≠
      polyResidues (bgvDecrypt 0 Finset.univ ctZ pZ).coeffs ∧
    refreshShare1Residues 1 0 0 [0] [0] [1] [0] ≠
      polyResidues (refreshShare1 0 (0 : Negacyclic (ZMod 0) 1) 0 z1 0).coeffs ∧
    bfvRefreshShare1Residues 1 2 0 [0] [0] [0] [-1] ≠
      polyResidues (bfvRefreshShare1 2 (0 : Negacyclic (ZMod 0) 1) 0
        (0 : Negacyclic (ZMod 2) 1) zm1).coeffs := by
  intro ct0 ct1 ctZ p1 pZ zm1 z1 p37 u0
  have hct0 : ctResidues ct0 = ([], []) := by decide
  have hct1 : ctResidues ct1 = ([1], [1]) := by decide
  have hp0 : polyResidues (0 : Negacyclic (ZMod 0) 0).coeffs = [] := by decide
  have hz0 : List.ofFn (0 : Negacyclic ℤ 0).coeffs = [] := by decide
  have hps : polyResidues (partialScaled 1 ctZ 0 zm1).coeffs = [1] := by
    simp [partialScaled, ctZ, zm1, polyResidues]
  have hcomb : polyResidues (combine Finset.univ ctZ pZ).coeffs = [1] := by
    simp [combine, ctZ, pZ, p1, polyResidues]
  have hbgv2 : polyResidues (bgvDecrypt 2 Finset.univ ctZ pZ).coeffs = [1] := by
    rw [show bgvDecrypt 2 Finset.univ ctZ pZ = BGV.decrypt 2 0 ⟨0, -p1⟩ by
      simp [bgvDecrypt, combine, ctZ, pZ]]
    decide
  have hbgv0 : polyResidues (bgvDecrypt 0 Finset.univ ctZ pZ).coeffs = [1] := by
    rw [show bgvDecrypt 0 Finset.univ ctZ pZ = BGV.decrypt 0 0 ⟨0, -p1⟩ by
      simp [bgvDecrypt, combine, ctZ, pZ]]
    decide
  have href : polyResidues (refreshShare1 0 (0 : Negacyclic (ZMod 0) 1) 0 z1 0).coeffs = [1] := by
    simp [refreshShare1, z1, polyResidues]
  have hbref : polyResidues (bfvRefreshShare1 2 (0 : Negacyclic (ZMod 0) 1) 0
      (0 : Negacyclic (ZMod 2) 1) zm1).coeffs = [1] := by
    simp [bfvRefreshShare1, refreshShare1, zm1, polyResidues]
  exact ⟨by
      have h := partialScaledResidues_eq 1 (by simp) ct0 0 0
      rw [hct0, hp0, hz0] at h
      exact h,
    by
      have h := combineResidues_eq (by simp) ct0 Fin.elim0
      rw [hct0] at h
      exact h,
    by
      have h := combineResidues_eq (by simp) ct1 Fin.elim0
      rw [hct1] at h
      exact h,
    by simpa [hct1] using bfvDecryptResidues_eq (t := 2) ct1 Fin.elim0,
    by simpa [hct1] using bfvDecryptResidues_eq (t := 0) ct1 Fin.elim0,
    by simpa [hct1] using bgvDecryptResidues_eq (t := 1) (by simp) ct1 Fin.elim0,
    by
      have h := refreshShare1Residues_eq (by simp) 0 (0 : Negacyclic (ZMod 0) 0) 0 0 0
      rw [hp0, hz0] at h
      exact h,
    by
      have h := bfvRefreshShare1Residues_eq (by decide) p37 p37 u0 0
      rw [show polyResidues p37.coeffs = [1] by decide,
        show polyResidues u0.coeffs = [3] by decide] at h
      exact h,
    fun h => absurd (hps.symm.trans h.symm) (by decide),
    fun h => absurd (hcomb.symm.trans h.symm) (by decide),
    fun h => absurd (hbgv2.symm.trans h.symm) (by decide),
    fun h => absurd (hbgv0.symm.trans h.symm) (by decide),
    fun h => absurd (href.symm.trans h.symm) (by decide),
    fun h => absurd (hbref.symm.trans h.symm) (by decide)⟩

-- Tight-guard witnesses for `partialScaledResidues_eq`, `_bgvPartial_eq`, and
-- `bgvDecryptResidues_eq` at `q = 0` (`d = 1, scale/t = 0`; `d = 2, scale/t = 0` `≠`;
-- `k = 0, t ∈ {0, 2}`; `k = 0, t = 3` `≠`).
private example :
    let ct1n : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![-1], 0⟩
    let s1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![2]
    let ct2 : Ciphertext 2 0 := ⟨Negacyclic.ofCoeffs ![-1, 1], 0⟩
    let s2 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![1, 1]
    let ctB : Ciphertext 1 0 := ⟨0, Negacyclic.ofCoeffs ![-1]⟩
    partialScaledResidues 1 0 0 ([1], [0]) [2] [0] =
      polyResidues (partialScaled 0 ct1n s1 0).coeffs ∧
    partialScaledResidues 1 0 0 ([1], [0]) [2] [0] =
      polyResidues (bgvPartial 0 ct1n s1 0).coeffs ∧
    bgvDecryptResidues 1 0 0 ([0], [1]) [] =
      polyResidues (bgvDecrypt 0 Finset.univ ctB Fin.elim0).coeffs ∧
    bgvDecryptResidues 1 2 0 ([0], [1]) [] =
      polyResidues (bgvDecrypt 2 Finset.univ ctB Fin.elim0).coeffs ∧
    partialScaledResidues 2 0 0 ([1, 1], [0, 0]) [1, 1] [0, 0] ≠
      polyResidues (partialScaled 0 ct2 s2 0).coeffs ∧
    partialScaledResidues 2 0 0 ([1, 1], [0, 0]) [1, 1] [0, 0] ≠
      polyResidues (bgvPartial 0 ct2 s2 0).coeffs ∧
    bgvDecryptResidues 1 3 0 ([0], [1]) [] ≠
      polyResidues (bgvDecrypt 3 Finset.univ ctB Fin.elim0).coeffs := by
  intro ct1n s1 ct2 s2 ctB
  have hct1n : ctResidues ct1n = ([1], [0]) := by decide
  have hs1 : polyResidues s1.coeffs = [2] := by decide
  have hz1 : List.ofFn (0 : Negacyclic ℤ 1).coeffs = [0] := by decide
  have hctB : ctResidues ctB = ([0], [1]) := by decide
  have hps2 : polyResidues (partialScaled 0 ct2 s2 0).coeffs = [2, 0] := by
    rw [show partialScaled 0 ct2 s2 0 = ct2.mask * s2 by simp [partialScaled]]
    decide
  have hbgv3 : polyResidues (bgvDecrypt 3 Finset.univ ctB Fin.elim0).coeffs = [2] := by
    rw [show bgvDecrypt 3 Finset.univ ctB Fin.elim0 = BGV.decrypt 3 0 ⟨0, ctB.body⟩ by
      simp [bgvDecrypt, combine]]
    decide
  exact ⟨by
      have h := partialScaledResidues_eq 0 (by simp) ct1n s1 0
      rw [hct1n, hs1, hz1] at h
      exact h,
    by
      have h := partialScaledResidues_bgvPartial_eq 0 (by simp) ct1n s1 0
      rw [hct1n, hs1, hz1] at h
      exact h,
    by
      have h := bgvDecryptResidues_eq (t := 0) (by simp) ctB Fin.elim0
      rw [hctB] at h
      exact h,
    by
      have h := bgvDecryptResidues_eq (t := 2) (by simp) ctB Fin.elim0
      rw [hctB] at h
      exact h,
    fun h => absurd (hps2.symm.trans h.symm) (by decide),
    fun h => absurd (by simpa [bgvPartial, partialScaled] using hps2.symm.trans h.symm) (by decide),
    fun h => absurd (hbgv3.symm.trans h.symm) (by decide)⟩

-- Active, boundary (including short `eSm` padding), and `≠` separation witnesses for
-- `additivePartialsZip_eq`.
private example :
    let p4 (a b c e : ℕ) : Negacyclic (ZMod 37) 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let z4 (a b c e : ℤ) : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let ct : Ciphertext 4 37 := ⟨p4 2 1 3 0, p4 15 22 7 31⟩
    let sh : Fin 2 → Negacyclic (ZMod 37) 4 := ![p4 1 0 2 1, p4 3 1 0 2]
    let e : Fin 2 → Negacyclic ℤ 4 := ![z4 1 (-1) 0 2, z4 0 1 (-1) 1]
    let out := additivePartialsZip 4 37 5 (ctResidues ct)
      (List.ofFn fun i => polyResidues (sh i).coeffs)
      (List.ofFn fun i => List.ofFn (e i).coeffs)
    List.ofFn (fun i => polyResidues (partialScaled 5 ct (sh i) (e i)).coeffs) = out ∧
      out.length = 2 ∧ out ≠ List.replicate 2 (List.replicate 4 0) ∧
    additivePartialsZip 0 0 1 ([], []) [[]] [[]] = [[]] ∧
    additivePartialsZip 2 37 1 ([1, 0], [0, 0]) [[1, 0], [0, 1]] [[1]] =
      [[2, 0], [0, 1]] := by
  intro p4 z4 ct sh e out
  exact ⟨(additivePartialsZip_eq 5 (fun _ _ _ => by decide) ct sh e).symm,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private example : -- `additivePartialsZip_eq`: `scale ≠ 0` (`d = 1`) and `1 < d` (`scale = 0`)
    let ct1 : Ciphertext 1 0 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh1 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => ⟨fun _ => 0⟩
    let e1 : Fin 1 → Negacyclic ℤ 1 := fun _ => ⟨fun _ => -1⟩
    let ct2 : Ciphertext 2 0 := ⟨⟨fun i => if i.val = 1 then 1 else 0⟩, ⟨fun _ => 0⟩⟩
    let sh2 : Fin 1 → Negacyclic (ZMod 0) 2 := fun _ => ⟨fun i => if i.val = 1 then 1 else 0⟩
    let e2 : Fin 1 → Negacyclic ℤ 2 := fun _ => ⟨fun _ => 0⟩
    additivePartialsZip 1 0 1 (ctResidues ct1)
        (List.ofFn fun i => polyResidues (sh1 i).coeffs)
        (List.ofFn fun i => List.ofFn (e1 i).coeffs) ≠
      List.ofFn (fun i => polyResidues (partialScaled 1 ct1 (sh1 i) (e1 i)).coeffs) ∧
    additivePartialsZip 2 0 0 (ctResidues ct2)
        (List.ofFn fun i => polyResidues (sh2 i).coeffs)
        (List.ofFn fun i => List.ofFn (e2 i).coeffs) ≠
      List.ofFn (fun i => polyResidues (partialScaled 0 ct2 (sh2 i) (e2 i)).coeffs) := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun l => (l.getD 0 []).getD 0 0) h
    revert this
    decide +kernel
  · have := congrArg (fun l => (l.getD 0 []).getD 0 0) h
    revert this
    decide +kernel

end Cslib.Crypto.RLWE.ThresholdFHE
