/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Word-Level BFV/BGV Evaluation-Key Generation and Conditional IND-CPA

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with uniform strict PPT
evaluation-key generation and conditional `Encryption.INDCPAOn` security steps with public
evaluation keys (background: [LyubashevskyPeikertRegev2010], [FanVercauteren2012],
[BrakerskiGentryVaikuntanathan2014]):

1. **Extended-key `IND-CPA` bridge**: delegates extended-key encryption (`encryptWithAuxKey`,
   `encryptWithAuxKey_encProd`, `isPPTOn_encryptWithAuxKey`) and the auxiliary-data `IND-CPA` step
   (`indCPAOn_withAuxKey_of_keyIndistinguishable`) to
   `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean`, adding a short statistical-closeness
   wrapper for ideal evaluation keys.
2. **BFV and BGV evaluation-key generation and conditional IND-CPA** (`bfvKeyGenWithRelin`,
   `isPPTOn_bfvKeyGenWithRelin`, `bfv_indCPAOn_withRelin_of_circularSecure`,
   `bgvKeyGenWithEvalKeys`, `isPPTOn_bgvKeyGenWithEvalKeys`,
   `bgv_indCPAOn_withEvalKeys_of_circularSecure`): samples relinearization keys (`s^2 → s`) and,
   for BGV, substitution keys (`τ_k(s) → s`, reusing `galoisAutomorphResidues`; Galois when
   `Nat.Coprime k d`) alongside the shared conditional public-key draw `Family.samplePKWord`,
   proving conditional `Encryption.INDCPAOn F.validMessages` steps directly from
   `RLWE.BFV.CircularSecure` / `RLWE.BGV.CircularSecure` and rank-1 two-sample
   `DecisionModuleLWEWith`.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (single-key PKE
without evaluation keys), `CslibFrontier/Crypto/Computational/RLWE/BFV.lean` (fixed-message
secret-key one-time `relinEncodedEnsemble`), and `CslibFrontier/Crypto/Computational/RLWE/BGV.lean`
(fixed-message secret-key `evalKey_fixedMessage_of_circularSecure`). This module defines no
word-level decryptor or fresh-encryption decryption-failure bound; `bfvKeyGenWithRelin_map_pk_sk`
and `bgvKeyGenWithEvalKeys_map_pk_sk` identify the `(pk, sk)` marginals with `Family.keyGen`. BFV
and BGV circular security (`Cslib.Crypto.RLWE.BFV.CircularSecure`,
`Cslib.Crypto.RLWE.BGV.CircularSecure`) are kept strictly separate from rank-1 two-sample
`DecisionModuleLWEWith`; no new hardness assumption is introduced. Key-generation errors for `rlk`
and `autk` share the raw marginal law `F.pkErrorLaw` of the public key (scaled by `η = F.η κ` in
BGV), matching the existing `CircularSecure` definitions. Multi-level key chains and `IND-CPA^D`
security are outside scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.formatKSKRes`: shared RLWE key-switching key residue-list
  formatter reused across BFV/BGV and automorphic TFHE key generation.
* `Cslib.Crypto.RLWE.PublicKey.flatToPolysEquiv`: equivalence decoding a flat length-`ℓ * d`
  residue vector into `ℓ` degree-`d` negacyclic polynomials over `ZMod q`.
* `Cslib.Crypto.RLWE.PublicKey.sampleUniformKSKRes`: shared approximate uniform key-switching key
  residue-list sampler reused across evaluation-key and collective key-generation modules.
* `Cslib.Crypto.RLWE.PublicKey.bfvKeyGenWithRelin` (interface lemmas `eval_bfvKeyGenWithRelin`,
  `bfvKeyGenWithRelin_map_pk_sk`), `Cslib.Crypto.RLWE.PublicKey.bgvKeyGenWithEvalKeys` (interface
  lemmas `eval_bgvKeyGenWithEvalKeys`, `bgvKeyGenWithEvalKeys_map_pk_sk`): word-level BFV key
  generation with `rlk` and BGV key generation with `(rlk, autk)`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.formatKSKRes_eq_kskResidues`,
  `Cslib.Crypto.RLWE.PublicKey.decode_flatToPolysEquiv`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_formatKSKRes`,
  `Cslib.Crypto.RLWE.PublicKey.closeTo_sampleKSK_law`: residue-list semantics, slice decoding,
  uniform polynomial-time realizability, and `1 / 2 ^ κ` closeness to `kskLaw`.
* `Cslib.Crypto.RLWE.PublicKey.closeTo_sampleUniformKSKRes`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_sampleUniformKSKRes`: statistical closeness and uniform
  strict PPT realizability of `sampleUniformKSKRes`.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bfvKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.bfv_indCPAOn_withRelin_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BFV with a public relinearization key.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bgvKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.bgv_indCPAOn_withEvalKeys_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BGV with public relinearization and substitution keys.

## References

Background references only.

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014 (ITCS
  2012; IACR ePrint 2011/277).
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Generic `IND-CPA` with Auxiliary Public Evaluation Key -/

/-- Step deriving `Encryption.INDCPAOn F.validMessages` with public evaluation keys assuming
key-generator indistinguishability: bridges `idealEvk` to `sampleIdealEvk` by statistical
closeness, then delegates to `indCPAOn_withAuxKey_of_keyIndistinguishable`. -/
private theorem indCPAOn_withEvalKey_of_keyIndistinguishable {F : Family}
    (extKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (idealEvk : ℕ → PMF (List Bool)) (sampleIdealEvk : ℕ → ProbComp (List Bool))
    (hsample_ppt : IsPPTOn encUnary encBits sampleIdealEvk)
    (hsample_stat : StatisticallyIndistinguishable (fun κ => ProbComp.eval (sampleIdealEvk κ))
      idealEvk)
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (extKeyGen κ)).map Prod.fst)
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits extKeyGen (encryptWithAuxKey F) := by
  have hstat_pair : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk))
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)) := by
    obtain ⟨ε, hε, hclose⟩ := hsample_stat
    exact ⟨ε, hε, fun κ => (hclose κ).bind_left _⟩
  exact indCPAOn_withAuxKey_of_keyIndistinguishable extKeyGen sampleIdealEvk hsample_ppt
    (hkey_ind.trans hstat_pair.computationallyIndistinguishable.symm)
    hd hq hη hU hE0 hE1 hcop henc

/-! ### 2. Shared Key-Switching Key Samplers and BFV/BGV `IND-CPA` -/

private def formatUniformKSKRes (d ℓ : ℕ) (raw : List ℕ) : List (List ℕ × List ℕ) :=
  (List.range ℓ).map fun j =>
    ((raw.drop (2 * j * d)).take d, (raw.drop ((2 * j + 1) * d)).take d)

/-- Format an `ℓ`-row RLWE key-switching key as `(mask, body)` residue-list pairs. -/
@[expose] def formatKSKRes (d q η b ℓ : ℕ) (sRes payloadRes rawA : List ℕ)
    (eList : List (List ℕ)) : List (List ℕ × List ℕ) :=
  (List.range ℓ).map fun j =>
    let a := padResidues d q ((rawA.drop (j * d)).take d)
    (a, addResidues q (mulAddRes d q η a sRes (eList.getD j []))
      (scaleResidues q (powMod q 2 (j * b)) (padResidues d q payloadRes)))

private def formatKSK (d q η b ℓ : ℕ) (sRes payloadRes rawA : List ℕ)
    (eList : List (List ℕ)) : List Bool :=
  encList encBits ((formatKSKRes d q η b ℓ sRes payloadRes rawA eList).map
    fun p => ctWord d q p.1 p.2)

/-- Sample an approximate uniform key-switching key residue list, drawing `2 * ℓ * d` independent
`κ + 2 * ℓ * d + q.size`-bit residues modulo `q`. -/
noncomputable def sampleUniformKSKRes (κ d q ℓ : ℕ) : ProbComp (List (List ℕ × List ℕ)) := do
  let raw ← OracleComp.replicate (2 * ℓ * d) (ProbComp.sampleModNat (κ + 2 * ℓ * d + q.size) q)
  return formatUniformKSKRes d ℓ raw

private noncomputable def sampleUniformKSK (κ d q ℓ : ℕ) : ProbComp (List Bool) := do
  let res ← sampleUniformKSKRes κ d q ℓ
  return encList encBits (res.map fun p => ctWord d q p.1 p.2)

private noncomputable def sampleKSK (κ d q η b ℓ : ℕ) (sampleE : ProbComp (List ℕ))
    (sRes payloadRes : List ℕ) : ProbComp (List Bool) := do
  let rawA ← OracleComp.replicate (ℓ * d) (ProbComp.sampleModNat (κ + ℓ * d + q.size) q)
  let eList ← OracleComp.replicate ℓ sampleE
  return formatKSK d q η b ℓ sRes payloadRes rawA eList

/-- Equivalence decoding a flat `ℓ * d`-entry `ZMod q` vector into `ℓ` degree-`d` negacyclic
polynomials in row-major order. -/
def flatToPolysEquiv (ℓ d q : ℕ) :
    (Fin (ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) Negacyclic.coeffsEquiv.symm))

/-- Decoding each length-`d` slice of `List.ofFn (fun i => (v i).val)` recovers
`flatToPolysEquiv`. -/
theorem decode_flatToPolysEquiv {ℓ d q : ℕ} [NeZero q] (v : Fin (ℓ * d) → ZMod q) (j : Fin ℓ) :
    decodePolyResidues d q (((List.ofFn fun i => (v i).val).drop (j.val * d)).take d) =
      flatToPolysEquiv ℓ d q v j := by
  rw [Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [j.isLt])]
  ext i
  simp only [decodePolyResidues, coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, ZMod.natCast_zmod_val,
    flatToPolysEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.curry_apply]
  exact congrArg v (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]))

private def flatToPairsEquiv (ℓ d q : ℕ) :
    (Fin (2 * ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr (Fin.castOrderIso (by ring)).toEquiv (Equiv.refl _)).trans
    ((flatToPolysEquiv (ℓ * 2) d q).trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans
          (Equiv.arrowCongr (Equiv.refl _) (piFinTwoEquiv fun _ => Negacyclic (ZMod q) d)))))

/-- `sampleUniformKSKRes` is within statistical distance `1 / 2 ^ κ` of `uniformKSK d q ℓ` mapped
to canonical `(mask, body)` residue lists. -/
theorem closeTo_sampleUniformKSKRes (κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (sampleUniformKSKRes κ d q ℓ))
      ((uniformKSK d q ℓ).map fun ksk =>
        List.ofFn fun j => (polyResidues (ksk.entries j).mask.coeffs,
          polyResidues (ksk.entries j).body.coeffs))
      (1 / 2 ^ κ) := by
  have h1 := ((ProbComp.closeTo_replicate_sampleModNat_add_size (2 * ℓ * d) κ q).symm).map
    (formatUniformKSKRes d ℓ)
  convert h1 using 1
  · simp [sampleUniformKSKRes, pmf_norm]
  · unfold uniformKSK
    simp only [PMF.map_comp, Function.comp_def]
    symm
    relabel_uniform (flatToPairsEquiv ℓ d q)
    refine List.ext_getElem (by simp [formatUniformKSKRes]) fun j hj _ => ?_
    have hjℓ : j < ℓ := by simpa [formatUniformKSKRes] using hj
    simp only [formatUniformKSKRes, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      polyResidues]
    rw [Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ]),
      Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ])]
    congr 1
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp [Nat.add_comm, Nat.mul_comm]
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp only [show (2 * j + 1) * d + i.val = i.val + d * (1 + 2 * j) by ring]
      simp

private theorem closeTo_sampleUniformKSK (κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (sampleUniformKSK κ d q ℓ))
      ((uniformKSK d q ℓ).map encodeKSK) (1 / 2 ^ κ) := by
  have h1 := (closeTo_sampleUniformKSKRes κ d q ℓ).map
    fun res => encList encBits (res.map fun p => ctWord d q p.1 p.2)
  convert h1 using 1
  · simp [sampleUniformKSK, pmf_norm]
  · rw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f (uniformKSK d q ℓ)) (funext fun ksk => ?_)
    simp only [Function.comp_def, encodeKSK, List.map_ofFn, ctWord_eq]

/-- `formatKSKRes` emits the canonical `(mask, body)` residue-list pairs of the corresponding
`KeySwitchKey`. -/
theorem formatKSKRes_eq_kskResidues {d q : ℕ} [NeZero q] (η b ℓ : ℕ)
    (s payload rawA : List ℕ) (eList : List (List ℕ)) :
    formatKSKRes d q η b ℓ s payload rawA eList =
      List.ofFn fun j : Fin ℓ =>
        let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        let body := a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (η : ZMod q) • decodePolyResidues d q (eList.getD j.val [])
        (polyResidues a.coeffs, polyResidues body.coeffs) := by
  unfold formatKSKRes
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, padResidues_eq_polyResidues,
    mulAddRes_eq, scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod,
    addResidues_polyResidues, Nat.cast_pow, Nat.cast_ofNat]
  exact Prod.ext rfl (congrArg polyResidues (congrArg Negacyclic.coeffs (add_right_comm ..)))

private theorem formatKSK_eq_encodeKSK_list {d q : ℕ} [NeZero q] (η b ℓ : ℕ)
    (s payload rawA : List ℕ) (eList : List (List ℕ)) :
    formatKSK d q η b ℓ s payload rawA eList =
      encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j =>
        let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        ⟨a, a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (η : ZMod q) • decodePolyResidues d q (eList.getD j.val [])⟩⟩ := by
  simp only [formatKSK, encodeKSK, formatKSKRes_eq_kskResidues, List.map_ofFn,
    Function.comp_def, ← ctWord_eq]

/-- Sampling `ℓ * d` approximate uniform mask residues (`κ + ℓ * d + q.size` bits) and `ℓ`
independent error residue lists stays within statistical distance `1 / 2 ^ κ` of `kskLaw`. -/
theorem closeTo_sampleKSK_law (κ d q η b ℓ : ℕ) [NeZero q] (sampleE : ProbComp (List ℕ))
    (S payload : Negacyclic (ZMod q) d) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate (ℓ * d)
          (ProbComp.sampleModNat (κ + ℓ * d + q.size) q))).bind fun rawA =>
        (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map fun eL =>
          KeySwitchKey.mk fun j : Fin ℓ =>
            let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
            ⟨a, a * S + (2 ^ (j.val * b) : ZMod q) • payload +
              (η : ZMod q) • decodePolyResidues d q (eL.getD j.val [])⟩)
      (kskLaw ℓ b (((ProbComp.eval sampleE).map (decodePolyResidues d q)).map
          ((η : ZMod q) • ·)) S payload)
      (1 / 2 ^ κ) := by
  let sc : List ℕ → Negacyclic (ZMod q) d := fun x => (η : ZMod q) • decodePolyResidues d q x
  let eLaw := ((ProbComp.eval sampleE).map (decodePolyResidues d q)).map ((η : ZMod q) • ·)
  let body (j : Fin ℓ) (a e : Negacyclic (ZMod q) d) :=
    a * S + (2 ^ (j.val * b) : ZMod q) • payload + e
  let mk (aP eP : Fin ℓ → Negacyclic (ZMod q) d) : KeySwitchKey d q ℓ :=
    ⟨fun j => ⟨aP j, body j (aP j) (eP j)⟩⟩
  have hrep : (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map (List.map sc) =
      (PMF.pi fun _ : Fin ℓ => eLaw).map List.ofFn := by
    rw [← ProbComp.eval_map, ← OracleComp.replicate_map, ProbComp.eval_replicate, ProbComp.eval_map]
    simp only [eLaw, sc, PMF.map_comp, Function.comp_def]
  have hinner (rawA : List ℕ) :
      (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map (fun eL =>
        KeySwitchKey.mk fun j : Fin ℓ =>
          let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
          ⟨a, body j a (sc (eL.getD j.val []))⟩) =
        (PMF.pi fun _ : Fin ℓ => eLaw).map
          (mk fun j => decodePolyResidues d q ((rawA.drop (j.val * d)).take d)) := by
    have hf : (fun eL : List (List ℕ) => KeySwitchKey.mk fun j : Fin ℓ =>
          let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
          ⟨a, body j a (sc (eL.getD j.val []))⟩) =
        (fun l : List (Negacyclic (ZMod q) d) =>
          mk (fun j => decodePolyResidues d q ((rawA.drop (j.val * d)).take d))
            fun j => l.getD j.val 0) ∘ List.map sc := funext fun eL =>
      congrArg KeySwitchKey.mk (funext fun j => Ciphertext.ext rfl (by
        cases h : eL[j.val]? <;>
          simp [List.getD_eq_getElem?_getD, h, sc, decodePolyResidues_nil]))
    rw [hf, ← PMF.map_comp, hrep, PMF.map_comp]
    simp [Function.comp_def, List.getD_eq_getElem?_getD]
  convert ((ProbComp.closeTo_replicate_sampleModNat_add_size (ℓ * d) κ q).symm).bind_left
    (fun rawA => (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map fun eL =>
      KeySwitchKey.mk fun j : Fin ℓ =>
        let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        ⟨a, body j a (sc (eL.getD j.val []))⟩) using 1
  simp only [PMF.bind_map, Function.comp_def, hinner]
  trans (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun aP =>
    (PMF.pi fun _ : Fin ℓ => eLaw).map (mk aP)
  · rw [kskLaw, ← Cslib.Probability.PMF.pi_uniformOfFintype]
    have hpi := Cslib.Probability.PMF.pi_bind (fun _ : Fin ℓ =>
      PMF.uniformOfFintype (Negacyclic (ZMod q) d)) (fun j a => eLaw.map fun e => (a, body j a e))
    exact (congrArg (PMF.map _) hpi).trans (by
      simp only [Cslib.Probability.PMF.pi_map, PMF.map_bind, PMF.map_comp, Function.comp_def, mk])
  · relabel_uniform (flatToPolysEquiv ℓ d q)
    simp_rw [decode_flatToPolysEquiv]

private theorem closeTo_sampleKSK (κ d q η b ℓ : ℕ) [NeZero q] (sampleE : ProbComp (List ℕ))
    (s payload : List ℕ) :
    CloseTo (ProbComp.eval (sampleKSK κ d q η b ℓ sampleE s payload))
      ((kskLaw ℓ b (((ProbComp.eval sampleE).map (decodePolyResidues d q)).map
          ((η : ZMod q) • ·))
        (decodePolyResidues d q s) (decodePolyResidues d q payload)).map encodeKSK)
      (1 / 2 ^ κ) := by
  convert (closeTo_sampleKSK_law κ d q η b ℓ sampleE (decodePolyResidues d q s)
    (decodePolyResidues d q payload)).map encodeKSK using 1
  simp only [sampleKSK, pmf_norm, Function.comp_def, formatKSK_eq_encodeKSK_list]
  rfl

private theorem negacyclicMulResidues_sq {d q : ℕ} [NeZero q] (s : List ℕ) :
    decodePolyResidues d q (negacyclicMulResidues d q (padResidues d q s) (padResidues d q s)) =
      (decodePolyResidues d q s) ^ 2 := by
  rw [padResidues_eq_polyResidues]
  change decodePolyResidues d q (negacyclicMulResidues d q
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)) = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  exact Negacyclic.ext (funext fun i => by simp [decodePolyResidues, sq, coeffs_mul])

/-- `sampleUniformKSKRes` is uniform strict PPT for unary `d, ℓ` and binary `q`. -/
theorem isPPTOn_sampleUniformKSKRes {d q ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary (encList (encProd (encList encNat) (encList encNat)))
      (fun κ => sampleUniformKSKRes κ (d κ) (q κ) (ℓ κ)) := by
  have hs : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + 2 * ℓ κ * d κ + (q κ).size) (q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [sampleUniformKSKRes, formatUniformKSKRes]

private theorem isPPTOn_sampleUniformKSK {d q ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ => sampleUniformKSK κ (d κ) (q κ) (ℓ κ)) := by
  have _ := isPPTOn_sampleUniformKSKRes hd hq hℓ
  realize_ppt [sampleUniformKSK, ctWord]

/-- BFV key generation returning `(encProd encBits encBits (rlk, pk), sk)` with unscaled
relinearization key `rlk` (`s^2 → s`) and public key `pk` (`η = 1`). -/
noncomputable def bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let pk ← Family.samplePKWord { F with η := fun _ => 1 } κ s
  return (encProd encBits encBits (rlk, pk), encList encNat s)

/-- `formatKSKRes` is computable in uniform polynomial time with unary `d, ℓ` and binary
`q, η, b`. -/
theorem computableInPolyTime_formatKSKRes {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {s payload rawA : α → List ℕ} {eList : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hp : ComputableInPolyTime payload enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatKSKRes (d x) (q x) (η x) (b x) (ℓ x) (s x) (payload x) (rawA x) (eList x))
      enc (encList (encProd (encList encNat) (encList encNat))) := by
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he
  realize_ppt [formatKSKRes, mulAddRes]

private theorem computableInPolyTime_formatKSK {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {s payload rawA : α → List ℕ} {eList : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hp : ComputableInPolyTime payload enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatKSK (d x) (q x) (η x) (b x) (ℓ x) (s x) (payload x) (rawA x) (eList x))
      enc encBits := by
  have _ := computableInPolyTime_formatKSKRes hd hq hη hb hℓ hs hp hr he
  realize_ppt [formatKSK, ctWord]

private theorem isPPTOn_sampleKSK {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    {s payload : ℕ × List ℕ → List ℕ}
    (hs : ComputableInPolyTime s (encProd encUnary (encList encNat)) (encList encNat))
    (hp : ComputableInPolyTime payload (encProd encUnary (encList encNat)) (encList encNat)) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits (fun p =>
      sampleKSK p.1 (F.d p.1) (F.q p.1) (F.η p.1) (b p.1) (ℓ p.1) (F.sampleEPk p.1)
        (s p) (payload p)) := by
  have hs1 : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + ℓ κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have hfk := @computableInPolyTime_formatKSK
  realize_ppt [sampleKSK]

/-- Joint `(epk, sk)` semantics of `bfvKeyGenWithRelin`: samples `s`, an unscaled relinearization
key `rlk` for `s * s` under `s` (encoded via `encodeKSK`), and a fresh `η = 1` public key
`encodeCiphertext (keyGenDet 1 sP aP eP)`, returning the framed pair `(rlk, pk)` together with
`encList encNat s`. -/
theorem eval_bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (rlk, pk), encList encNat s) := by
  unfold bfvKeyGenWithRelin sampleKSK
  simp only [pmf_norm, Family.eval_samplePKWord]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun aL => congrArg _ (funext fun e => ?_)))))
  rw [formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [Nat.cast_one, one_smul, sq]

/-- Extracting `(pk, sk)` from `bfvKeyGenWithRelin` yields the exact joint law of `F.keyGen κ`
whenever `F.η κ = 1`. -/
theorem bfvKeyGenWithRelin_map_pk_sk (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) (hη1 : F.η κ = 1) :
    (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  unfold bfvKeyGenWithRelin
  rw [F.eval_keyGen κ, hη1]
  simp only [pmf_norm, PMF.map, Decoder.decode_enc, PMF.bind_const, Family.eval_samplePKWord]
  pmf_swap

/-- `bfvKeyGenWithRelin` is uniform strict PPT for unary `d, ℓ`, binary `q, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bfvKeyGenWithRelin {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin F b ℓ) := by
  have hrlk := isPPTOn_sampleKSK (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hpk := Family.isPPTOn_samplePKWord (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hEPk
  realize_ppt [bfvKeyGenWithRelin]

/-- Conditional step deriving BFV `IND-CPA` with a public relinearization key (`F.η κ = 1`):
follows from `RLWE.BFV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfv_indCPAOn_withRelin_of_circularSecure {F : Family} {b ℓ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (bfvKeyGenWithRelin F b ℓ)
      (encryptWithAuxKey F) := by
  have hη : ComputableInPolyTime F.η encUnary encNat :=
    (ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ)
  have hstat_evk : StatisticallyIndistinguishable
      (fun κ => ProbComp.eval (sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)))
      (fun κ => (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK) :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      simpa using closeTo_sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)⟩
  have hstat_real : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map Prod.fst)
      (BFV.circularRealEnsemble F.d F.q b ℓ F.secretLaw F.pkErrorLaw) := by
    refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
      have := negligible_one_div_two_pow
      negligible, fun κ => ?_⟩
    unfold bfvKeyGenWithRelin BFV.circularRealEnsemble Family.secretLaw Family.pkErrorLaw
      Family.rankOneLaw
    simp only [pmf_norm, Function.comp_def]
    refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + 1 / 2 ^ κ) _ fun s _ => ?_).mono
      (by push_cast; simp)
    have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s
      (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
        (padResidues (F.d κ) (F.q κ) s))
    rw [negacyclicMulResidues_sq, Nat.cast_one, show ((1 : ZMod (F.q κ)) • ·) = id from
      funext (one_smul _), PMF.map_id] at hrlk
    have hmid := hrlk.bind fun rlk _ =>
      (Family.closeTo_samplePKWord (F := { F with η := fun _ => 1 }) κ s).map
        fun pk => encProd encBits encBits (rlk, pk)
    convert hmid using 1
    · simp [pmf_norm, PMF.map]
    · simp only [Family.idealPKWord, keyGenDet, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      refine congrArg _ (funext fun rlk => ?_)
      relabel_uniform (matPolyEquiv (F.d κ) (F.q κ)).symm
      refine congrArg _ (funext fun e => congrArg PMF.pure ?_)
      rw [BFV.encodeRelinAndSample]
      refine congrArg (encProd encBits encBits) (Prod.ext rfl ?_)
      rw [encodeCiphertext]
      refine congrArg ModuleLWE.encodeSample (Prod.ext rfl (funext fun i => ?_))
      rw [Fin.eq_zero i]
      dsimp only
      rw [show ∀ A, ModuleLWE.sample A
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs) 0 =
        (ofCoeffs (ModuleLWE.sample A _ _ 0)).coeffs from fun _ => rfl, ofCoeffs_sample_one]
      simp only [Nat.cast_one, one_smul]
      rfl
  have hideal : BFV.circularIdealEnsemble F.d F.q ℓ =
      (fun κ => ((uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)) := funext fun κ => by
    simp [BFV.circularIdealEnsemble, BFV.encodeRelinAndSample, ModuleLWE.uniformEnsemble,
      PMF.map, pmf_norm]
  exact indCPAOn_withEvalKey_of_keyIndistinguishable (bfvKeyGenWithRelin F b ℓ) _ _
    (isPPTOn_sampleUniformKSK hd hq hℓ) hstat_evk
    (hstat_real.computationallyIndistinguishable.trans (hideal ▸ hcirc))
    hd hq hη hU hE0 hE1 (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) henc

/-- BGV key generation returning `(encProd (encProd encBits encBits) encBits ((rlk, autk), pk), sk)`
with `η`-scaled relinearization key `rlk` (`s^2 → s`), substitution key `autk` (`τ_k(s) → s`), and
public key `pk`. The algorithm is total in `k`; its ring-substitution equation
(`eval_bgvKeyGenWithEvalKeys`) requires `Odd (k κ)`, and `τ_k` is invertible when
`Nat.Coprime (k κ) (F.d κ)`. -/
noncomputable def bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let sAut := galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let autk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sAut
  let pk ← F.samplePKWord κ s
  return (encProd (encProd encBits encBits) encBits ((rlk, autk), pk), encList encNat s)

/-- Joint `(epk, sk)` semantics of `bgvKeyGenWithEvalKeys`: samples `s`, an `η`-scaled
relinearization key `rlk` for `s * s`, an `η`-scaled substitution key `autk` for
`galoisAutomorph (k κ) hk_odd s`, and a fresh public key `encodeCiphertext (keyGenDet η sP aP eP)`,
returning the framed pair `((rlk, autk), pk)` together with `encList encNat s`. -/
theorem eval_bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) (hk_odd : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA1 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA1.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + (η : ZMod q) • ej⟩⟩
      let rawA2 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAut ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let autk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA2.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eAut.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • galoisAutomorph (k κ) hk_odd sP +
          (η : ZMod q) • ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet η sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd (encProd encBits encBits) encBits ((rlk, autk), pk), encList encNat s) := by
  unfold bgvKeyGenWithEvalKeys sampleKSK
  simp only [pmf_norm, Family.eval_samplePKWord]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA1 =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun rawA2 =>
      congrArg _ (funext fun eAut => congrArg _ (funext fun aL =>
        congrArg _ (funext fun e => ?_)))))))
  rw [formatKSK_eq_encodeKSK_list, formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) hk_odd,
    decodePolyResidues_polyResidues, sq]

/-- Extracting `(pk, sk)` from `bgvKeyGenWithEvalKeys` yields the exact joint law of
`F.keyGen κ`. -/
theorem bgvKeyGenWithEvalKeys_map_pk_sk (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  have hdec (u v w : List Bool) :
      ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encProd (encProd encBits encBits) encBits ((u, v), w))).2 = w := by
    change ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encProd encBits encBits (encProd encBits encBits (u, v), w))).2 = w
    simp only [Decoder.decode_enc]
  unfold bgvKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, PMF.map, hdec, PMF.bind_const, Family.eval_samplePKWord]
  pmf_swap

/-- `bgvKeyGenWithEvalKeys` is uniform strict PPT for unary `d, ℓ, k`, binary `q, η, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bgvKeyGenWithEvalKeys {F : Family} {b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys F b ℓ k) := by
  have hrlk := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have haut := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => galoisAutomorphResidues (F.d p.1) (F.q p.1) (k p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hpk := Family.isPPTOn_samplePKWord hd hq hη hEPk
  realize_ppt [bgvKeyGenWithEvalKeys]

private theorem statInd_bgvIdealPair (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    StatisticallyIndistinguishable
      (fun κ => ProbComp.eval do
        let rlk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        let autk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        return encProd encBits encBits (rlk, autk))
      (fun κ => (PMF.uniformOfFintype (BGV.EvalKeyPair (d κ) (q κ) (ℓ κ))).map fun evk =>
        encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  have hc := (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).bind fun rlk _ =>
    (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).map (fun a => encProd encBits encBits (rlk, a))
  convert hc.mono (δ := ↑((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0))) (by push_cast; simp) using 1
  · simp [pmf_norm]
  · symm
    let e := (BGV.EvalKeyPair.equivTuple (d κ) (q κ) (ℓ κ)).symm
    trans (PMF.uniformOfFintype _).map fun p =>
      encProd encBits encBits (encodeKSK (e p).rlk, encodeKSK (e p).autk)
    · rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
      simp [uniformKSK, e, BGV.EvalKeyPair.equivTuple, pmf_norm]
    · relabel_uniform e

private theorem statInd_bgvReal (F : Family) (b ℓ k : ℕ → ℕ) (hk_odd : ∀ κ, Odd (k κ)) :
    StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map Prod.fst)
      (BGV.evalKeyEncodedEnsemble F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw
        (fun _ => 0)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ), by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  unfold bgvKeyGenWithEvalKeys BGV.evalKeyEncodedEnsemble BGV.withEvalKeysLaw BGV.encryptLaw
    Family.secretLaw Family.pkErrorLaw Family.rankOneLaw
  simp only [pmf_norm, Function.comp_def]
  refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ)) _ fun s _ => ?_).mono
    (by push_cast; simp)
  have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
      (padResidues (F.d κ) (F.q κ) s))
  rw [negacyclicMulResidues_sq] at hrlk
  have haut := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) (padResidues (F.d κ) (F.q κ) s))
  rw [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ),
    decodePolyResidues_polyResidues] at haut
  convert hrlk.bind (fun rlk _ => haut.bind fun autk _ =>
    (F.closeTo_samplePKWord κ s).map fun pk =>
      encProd (encProd encBits encBits) encBits ((rlk, autk), pk)) using 1
  · simp only [pmf_norm, PMF.map, padResidues_eq_polyResidues,
      galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ)]
  · simp only [Family.idealPKWord, keyGenDet, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, BGV.encodeEvalAndSample, BGV.encryptMod, centerLiftPoly_zero, map_zero,
      add_zero]
    rfl

/-- Conditional step deriving BGV `IND-CPA` with public relinearization and substitution keys:
follows from `RLWE.BGV.CircularSecure` (post-processed via `BGV.evalKeyScaleShiftWord` at `m = 0`),
`Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgv_indCPAOn_withEvalKeys_of_circularSecure {F : Family} {b ℓ k : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (bgvKeyGenWithEvalKeys F b ℓ k)
      (encryptWithAuxKey F) := by
  let samplePair (κ : ℕ) : ProbComp (List Bool) := do
    let rlk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    let autk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    return encProd encBits encBits (rlk, autk)
  let idealPair (κ : ℕ) : PMF (List Bool) :=
    (PMF.uniformOfFintype (BGV.EvalKeyPair (F.d κ) (F.q κ) (ℓ κ))).map fun evk =>
      encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)
  have hsample_ppt : IsPPTOn encUnary encBits samplePair := by
    have hu := isPPTOn_sampleUniformKSK hd hq hℓ
    realize_ppt [samplePair]
  let mc0 (κ : ℕ) := coeffResidues (castPoly (q := F.q κ)
    (centerLiftPoly (0 : Negacyclic (ZMod (F.η κ)) (F.d κ))))
  have hmc0_ppt : ComputableInPolyTime mc0 encUnary (encList encNat) :=
    (by realize_ppt : ComputableInPolyTime (fun κ => List.replicate (F.d κ) 0) encUnary
      (encList encNat)).of_enc_eq fun κ => congrArg (encList encNat) (List.ext_getElem
        (by simp [mc0, coeffResidues]) fun _ _ _ => by
          simp [mc0, coeffResidues, centerLiftPoly, flattenPolyVec, Fin.modNat])
  refine indCPAOn_withEvalKey_of_keyIndistinguishable (bgvKeyGenWithEvalKeys F b ℓ k)
    idealPair samplePair
    hsample_ppt (statInd_bgvIdealPair F.d F.q ℓ)
    ((statInd_bgvReal F b ℓ k hk_odd).computationallyIndistinguishable.trans ?_)
    hd hq hη hU hE0 hE1 hcop henc
  convert hcirc.map (f := fun κ w => BGV.evalKeyScaleShiftWord (F.q κ) (F.η κ) (mc0 κ) w)
    (BGV.computableInPolyTime_evalKeyScaleShiftWord hq hη hmc0_ppt) using 1
  · exact funext fun κ => (BGV.circularRealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η b ℓ k
      hk_odd F.secretLaw F.pkErrorLaw (fun _ => 0) κ (hcop κ)).symm
  · exact funext fun κ => by
      rw [BGV.circularIdealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η ℓ (fun _ => 0) κ
        (hcop κ)]
      simp [BGV.circularIdealEnsemble, BGV.encodeEvalAndSample, idealPair,
        ModuleLWE.uniformEnsemble, PMF.map, pmf_norm, Cslib.Encoding.encProd]

/-! ### 3. Inline Witnesses -/

private noncomputable def witParamFamily (ηVal : ℕ) : Family where
  d κ := 2 ^ Nat.size (κ + 1)
  q κ := 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1
  η _ := ηVal
  sampleS κ := OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
  sampleEPk κ := OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
  sampleU κ := OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
  sampleE0 κ := OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
  sampleE1 κ := OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)

private theorem witParam_deg_bounds (κ : ℕ) :
    κ + 1 < 2 ^ Nat.size (κ + 1) ∧ 2 ^ Nat.size (κ + 1) ≤ 2 * (κ + 1) := by
  have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
  have hhalf : 2 ^ (Nat.size (κ + 1) - 1) ≤ κ + 1 :=
    Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
  refine ⟨Nat.lt_size_self (κ + 1), ?_⟩
  calc 2 ^ Nat.size (κ + 1) = 2 * 2 ^ (Nat.size (κ + 1) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
    _ ≤ 2 * (κ + 1) := Nat.mul_le_mul_left 2 hhalf

private theorem witParam_size_le (d : ℕ) (hd : 2 ≤ d) : (288 * d ^ 3 + 1).size ≤ 6 * d := by
  refine Nat.size_le.mpr ?_
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (6 * (m + 1)) = 64 * 2 ^ (6 * m) := by
      rw [show 6 * (m + 1) = 6 * m + 6 by ring, pow_add, mul_comm]
      rfl
    have hcub : (m + 1) ^ 3 ≤ 8 * m ^ 3 := by
      have h3 := Nat.pow_le_pow_left (show m + 1 ≤ 2 * m by omega) 3
      linarith [show (2 * m) ^ 3 = 8 * m ^ 3 by ring]
    omega

-- Positive witness (closed instantiation of PPT entrypoints and cyclotomic parameter invariants):
-- `d κ = 2 ^ Nat.size (κ + 1)` (`κ + 1 < d κ ≤ 2 * (κ + 1)`), `q κ = 288 * (d κ) ^ 3 + 1`,
-- `b κ = 1`, `ℓ κ = (q κ).size`, `k κ = 3` (odd and coprime to `d κ` for all `κ`) for both
-- BFV (`η = 1`) and BGV (`η = 3`), ensuring `X ^ (d κ) + 1` is irreducible over `ℚ`,
-- `Nat.Coprime 3 (q κ)`, gadget coverage `q κ ≤ 2 ^ (ℓ κ * b κ)`, and all `IsPPTOn` entrypoints.
private example :
    let Fbfv := witParamFamily 1
    let Fbgv := witParamFamily 3
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun κ => (Fbfv.q κ).size
    let k : ℕ → ℕ := fun _ => 3
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, epk, msg⟩ =>
      encryptWithAuxKey Fbgv κ epk msg) ∧
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, epk, msg⟩ =>
      encryptWithAuxKey Fbfv κ epk msg) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin Fbfv b ℓ) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys Fbgv b ℓ k) ∧
    (∀ κ, κ + 1 < Fbfv.d κ ∧ Fbfv.d κ ≤ 2 * (κ + 1)) ∧
    (∀ κ, Irreducible ((Polynomial.X : Polynomial ℚ) ^ (Fbfv.d κ) + 1)) ∧
    (∀ κ, Odd (k κ) ∧ Nat.Coprime (k κ) (Fbgv.d κ) ∧ Nat.Coprime (Fbgv.η κ) (Fbgv.q κ)) ∧
    (∀ κ, Fbfv.q κ ≤ 2 ^ (ℓ κ * b κ)) := by
  intro Fbfv Fbgv b ℓ k
  have hsize : ComputableInPolyTime (fun κ : ℕ => Nat.size (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  have hd_bin : ComputableInPolyTime Fbfv.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hsize
  have hd : ComputableInPolyTime Fbfv.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (witParam_deg_bounds κ).2).symm
  have hq : ComputableInPolyTime Fbfv.q encUnary encNat := by
    have hd3 : ComputableInPolyTime (fun κ => Fbfv.d κ ^ 3) encUnary encNat :=
      (ComputableInPolyTime.binary_mul' hd_bin
        (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
        fun κ => congrArg encNat (by ring)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288) hd3)
      (ComputableInPolyTime.const 1)
  have h1 : ComputableInPolyTime b encUnary encNat := ComputableInPolyTime.const 1
  have h3 : ComputableInPolyTime (fun _ => 3) encUnary encNat := ComputableInPolyTime.const 3
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := ComputableInPolyTime.binary_size.comp hq
  have hk : ComputableInPolyTime k encUnary encUnary := by realize_ppt
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hd_raw : ComputableInPolyTime (fun κ : ℕ => 2 ^ Nat.size (κ + 1)) encUnary encUnary := hd
  have hs : IsPPTOn encUnary (encList encNat) Fbfv.sampleS := by realize_ppt [Fbfv, witParamFamily]
  refine ⟨isPPTOn_encryptWithAuxKey hd hq h3 hs hs hs,
    isPPTOn_encryptWithAuxKey hd hq h1 hs hs hs,
    isPPTOn_bfvKeyGenWithRelin hd hq h1 hℓ hs hs,
    isPPTOn_bgvKeyGenWithEvalKeys hd hq h3 h1 hℓ hk hs hs,
    witParam_deg_bounds, fun κ => ?_, fun κ => ⟨⟨1, rfl⟩,
      (by decide : Nat.Coprime 3 2).pow_right _, ?_⟩,
    fun κ => by simpa only [b, mul_one] using (Nat.lt_size_self (Fbfv.q κ)).le⟩
  · have hcyc : Polynomial.cyclotomic (2 ^ (Nat.size (κ + 1) + 1)) ℚ =
        (Polynomial.X : Polynomial ℚ) ^ (Fbfv.d κ) + 1 := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
        Finset.sum_range_one, pow_one, add_comm]
      rfl
    exact hcyc ▸ Polynomial.cyclotomic.irreducible_rat (by positivity)
  · dsimp only [Fbgv, witParamFamily]
    rw [show 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1 = 1 + 96 * (2 ^ Nat.size (κ + 1)) ^ 3 * 3 by
      ring]
    exact (Nat.coprime_add_mul_right_right 3 1 _).mpr (Nat.coprime_one_right 3)

private theorem witParam_noiseBudgets (d : ℕ) (hd2 : 2 ≤ d) :
    let q := 288 * d ^ 3 + 1
    let b := 1
    let ℓ := q.size
    let B_pk := pkNoiseBound d 1 1 1 1
    let B_bgv := 3 / 2 + 3 * B_pk
    2 * (3 * B_pk + (q % 3) * (3 - 1)) < q ∧
    2 * (3 / 2 + 3 * B_pk) < q ∧
    2 * ((3 : ℚ) * (BFV.tensorNoiseBound d 3 q 1 B_pk B_pk +
      ((ℓ * d * (2 ^ b - 1) * 1 : ℕ) : ℚ)) +
      ((q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) < (q : ℚ) ∧
    2 * (d * B_bgv * B_bgv + 3 * ℓ * d * (2 ^ b - 1) * 1) < q ∧
    2 * (3 * (B_pk + ℓ * d * (2 ^ b - 1) * 1 + q % 3) + (q % 3) * (3 - 1)) < q ∧
    2 * (B_bgv + 3 * ℓ * d * (2 ^ b - 1) * 1) < q := by
  intro q b ℓ B_pk B_bgv
  have hq_def : q = 288 * d ^ 3 + 1 := rfl
  have hmod : q % 3 = 1 := by omega
  have hℓ : ℓ ≤ 6 * d := witParam_size_le d hd2
  have hBpk : B_pk = 2 * d + 1 := by dsimp only [B_pk, pkNoiseBound]; ring
  have hBbgv : B_bgv = 6 * d + 4 := by dsimp only [B_bgv]; omega
  have h2b : 2 ^ b - 1 = 1 := rfl
  have hd3_eq : d ^ 3 = d * (d * d) := by ring
  have hd2_sq : 4 ≤ d * d := by nlinarith
  have hd3 : 2 * (d * d) ≤ d ^ 3 := by nlinarith
  refine ⟨by rw [hmod, hq_def, hBpk]; nlinarith, by rw [hq_def, hBpk]; nlinarith, ?_,
    by rw [h2b, hq_def, hBbgv]; nlinarith,
    by rw [h2b, hmod, hq_def, hBpk]; nlinarith,
    by rw [h2b, hq_def, hBbgv]; nlinarith⟩
  have hd2q : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
  have hℓq : (ℓ : ℚ) ≤ 6 * (d : ℚ) := by exact_mod_cast hℓ
  have hq_eq : (q : ℚ) = 288 * (d : ℚ) ^ 3 + 1 := by exact_mod_cast hq_def
  have hd2_sqq : (4 : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
  have hd3q : 2 * (d : ℚ) ^ 2 ≤ (d : ℚ) ^ 3 := by
    have : (d : ℚ) ^ 3 = (d : ℚ) * (d : ℚ) ^ 2 := by ring
    nlinarith
  have hBpkq : (B_pk : ℚ) = 2 * (d : ℚ) + 1 := by exact_mod_cast hBpk
  have hBK : (((d * 1 + 3) / 2 : ℕ) : ℚ) ≤ ((d : ℚ) + 3) / 2 := by
    have hdiv : 2 * ((d * 1 + 3) / 2) ≤ d + 3 := by omega
    have hdivq : (2 : ℚ) * (((d * 1 + 3) / 2 : ℕ) : ℚ) ≤ (d : ℚ) + 3 := by exact_mod_cast hdiv
    linarith
  have hfrac : (3 : ℚ) / (q : ℚ) * ((d : ℚ) * (B_pk : ℚ) * (B_pk : ℚ)) ≤ 1 := by
    have hq_pos : (0 : ℚ) < (q : ℚ) := by nlinarith
    have hpoly : (d : ℚ) * (B_pk : ℚ) * (B_pk : ℚ) =
        4 * (d : ℚ) ^ 3 + 4 * (d : ℚ) ^ 2 + (d : ℚ) := by rw [hBpkq]; ring
    rw [div_mul_eq_mul_div, div_le_one hq_pos, hpoly]
    nlinarith
  have ht1 : (d : ℚ) * (3 * (((d * 1 + 3) / 2 : ℕ) : ℚ) + 2) * ((B_pk : ℚ) + (B_pk : ℚ)) ≤
      6 * (d : ℚ) ^ 3 + 29 * (d : ℚ) ^ 2 + 13 * (d : ℚ) := by
    have hlin : (d : ℚ) * (3 * (((d * 1 + 3) / 2 : ℕ) : ℚ) + 2) ≤
        (d : ℚ) * ((3 * (d : ℚ) + 13) / 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hlin (show (0 : ℚ) ≤ (B_pk : ℚ) + (B_pk : ℚ) by
      nlinarith)
    refine hmul.trans_eq ?_
    rw [hBpkq]
    ring
  dsimp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  rw [h2b, hmod]
  push_cast
  nlinarith

-- Positive witness (BFV and BGV fresh, relinearized-multiplication, and automorphism key-switch
-- noise-budget inequalities across all `κ : ℕ`): for `{0, 1}` secrets/errors (`B = 1`),
-- plaintext modulus `t = 3`, and `b = 1`, `ℓ = (q κ).size`, `witParamFamily` satisfies the exact
-- decryption guards of `bfv_decrypt_encryptDet`, `bgv_decrypt_encryptDet`, `BFV.decrypt_mul`,
-- `BGV.mul_correct`, `BFV.decrypt_automorphKeySwitch`, and `BGV.automorphKeySwitch_correct`.
private example (κ : ℕ) :
    let d := (witParamFamily 1).d κ
    let q := (witParamFamily 1).q κ
    let b := 1
    let ℓ := q.size
    let B_pk := pkNoiseBound d 1 1 1 1
    let B_bgv := 3 / 2 + 3 * B_pk
    2 * (3 * B_pk + (q % 3) * (3 - 1)) < q ∧
    2 * (3 / 2 + 3 * B_pk) < q ∧
    2 * ((3 : ℚ) * (BFV.tensorNoiseBound d 3 q 1 B_pk B_pk +
      ((ℓ * d * (2 ^ b - 1) * 1 : ℕ) : ℚ)) +
      ((q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) < (q : ℚ) ∧
    2 * (d * B_bgv * B_bgv + 3 * ℓ * d * (2 ^ b - 1) * 1) < q ∧
    2 * (3 * (B_pk + ℓ * d * (2 ^ b - 1) * 1 + q % 3) + (q % 3) * (3 - 1)) < q ∧
    2 * (B_bgv + 3 * ℓ * d * (2 ^ b - 1) * 1) < q :=
  witParam_noiseBudgets (2 ^ Nat.size (κ + 1)) (by have := (witParam_deg_bounds κ).1; omega)

private noncomputable def badSmallParamFamily (ηVal : ℕ) : Family where
  d _ := 1
  q _ := 5
  η _ := ηVal
  sampleS _ := OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)
  sampleEPk _ := OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)
  sampleU _ := OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)
  sampleE0 _ := OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)
  sampleE1 _ := OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)

private def smallBinPred (ab : List (List ℕ) × List (List ℕ)) : Bool :=
  let a := (ab.1.headD []).headD 0
  let b := (ab.2.headD []).headD 0
  decide (b = 0 ∨ b = 1 ∨ b = a ∨ b = (a + 1) % 5)

private def smallBinDistinguisher (_ : ℕ) (w : List Bool) : ProbComp Bool :=
  pure (smallBinPred (decodeRLWEBatchResidues 1 1 w))

private abbrev SmallSample : Type :=
  Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 5) × (Fin 1 → Fin 1 → ZMod 5)

private theorem smallBinDistinguisher_encode (κ : ℕ) (p : SmallSample) :
    smallBinDistinguisher κ (ModuleLWE.encodeSample p) =
      pure (smallBinPred ([[(p.1 0 0 0).val]], [[(p.2 0 0).val]])) := by
  have henc : ModuleLWE.encodeSample p =
      encodeRLWEBatch (fun _ : Fin 1 => pairToCtEquiv 1 5 p) := rfl
  simp only [smallBinDistinguisher, henc, decodeRLWEBatchResidues_encodeRLWEBatch,
    List.ofFn_succ, List.ofFn_zero, polyResidues, pairToCtEquiv_apply, Fin.isValue]

private def smallSampleEquiv : (ZMod 5 × ZMod 5) ≃ SmallSample where
  toFun p := (Matrix.of fun _ _ _ => p.1, fun _ _ => p.2)
  invFun p := (p.1 0 0 0, p.2 0 0)
  left_inv _ := rfl
  right_inv := fun ⟨A, b⟩ => Prod.ext (by ext i j k; fin_cases i; fin_cases j; fin_cases k; rfl)
    (by ext i j; fin_cases i; fin_cases j; rfl)

private theorem not_decisionModuleLWEWith_badSmall (ηVal : ℕ) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1)
      (badSmallParamFamily ηVal).d (badSmallParamFamily ηVal).q
      (badSmallParamFamily ηVal).secretLaw (badSmallParamFamily ηVal).pkErrorLaw := by
  intro hlwe
  let F := badSmallParamFamily ηVal
  have hppt : IsPPT encBool smallBinDistinguisher := by
    realize_ppt [smallBinDistinguisher, smallBinPred]
  have hrep : ProbComp.eval (OracleComp.replicate 1 (ProbComp.sampleModNat 1 2)) =
      (PMF.uniformOfFintype (Fin (2 ^ 1))).map (fun k => [k.val % 2]) := by
    simp only [OracleComp.replicate, List.replicate_one, List.mapM_cons, List.mapM_nil, pmf_norm,
      ProbComp.eval_sampleModNat, Function.comp_def]
    rfl
  have hcheck (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 5)) (k1 k2 : Fin (2 ^ 1)) :
      smallBinPred ([[(A 0 0 0).val]], [[(ModuleLWE.sample A
        (fun _ => (decodePolyResidues 1 5 [k1.val % 2]).coeffs)
        (fun _ => (decodePolyResidues 1 5 [k2.val % 2]).coeffs) 0 0).val]]) = true := by
    let v (k : Fin (2 ^ 1)) : Fin 1 → Fin 1 → ZMod 5 :=
      fun _ => (decodePolyResidues 1 5 [k.val % 2]).coeffs
    have hbody : ModuleLWE.sample A (v k1) (v k2) 0 0 =
        A 0 0 0 * ((k1.val % 2 : ℕ) : ZMod 5) + ((k2.val % 2 : ℕ) : ZMod 5) := by
      have h := congrArg (fun p => p.coeffs 0) (ofCoeffs_sample_one A (v k1) (v k2))
      simpa only [v, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add, Negacyclic.coeffs_mul,
        Pi.add_apply, negacyclicMul, Matrix.mulVec, dotProduct, Fin.sum_univ_one, rotMatrix,
        Matrix.of_apply, Fin.val_zero, le_refl, ↓reduceDIte, Nat.sub_zero, decodePolyResidues,
        List.getD_cons_zero, Fin.mk_zero] using h
    change smallBinPred ([[(A 0 0 0).val]], [[(ModuleLWE.sample A (v k1) (v k2) 0 0).val]]) = true
    rw [hbody]
    generalize A 0 0 0 = a0
    fin_cases a0 <;> fin_cases k1 <;> fin_cases k2 <;> decide
  have hreal (κ : ℕ) : distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1)
      F.d F.q F.secretLaw F.pkErrorLaw κ) (smallBinDistinguisher κ) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw,
      Family.secretLaw, Family.pkErrorLaw, Family.rankOneLaw, F, badSmallParamFamily, hrep,
      pmf_norm, smallBinDistinguisher_encode, ProbComp.eval_pure, Function.comp_def, hcheck,
      PMF.bind_const]
  have hideal (κ : ℕ) : (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1)
      F.d F.q κ) (smallBinDistinguisher κ)) true = (16 : ENNReal) / 25 := by
    have h1 : distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        (smallBinDistinguisher κ) = (PMF.uniformOfFintype SmallSample).bind fun x =>
          ProbComp.eval (smallBinDistinguisher κ (ModuleLWE.encodeSample x)) := by
      simp only [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble, F, badSmallParamFamily,
        pmf_norm]
      rfl
    rw [h1, ← PMF.uniformOfFintype_map_equiv smallSampleEquiv, PMF.bind_map]
    simp only [Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      smallBinDistinguisher_encode, ProbComp.eval_pure, PMF.pure_apply, Fintype.card_prod,
      ZMod.card, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun x : ZMod 5 × ZMod 5 =>
        true = smallBinPred ([[((smallSampleEquiv x).1 0 0 0).val]],
          [[((smallSampleEquiv x).2 0 0).val]])).card = 16 by decide, div_eq_mul_inv]
    norm_num
  refine not_negligible_const (c := (9 / 25 : ℝ≥0)) (by norm_num)
    ((hlwe.encoded smallBinDistinguisher hppt).congr fun κ => ?_)
  dsimp only
  rw [hreal κ, Game.advantage_comm, Game.advantage_pure_true, Game.failProbability_eq,
    Game.succProbability, hideal κ, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_ofNat]
  apply NNReal.eq
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

-- Negative witness (refuting `BFV.CircularSecure` and `BGV.CircularSecure` on odd degree `d = 1`
-- and small modulus `q = 5` with `{0, 1}` samplers, plus documenting the gadget-coverage,
-- fresh decryption-budget, and coprimality failures of the naive `d = κ + 1`, `q = 6 * κ + 5`
-- schedule).
private example :
    let Fbfv := badSmallParamFamily 1
    let Fbgv := badSmallParamFamily 3
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun _ => 2
    let k : ℕ → ℕ := fun _ => 3
    ¬ BFV.CircularSecure Fbfv.d Fbfv.q b ℓ Fbfv.secretLaw Fbfv.pkErrorLaw ∧
    ¬ BGV.CircularSecure Fbgv.d Fbgv.q Fbgv.η b ℓ k (fun _ => ⟨1, rfl⟩)
        Fbgv.secretLaw Fbgv.pkErrorLaw ∧
    ¬ (5 ≤ 2 ^ (2 * 1)) ∧
    ¬ (2 * (3 / 2 + 3 * pkNoiseBound 1 1 1 1 1) < 5) ∧
    ¬ (2 * (3 * pkNoiseBound 1 1 1 1 1 + (5 % 3) * (3 - 1)) < 5) ∧
    ¬ Nat.Coprime 3 (2 + 1) := by
  intro Fbfv Fbgv b ℓ k
  refine ⟨fun hcirc => not_decisionModuleLWEWith_badSmall 1 ?_,
    fun hcirc => not_decisionModuleLWEWith_badSmall 3 hcirc.decisionModuleLWEWith,
    by decide, by decide, by decide, by decide⟩
  rw [decisionModuleLWEWith_iff_encoded]
  let proj : List Bool → List Bool := fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2
  have hproj : ComputableInPolyTime (fun p : ℕ × List Bool => proj p.2)
      (encProd encUnary encBits) encBits := by realize_ppt [proj]
  have hmap := hcirc.map (f := fun _ => proj) hproj
  convert hmap using 1
  · funext κ
    unfold BFV.circularRealEnsemble ModuleLWE.realEnsemble ModuleLWE.sampleLaw
    simp only [proj, BFV.encodeRelinAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]
    rfl
  · funext κ
    unfold BFV.circularIdealEnsemble ModuleLWE.uniformEnsemble
    simp only [proj, BFV.encodeRelinAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]
    rfl

end Cslib.Crypto.RLWE.PublicKey
