/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.TFHE
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphicNoise
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Key Encodings, Laws, and Uniform PPT Key Generation for Automorphic TFHE

Shared canonical encodings, ideal uniform key laws, word-to-PMF decoders, residue-list
formatters, uniform strict PPT key generators (`automorphicTFHEKeyGenWithEvalKeys`,
`windowedAutomorphicTFHEKeyGenWithEvalKeys`), statistical-closeness bridges, and real base
ensembles supporting `CslibFrontier/Crypto/Computational/RLWE/PublicKey/TFHEAutomorphic.lean`
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013],
[LyubashevskyPeikertRegev2010]; Lee et al., IACR ePrint 2022/198).

## Scope

* Provides key-generation algorithms, exact joint distribution semantics, `(pk, s)`-marginal
  preservation, uniform strict PPT certificates, and `CloseTo` bridges consumed by
  `CslibFrontier/Crypto/Computational/RLWE/PublicKey/TFHEAutomorphic.lean`.
* Unary `encUnary` is used for `F.d`, `n`, `ℓ_g`, `ℓ_ak`, `ℓ_ks`, and `w` (so `d = 2 ^ m` restricts
  `m` to logarithmic growth); `F.q`, `b_g`, `b_ak`, `b_ks`, and `s_in` entries (`encIntBin`) are
  binary. No hardness assumption is introduced.

Registered under `public-key-tfhe-automorphic-keygen` in
`CslibFrontierResults.Entries.PublicKeyTFHEAutomorphic`.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.encodeAutEvalKey`,
  `Cslib.Crypto.RLWE.PublicKey.encodeWindowedAutEvalKey`
* `Cslib.Crypto.RLWE.PublicKey.uniformAutEvalKeyLaw`,
  `Cslib.Crypto.RLWE.PublicKey.uniformWindowedAutEvalKeyLaw`
* `Cslib.Crypto.RLWE.PublicKey.sInIntLawOfSample`,
  `Cslib.Crypto.RLWE.PublicKey.akPairErrLawOfSample`,
  `Cslib.Crypto.RLWE.PublicKey.akPolyErrLawOfSample`
* `Cslib.Crypto.RLWE.PublicKey.automorphicTFHEKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.windowedAutomorphicTFHEKeyGenWithEvalKeys`
* `Cslib.Crypto.RLWE.PublicKey.autRealBaseEnsemble`,
  `Cslib.Crypto.RLWE.PublicKey.windowedAutRealBaseEnsemble`

## Main results

* `Cslib.Crypto.RLWE.PublicKey.eval_automorphicTFHEKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.automorphicTFHEKeyGenWithEvalKeys_map_pk_sk`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_automorphicTFHEKeyGenWithEvalKeys`
* `Cslib.Crypto.RLWE.PublicKey.eval_windowedAutomorphicTFHEKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.windowedAutomorphicTFHEKeyGenWithEvalKeys_map_pk_sk`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_windowedAutomorphicTFHEKeyGenWithEvalKeys`
* `Cslib.Crypto.RLWE.PublicKey.closeTo_uniformKSKRes_rep`,
  `Cslib.Crypto.RLWE.PublicKey.closeTo_autKSK_one`,
  `Cslib.Crypto.RLWE.PublicKey.closeTo_autKSK_pi`,
  `Cslib.Crypto.RLWE.PublicKey.closeTo_uniform_evalKey_pair`

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.TFHE Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped BigOperators NNReal ENNReal

/-! ### 1. Canonical Key Encodings, Laws, and Decoders -/

/-- Canonical bitstring encoding of `AutEvalKey` as `((bk, (ak5, akNeg)), ksk)`. -/
@[expose] def encodeAutEvalKey {m n q ℓ_g ℓ_ak ℓ_ks : ℕ}
    (ek : AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) : List Bool :=
  encProd (encProd (encList encNat)
      (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues)) (encList encNat)
    ((encBkResidues ek.abk.bk, (kskResidues ek.abk.ak5, kskResidues ek.abk.akNeg)),
      encKskResidues ek.ksk)

/-- Canonical bitstring encoding of `(wbk, ksk)` as `((bk, (akList, akNeg)), ksk)`. -/
@[expose] def encodeWindowedAutEvalKey {w m n q ℓ_g ℓ_ak ℓ_ks : ℕ}
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) :
    List Bool :=
  encProd (encProd (encList encNat)
      (encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues)) (encList encNat)
    ((encBkResidues wbk.bk, (kskFamilyResidues wbk.ak, kskResidues wbk.akNeg)),
      encKskResidues ksk)

/-- Exact uniform distribution over `AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks`. -/
@[expose] noncomputable def uniformAutEvalKeyLaw (m n q ℓ_g ℓ_ak ℓ_ks : ℕ) [NeZero q] :
    PMF (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) := do
  let bk ← (PMF.uniformOfFintype (Fin (bkResidueCount (2 ^ m) n ℓ_g) → ZMod q)).map
    (bkVectorEquiv (2 ^ m) n q ℓ_g).symm
  let ak5 ← uniformKSK (2 ^ m) q ℓ_ak
  let akNeg ← uniformKSK (2 ^ m) q ℓ_ak
  let ksk ← (PMF.uniformOfFintype (Fin (kskResidueCount (2 ^ m) n ℓ_ks) → ZMod q)).map
    (kskVectorEquiv (2 ^ m) n q ℓ_ks).symm
  pure ⟨⟨bk, ak5, akNeg⟩, ksk⟩

/-- Exact uniform distribution over `(WindowedAutBootKey w m q ℓ_g ℓ_ak n, LWEKeySwitchKey ...)`. -/
@[expose] noncomputable def uniformWindowedAutEvalKeyLaw (w m n q ℓ_g ℓ_ak ℓ_ks : ℕ) [NeZero q] :
    PMF (WindowedAutBootKey w m q ℓ_g ℓ_ak n × LWEKeySwitchKey (2 ^ m) n q ℓ_ks) := do
  let bk ← (PMF.uniformOfFintype (Fin (bkResidueCount (2 ^ m) n ℓ_g) → ZMod q)).map
    (bkVectorEquiv (2 ^ m) n q ℓ_g).symm
  let ak ← Probability.PMF.pi fun _ : Fin w => uniformKSK (2 ^ m) q ℓ_ak
  let akNeg ← uniformKSK (2 ^ m) q ℓ_ak
  let ksk ← (PMF.uniformOfFintype (Fin (kskResidueCount (2 ^ m) n ℓ_ks) → ZMod q)).map
    (kskVectorEquiv (2 ^ m) n q ℓ_ks).symm
  pure (⟨bk, ak, akNeg⟩, ksk)

/-- Integer LWE secret law decoded from a `List ℤ` sampler via `List.getD`. -/
@[expose] noncomputable def sInIntLawOfSample (n : ℕ → ℕ) (sampleSIn : ℕ → ProbComp (List ℤ))
    (κ : ℕ) : PMF (Fin (n κ) → ℤ) :=
  (ProbComp.eval (sampleSIn κ)).map fun l i => l.getD i.val 0

/-- Joint automorphism-key error law for `AutBootKey` decoded via `centerLiftPoly`. -/
@[expose] noncomputable def akPairErrLawOfSample (d q ℓ_ak : ℕ → ℕ)
    (sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))) (κ : ℕ) :
    PMF ((Fin (ℓ_ak κ) → Negacyclic ℤ (d κ)) × (Fin (ℓ_ak κ) → Negacyclic ℤ (d κ))) :=
  (ProbComp.eval (sampleAkErr κ)).map fun p =>
    (fun j => centerLiftPoly (decodePolyResidues (d κ) (q κ) (p.1.getD j.val [])),
      fun j => centerLiftPoly (decodePolyResidues (d κ) (q κ) (p.2.getD j.val [])))

/-- Per-entry RLWE automorphism-key error polynomial law decoded from a `List ℕ` sampler. -/
@[expose] noncomputable def akPolyErrLawOfSample (d q : ℕ → ℕ)
    (sampleAkErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) : PMF (Negacyclic ℤ (d κ)) :=
  (ProbComp.eval (sampleAkErr κ)).map fun l => centerLiftPoly (decodePolyResidues (d κ) (q κ) l)

/-- Real `(evk, pk)` ensemble paired with a real rank-`1` RLWE sample for automorphic TFHE. -/
@[expose] noncomputable def autRealBaseEnsemble (F : Family)
    (m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ) (hm : ∀ κ, F.d κ = 2 ^ m κ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) : PMF (List Bool) := do
  let s_in ← sInIntLawOfSample n sampleSIn κ
  let s_vec ← F.secretLaw κ
  let S : Negacyclic (ZMod (F.q κ)) (2 ^ m κ) :=
    Negacyclic.ofCoeffs fun i => s_vec 0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hm κ).symm⟩
  let ek ← autEvalKeyLaw (b_g κ) (b_ak κ) (b_ks κ) S s_in
    (bkErrLawOfSample (fun κ => 2 ^ m κ) F.q n ℓ_g sampleBkErr κ)
    (akPairErrLawOfSample (fun κ => 2 ^ m κ) F.q ℓ_ak sampleAkErr κ)
    (kskErrLawOfSample (fun κ => 2 ^ m κ) F.q ℓ_ks sampleKskErr κ)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))
  let e ← F.pkErrorLaw κ
  pure (encProd encBits encBits (encodeAutEvalKey ek,
    ModuleLWE.encodeSample (A, ModuleLWE.sample A s_vec e)))

/-- Real `(evk, pk)` ensemble paired with a real rank-`1` RLWE sample for windowed-automorphic
TFHE. -/
@[expose] noncomputable def windowedAutRealBaseEnsemble (F : Family)
    (w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ) (hm : ∀ κ, F.d κ = 2 ^ m κ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    PMF (List Bool) := do
  let s_in ← sInIntLawOfSample n sampleSIn κ
  let s_vec ← F.secretLaw κ
  let S : Negacyclic (ZMod (F.q κ)) (2 ^ m κ) :=
    Negacyclic.ofCoeffs fun i => s_vec 0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hm κ).symm⟩
  let wbk ← windowedAutBootKeyLaw (w := w κ) (ℓ_ak κ) (b_g κ) (b_ak κ) S s_in
    (bkErrLawOfSample (fun κ => 2 ^ m κ) F.q n ℓ_g sampleBkErr κ)
    (fun _ => akPolyErrLawOfSample (fun κ => 2 ^ m κ) F.q sampleAkErr κ)
    (akPolyErrLawOfSample (fun κ => 2 ^ m κ) F.q sampleAkNegErr κ)
  let ksk ← lweKskLaw (b_ks κ) (fun i => (s_in i : ZMod (F.q κ))) S.coeffs
    (kskErrLawOfSample (fun κ => 2 ^ m κ) F.q ℓ_ks sampleKskErr κ)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))
  let e ← F.pkErrorLaw κ
  pure (encProd encBits encBits (encodeWindowedAutEvalKey wbk ksk,
    ModuleLWE.encodeSample (A, ModuleLWE.sample A s_vec e)))

/-! ### 2. Shared Formatters and Equational/PPT Lemmas -/

private def formatMonoBkRes (d n q b_g ℓ : ℕ) (sInList : List ℤ) (sRes rawA0 rawA1 : List ℕ)
    (e0List e1List : List (List ℕ)) : List ℕ :=
  let sP := padResidues d q sRes
  let oneP := padResidues d q [1]
  ((List.range n).map fun i =>
    let e := (sInList.getD i 0 % ((2 * d : ℕ) : ℤ)).toNat
    let m1 := monomialMulResidues d q e oneP
    let m0 := subResidues q (List.replicate d 0) (monomialMulResidues d q e sP)
    formatRGSWRowRes d q b_g ℓ sRes m0 rawA0 e0List (i * ℓ) ++
      formatRGSWRowRes d q b_g ℓ sRes m1 rawA1 e1List (i * ℓ)).flatten

private theorem formatMonoBkRes_eq {d n q : ℕ} [NeZero q] (b_g ℓ : ℕ)
    (sInList : List ℤ) (sRes rawA0 rawA1 : List ℕ) (e0List e1List : List (List ℕ)) :
    formatMonoBkRes d n q b_g ℓ sInList sRes rawA0 rawA1 e0List e1List =
      encBkResidues (d := d) (n := n) (q := q) (ℓ := ℓ) (fun i =>
        rgswEncrypt b_g (decodePolyResidues d q sRes)
          (negacyclicMonomial (sInList.getD i.val 0 : ZMod (2 * d)).val)
          (fun j : Fin ℓ => decodePolyResidues d q ((rawA0.drop ((i.val * ℓ + j.val) * d)).take d))
          (fun j : Fin ℓ => decodePolyResidues d q ((rawA1.drop ((i.val * ℓ + j.val) * d)).take d))
          (fun j : Fin ℓ => centerLiftPoly (decodePolyResidues d q
            (e0List.getD (i.val * ℓ + j.val) [])))
          (fun j : Fin ℓ => centerLiftPoly (decodePolyResidues d q
            (e1List.getD (i.val * ℓ + j.val) [])))) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [formatMonoBkRes, formatRGSWRowRes, padResidues, mulAddRes, addResidues, scaleResidues,
      encBkResidues, bkResidueCount]
  have h1 : padResidues d q [1] = polyResidues (1 : Negacyclic (ZMod q) d).coeffs := by
    rw [padResidues_eq_polyResidues]
    refine congrArg (fun p : Negacyclic (ZMod q) d => polyResidues p.coeffs) (Negacyclic.ext ?_)
    funext c
    simp only [decodePolyResidues, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
    cases c.val <;> simp
  let gBk (i : Fin n) (s : Fin 2) (j : Fin ℓ) (m : Fin 2) (c : Fin d) :=
    let a := decodePolyResidues d q
      (((if s = 0 then rawA0 else rawA1).drop ((i.val * ℓ + j.val) * d)).take d)
    let eP := centerLiftPoly (decodePolyResidues d q
      ((if s = 0 then e0List else e1List).getD (i.val * ℓ + j.val) []))
    let pay := (if s = 0 then -decodePolyResidues d q sRes else 1) *
      negacyclicMonomial (sInList.getD i.val 0 : ZMod (2 * d)).val
    ((if m = 0 then a
      else a * decodePolyResidues d q sRes + (2 ^ (j.val * b_g) : ZMod q) • pay +
        castPoly eP).coeffs c).val
  have hstep (i : Fin n) :
      let e := (sInList.getD i.val 0 % ((2 * d : ℕ) : ℤ)).toNat
      let m1 := monomialMulResidues d q e (padResidues d q [1])
      let m0 := subResidues q (List.replicate d 0)
        (monomialMulResidues d q e (padResidues d q sRes))
      formatRGSWRowRes d q b_g ℓ sRes m0 rawA0 e0List (i.val * ℓ) ++
        formatRGSWRowRes d q b_g ℓ sRes m1 rawA1 e1List (i.val * ℓ) =
        (List.ofFn fun s : Fin 2 => List.ofFn fun idx : Fin (ℓ * (2 * d)) =>
          let p := (finProdFinEquiv (m := ℓ) (n := 2 * d)).symm idx
          let q' := (finProdFinEquiv (m := 2) (n := d)).symm p.2
          gBk i s p.1 q'.1 q'.2).flatten := by
    dsimp only [gBk]
    have : NeZero (2 * d) := ⟨by omega⟩
    rw [ZMod.toNat_emod_eq_val, h1, padResidues_eq_polyResidues, monomialMulResidues_eq,
      monomialMulResidues_eq, Cslib.Crypto.RLWE.negResidues_polyResidues, mul_one,
      formatRGSWRowRes_eq, formatRGSWRowRes_eq, decodePolyResidues_polyResidues,
      decodePolyResidues_polyResidues,
      show ∀ a b : Negacyclic (ZMod q) d, ({ coeffs := -(a * b).coeffs } :
          Negacyclic (ZMod q) d) = (-b) * a from fun a b => Negacyclic.ext (by
        rw [← Negacyclic.coeffs_neg, mul_comm a b, ← neg_mul]),
      List.map_range_eq_ofFn, rgswRowPairList_eq, List.map_range_eq_ofFn, rgswRowPairList_eq,
      show ∀ u v : Fin (ℓ * (2 * d)) → ℕ, List.ofFn u ++ List.ofFn v = (List.ofFn fun
        s : Fin 2 => List.ofFn fun x => if s = 0 then u x else v x).flatten from fun _ _ => by simp]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun s =>
      congrArg List.ofFn (funext fun idx => ?_)))
    fin_cases s <;> by_cases hq' : (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1 = 0
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, ite_eq_left hq']
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, ite_eq_right hq', castPoly_centerLiftPoly]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, ite_eq_left hq']
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, ite_eq_right hq',
        castPoly_centerLiftPoly, one_mul]
  simp only [formatMonoBkRes, List.map_range_eq_ofFn, hstep]
  refine @bkPairFlatten_eq_encBkResidues d n q ℓ _ gBk fun i s j m c => ?_
  simp only [bkVectorEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, gBk]
  fin_cases s <;> fin_cases m <;>
    simp [rgswEncrypt_maskPart, rgswEncrypt_bodyPart, castPoly_centerLiftPoly, negacyclicMul_comm]

private theorem computableInPolyTime_formatMonoBkRes {α : Type} {enc : α ↪ List Bool}
    {d n q b_g ℓ : α → ℕ} {sInList : α → List ℤ} {sRes rawA0 rawA1 : α → List ℕ}
    {e0List e1List : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hsIn : ComputableInPolyTime sInList enc (encList encIntBin))
    (hs : ComputableInPolyTime sRes enc (encList encNat))
    (hr0 : ComputableInPolyTime rawA0 enc (encList encNat))
    (hr1 : ComputableInPolyTime rawA1 enc (encList encNat))
    (he0 : ComputableInPolyTime e0List enc (encList (encList encNat)))
    (he1 : ComputableInPolyTime e1List enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => formatMonoBkRes (d x) (n x) (q x) (b_g x) (ℓ x) (sInList x)
      (sRes x) (rawA0 x) (rawA1 x) (e0List x) (e1List x)) enc (encList encNat) := by
  let ep := encProd enc encUnary
  let fst := ComputableInPolyTime.fst enc encUnary
  have hd' := hd.comp fst
  have hq' := hq.comp fst
  have _ := hs.comp fst
  have hsVal := ComputableInPolyTime.listGetDWithInput (hsIn.comp fst)
    (ComputableInPolyTime.snd enc encUnary) 0
  have h2d := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd'))
  have he := ComputableInPolyTime.intBin_emodNat' hsVal h2d
  have hm1 := computableInPolyTime_monomialMulResidues hd' hq' he
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => padResidues (d p.1) (q p.1) [1])
      ep (encList encNat))
  have hms := computableInPolyTime_monomialMulResidues hd' hq' he
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => padResidues (d p.1) (q p.1) (sRes p.1))
      ep (encList encNat))
  let m0 (p : α × ℕ) := subResidues (q p.1) (List.replicate (d p.1) 0)
    (monomialMulResidues (d p.1) (q p.1)
      ((sInList p.1).getD p.2 0 % ((2 * d p.1 : ℕ) : ℤ)).toNat
      (padResidues (d p.1) (q p.1) (sRes p.1)))
  let m1 (p : α × ℕ) := monomialMulResidues (d p.1) (q p.1)
    ((sInList p.1).getD p.2 0 % ((2 * d p.1 : ℕ) : ℤ)).toNat (padResidues (d p.1) (q p.1) [1])
  have hm0 : ComputableInPolyTime m0 ep (encList encNat) := by
    have _ : ComputableInPolyTime (fun p : α × ℕ => List.replicate (d p.1) 0) ep
        (encList encNat) := by realize_ppt
    realize_ppt [m0, subResidues]
  exact computableInPolyTime_formatBkLoop (m0 := m0) (m1 := m1)
    hd hn hq hb hℓ hs hr0 hr1 he0 he1 hm0 hm1

/-! ### 3. Word-Level Uniform Strict PPT Key Generation -/

/-- Word-level automorphic TFHE key generation returning `(encProd encBits encBits (evk, pk), sk)`
with integer `sIn : List ℤ`, monomial `bk`, Galois keys `ak5` and `akNeg`, integer-secret `ksk`,
and `η = 1` RLWE public key `pk`. -/
noncomputable def automorphicTFHEKeyGenWithEvalKeys (F : Family)
    (n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let d := F.d κ
  let q := F.q κ
  let sIn ← sampleSIn κ
  let s ← F.sampleS κ
  let rawA0 ← OracleComp.replicate (n κ * ℓ_g κ * d)
    (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q)
  let rawA1 ← OracleComp.replicate (n κ * ℓ_g κ * d)
    (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q)
  let bkErr ← sampleBkErr κ
  let rawA5 ← OracleComp.replicate (ℓ_ak κ * d)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q)
  let rawANeg ← OracleComp.replicate (ℓ_ak κ * d)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q)
  let akErr ← sampleAkErr κ
  let rawAKsk ← OracleComp.replicate (d * ℓ_ks κ * n κ)
    (ProbComp.sampleModNat (κ + d * ℓ_ks κ * n κ + q.size) q)
  let kskErr ← sampleKskErr κ
  let sPad := padResidues d q s
  let bkRes := formatMonoBkRes d (n κ) q (b_g κ) (ℓ_g κ) sIn s rawA0 rawA1 bkErr.1 bkErr.2
  let ak5Res := formatKSKRes d q 1 (b_ak κ) (ℓ_ak κ) s (galoisAutomorphResidues d q 5 sPad)
    rawA5 akErr.1
  let akNegRes := formatKSKRes d q 1 (b_ak κ) (ℓ_ak κ) s
    (galoisAutomorphResidues d q ((2 * d - 1) % (2 * d)) sPad) rawANeg akErr.2
  let kskRes := formatLWEKskRes d (n κ) q (b_ks κ) (ℓ_ks κ) (sIn.map fun z => (z % (q : ℤ)).toNat) s
    rawAKsk kskErr
  let evk := encProd (encProd (encList encNat)
      (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues)) (encList encNat)
    ((bkRes, (ak5Res, akNegRes)), kskRes)
  let pk ← Family.samplePKWord { F with η := fun _ => 1 } κ s
  return (encProd encBits encBits (evk, pk),
    encProd encBits encBits (encList encIntBin sIn, encList encNat s))

private theorem encodePK_congr_d {d₁ d₂ q : ℕ} (h : d₁ = d₂) (s' aL' e' : List ℕ) :
    encodeCiphertext (keyGenDet 1 (decodePolyResidues d₁ q s')
      (decodePolyResidues d₁ q aL') (decodePolyResidues d₁ q e')) =
    encodeCiphertext (keyGenDet 1 (decodePolyResidues d₂ q s')
      (decodePolyResidues d₂ q aL') (decodePolyResidues d₂ q e')) := by
  subst h
  rfl

private theorem intSecret_mod_cast_eq {n q : ℕ} [NeZero q] (sIn : List ℤ) :
    (fun i : Fin n => (((sIn.map fun z => (z % (q : ℤ)).toNat).getD i.val 0 : ℕ) : ZMod q)) =
      fun i : Fin n => (sIn.getD i.val 0 : ZMod q) :=
  funext fun i => by
    cases h : sIn[i.val]? <;> simp [List.getD_eq_getElem?_getD, h, ZMod.toNat_emod_eq_val]

/-- Joint `(epk, sk)` semantics of `automorphicTFHEKeyGenWithEvalKeys` when `F.d κ = 2 ^ m`. -/
theorem eval_automorphicTFHEKeyGenWithEvalKeys (F : Family) (n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ m : ℕ) (hm : F.d κ = 2 ^ m) :
    let d := 2 ^ m
    let q := F.q κ
    ProbComp.eval (automorphicTFHEKeyGenWithEvalKeys F n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleKskErr κ) = do
      let sIn ← ProbComp.eval (sampleSIn κ)
      let s_in : Fin (n κ) → ℤ := fun i => sIn.getD i.val 0
      let s ← ProbComp.eval (F.sampleS κ)
      let S := decodePolyResidues d q s
      let rawA0 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q))
      let rawA1 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q))
      let bkErr ← ProbComp.eval (sampleBkErr κ)
      let rawA5 ← ProbComp.eval (OracleComp.replicate (ℓ_ak κ * d)
        (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q))
      let rawANeg ← ProbComp.eval (OracleComp.replicate (ℓ_ak κ * d)
        (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q))
      let akErr ← ProbComp.eval (sampleAkErr κ)
      let rawAKsk ← ProbComp.eval (OracleComp.replicate (d * ℓ_ks κ * n κ)
        (ProbComp.sampleModNat (κ + d * ℓ_ks κ * n κ + q.size) q))
      let kskErr ← ProbComp.eval (sampleKskErr κ)
      let bk : Fin (n κ) → RGSWCiphertext d q (ℓ_g κ) := fun i =>
        rgswEncrypt (b_g κ) S (negacyclicMonomial (s_in i : ZMod (2 * d)).val)
          (fun j : Fin (ℓ_g κ) => decodePolyResidues d q
            ((rawA0.drop ((i.val * ℓ_g κ + j.val) * d)).take d))
          (fun j : Fin (ℓ_g κ) => decodePolyResidues d q
            ((rawA1.drop ((i.val * ℓ_g κ + j.val) * d)).take d))
          (fun j : Fin (ℓ_g κ) => centerLiftPoly (decodePolyResidues d q
            (bkErr.1.getD (i.val * ℓ_g κ + j.val) [])))
          (fun j : Fin (ℓ_g κ) => centerLiftPoly (decodePolyResidues d q
            (bkErr.2.getD (i.val * ℓ_g κ + j.val) [])))
      let ak5 : KeySwitchKey d q (ℓ_ak κ) := kskEncrypt (b_ak κ) S (galoisAutomorph 5 odd_five S)
        (fun j => decodePolyResidues d q ((rawA5.drop (j.val * d)).take d))
        (fun j => centerLiftPoly (decodePolyResidues d q (akErr.1.getD j.val [])))
      let akNeg : KeySwitchKey d q (ℓ_ak κ) := kskEncrypt (b_ak κ) S
        (galoisAutomorph (2 * d - 1) (odd_two_mul_two_pow_sub_one m) S)
        (fun j => decodePolyResidues d q ((rawANeg.drop (j.val * d)).take d))
        (fun j => centerLiftPoly (decodePolyResidues d q (akErr.2.getD j.val [])))
      let ksk : LWEKeySwitchKey d (n κ) q (ℓ_ks κ) := ⟨fun j r =>
        lweEncrypt (fun i => (s_in i : ZMod q))
          (fun k => ((rawAKsk.getD ((j.val * ℓ_ks κ + r.val) * n κ + k.val) 0 : ℕ) : ZMod q))
          (2 ^ (r.val * b_ks κ) * S.coeffs j +
            (valMinAbsResidue q (kskErr.getD (j.val * ℓ_ks κ + r.val) 0) : ZMod q))⟩
      let aL ← ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 S (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (encodeAutEvalKey ⟨⟨bk, ak5, akNeg⟩, ksk⟩, pk),
        encProd encBits encBits (encList encIntBin sIn, encList encNat s)) := by
  unfold automorphicTFHEKeyGenWithEvalKeys encodeAutEvalKey
  simp only [pmf_norm, Family.eval_samplePKWord, hm, formatMonoBkRes_eq, formatLWEKskRes_eq,
    formatKSKRes_eq_kskResidues, Nat.cast_one, one_smul, padResidues_eq_polyResidues,
    galoisAutomorphResidues_polyResidues 5 odd_five,
    galoisAutomorphResidues_mod_polyResidues (fun _ => NeZero.ne (F.q κ)) _
      (odd_two_mul_two_pow_sub_one m),
    decodePolyResidues_polyResidues, kskEncrypt, kskResidues, ctResidues, castPoly_centerLiftPoly]
  simp only [intSecret_mod_cast_eq]
  generalize encProd (encProd (encList encNat)
      (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues)) (encList encNat) = encE
  generalize encProd encBits encBits = encP
  generalize encBkResidues = encB
  generalize (fun {d q ℓ} (k : KeySwitchKey d q ℓ) => List.ofFn fun j : Fin ℓ =>
      (polyResidues (k.entries j).mask.coeffs, polyResidues (k.entries j).body.coeffs)) = encA
  generalize encKskResidues = encK
  simp only [encodePK_congr_d hm]

/-- Extracting `(pk, s)` from `automorphicTFHEKeyGenWithEvalKeys` yields `F.keyGen κ`. -/
theorem automorphicTFHEKeyGenWithEvalKeys_map_pk_sk
    (F : Family) (n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ)
    (hη : F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) :
    (ProbComp.eval (automorphicTFHEKeyGenWithEvalKeys F n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleKskErr κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2,
        ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2)) = ProbComp.eval (F.keyGen κ) := by
  unfold automorphicTFHEKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, Decoder.decode_enc, PMF.bind_const, Family.eval_samplePKWord]
  by_cases hd0 : F.d κ = 0
  · simp only [show ∀ (S a e : Negacyclic (ZMod (F.q κ)) (F.d κ)),
      keyGenDet 1 S a e = keyGenDet (F.η κ) S a e from fun _ _ _ =>
        Ciphertext.ext rfl (Negacyclic.ext (funext fun i => (hd0 ▸ i).elim0))]
    pmf_swap
  · simp only [keyGenDet, Nat.cast_one, hη hd0]
    pmf_swap

private theorem isPPTOn_autCommonDraws
    {F : Family} {n ℓ_g : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hSIn : IsPPTOn encUnary (encList encIntBin) sampleSIn)
    (hBkErr : IsPPTOn encUnary encBkErrResidues sampleBkErr) :
    IsPPTOn encUnary (encProd (encProd (encProd (encProd (encList encIntBin) (encList encNat))
        (encList encNat)) (encList encNat)) encBkErrResidues) (fun κ => do
      let sIn ← sampleSIn κ
      let s ← F.sampleS κ
      let r0 ← OracleComp.replicate (n κ * ℓ_g κ * F.d κ)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * F.d κ + (F.q κ).size) (F.q κ))
      let r1 ← OracleComp.replicate (n κ * ℓ_g κ * F.d κ)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * F.d κ + (F.q κ).size) (F.q κ))
      let bkE ← sampleBkErr κ
      pure ((((sIn, s), r0), r1), bkE)) := by
  have hcBk : ComputableInPolyTime (fun κ => n κ * ℓ_g κ * F.d κ) encUnary encUnary := by
    realize_ppt
  have hbits : ComputableInPolyTime (fun κ => κ + n κ * ℓ_g κ * F.d κ + (F.q κ).size)
      encUnary encUnary := by
    have _ := ComputableInPolyTime.binary_size.comp hq
    realize_ppt
  have hrBk := (isPPTOn_sampleModNat hbits hq).replicate hcBk
  exact ((((hSIn.prod_indep hS).prod_indep hrBk).prod_indep hrBk).prod_indep hBkErr).congr fun κ =>
    by simp [bind_assoc]

private theorem comput_toBits {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun a => e a) e encBits := .of_eq fun _ => rfl

private theorem isPPTOn_autModDraws {F : Family} {c : ℕ → ℕ}
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hc : ComputableInPolyTime c encUnary encUnary) :
    IsPPTOn encUnary (encList encNat) fun κ =>
      OracleComp.replicate (c κ) (ProbComp.sampleModNat (κ + c κ + (F.q κ).size) (F.q κ)) := by
  have hbits : ComputableInPolyTime (fun κ => κ + c κ + (F.q κ).size) encUnary encUnary := by
    have _ := ComputableInPolyTime.binary_size.comp hq
    realize_ppt
  exact (isPPTOn_sampleModNat hbits hq).replicate hc

private theorem comput_autEvalKeyPack {α βAk : Type} {eAll : α ↪ List Bool}
    {eAk : βAk ↪ List Bool} {F : Family} {n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ}
    {fκ : α → ℕ} {fsIn : α → List ℤ} {fs fr0 fr1 frN frk fke : α → List ℕ}
    {fbk : α → List (List ℕ) × List (List ℕ)} {feN : α → List (List ℕ)}
    {fAk : α → βAk} {fpk : α → List Bool}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hbg : ComputableInPolyTime b_g encUnary encNat)
    (hbak : ComputableInPolyTime b_ak encUnary encNat)
    (hbks : ComputableInPolyTime b_ks encUnary encNat)
    (hκ : ComputableInPolyTime fκ eAll encUnary)
    (hsIn : ComputableInPolyTime fsIn eAll (encList encIntBin))
    (hs : ComputableInPolyTime fs eAll (encList encNat))
    (hr0 : ComputableInPolyTime fr0 eAll (encList encNat))
    (hr1 : ComputableInPolyTime fr1 eAll (encList encNat))
    (hbk : ComputableInPolyTime fbk eAll encBkErrResidues)
    (hrN : ComputableInPolyTime frN eAll (encList encNat))
    (heN : ComputableInPolyTime feN eAll (encList (encList encNat)))
    (hrk : ComputableInPolyTime frk eAll (encList encNat))
    (hke : ComputableInPolyTime fke eAll (encList encNat))
    (hpkO : ComputableInPolyTime fpk eAll encBits)
    (hsPad : ComputableInPolyTime (fun a => padResidues (F.d (fκ a)) (F.q (fκ a)) (fs a))
      eAll (encList encNat))
    (hak : ComputableInPolyTime fAk eAll eAk) :
    ComputableInPolyTime (fun a =>
      let κ := fκ a
      let d := F.d κ
      let q := F.q κ
      let bkR := formatMonoBkRes d (n κ) q (b_g κ) (ℓ_g κ) (fsIn a) (fs a) (fr0 a) (fr1 a)
        (fbk a).1 (fbk a).2
      let akNR := formatKSKRes d q 1 (b_ak κ) (ℓ_ak κ) (fs a)
        (galoisAutomorphResidues d q ((2 * d - 1) % (2 * d)) (padResidues d q (fs a)))
        (frN a) (feN a)
      let kskR := formatLWEKskRes d (n κ) q (b_ks κ) (ℓ_ks κ)
        ((fsIn a).map fun z => (z % (q : ℤ)).toNat) (fs a) (frk a) (fke a)
      let evk := encProd (encProd (encList encNat) (encProd eAk encKeySwitchKeyResidues))
        (encList encNat) ((bkR, (fAk a, akNR)), kskR)
      (encProd encBits encBits (evk, fpk a),
        encProd encBits encBits (encList encIntBin (fsIn a), encList encNat (fs a))))
      eAll (encProd encBits encBits) := by
  have h2d : ComputableInPolyTime (fun a => 2 * F.d (fκ a)) eAll encUnary := by
    have _ := hd.comp hκ
    realize_ppt
  have h2dm1 : ComputableInPolyTime (fun a => (2 * F.d (fκ a) - 1) % (2 * F.d (fκ a)))
      eAll encUnary := by
    have _ := hd.comp hκ
    realize_ppt
  have hbkR := computableInPolyTime_formatMonoBkRes (hd.comp hκ) (hn.comp hκ) (hq.comp hκ)
    (hbg.comp hκ) (hℓg.comp hκ) hsIn hs hr0 hr1 hbk.fst' hbk.snd'
  have hakNR := computableInPolyTime_formatKSKRes (hd.comp hκ) (hq.comp hκ)
    (ComputableInPolyTime.const 1) (hbak.comp hκ) (hℓak.comp hκ) hs
    (computableInPolyTime_galoisAutomorphResidues (hd.comp hκ) (hq.comp hκ) h2dm1 hsPad) hrN heN
  have hsInRes : ComputableInPolyTime (fun a => (fsIn a).map fun z => (z % (F.q (fκ a) : ℤ)).toNat)
      eAll (encList encNat) := by
    have _ := hq.comp hκ
    have _ := @ComputableInPolyTime.intBin_emodNat'
    realize_ppt
  have hkskR := computableInPolyTime_formatLWEKskRes (hd.comp hκ) (hn.comp hκ) (hq.comp hκ)
    (hbks.comp hκ) (hℓks.comp hκ) hsInRes hs hrk hke
  have hevk := (comput_toBits _).comp ((hbkR.prod (hak.prod hakNR)).prod hkskR)
  have hsk := (comput_toBits _).comp
    (((comput_toBits _).comp hsIn).prod ((comput_toBits _).comp hs))
  exact ((comput_toBits _).comp (hevk.prod hpkO)).prod hsk

private theorem isPPTOn_autDrawsBase {F : Family} {n ℓ_g ℓ_ak ℓ_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hSIn : IsPPTOn encUnary (encList encIntBin) sampleSIn)
    (hBkErr : IsPPTOn encUnary encBkErrResidues sampleBkErr) :
    IsPPTOn encUnary (encProd (encProd (encProd (encProd (encList encIntBin) (encList encNat))
        (encList encNat)) (encList encNat)) encBkErrResidues) (fun κ => do
      let sIn ← sampleSIn κ
      let s ← F.sampleS κ
      let r0 ← OracleComp.replicate (n κ * ℓ_g κ * F.d κ)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * F.d κ + (F.q κ).size) (F.q κ))
      let r1 ← OracleComp.replicate (n κ * ℓ_g κ * F.d κ)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * F.d κ + (F.q κ).size) (F.q κ))
      let bkE ← sampleBkErr κ
      pure ((((sIn, s), r0), r1), bkE)) ∧
    IsPPTOn encUnary (encList encNat) (fun κ =>
      OracleComp.replicate (ℓ_ak κ * F.d κ)
        (ProbComp.sampleModNat (κ + ℓ_ak κ * F.d κ + (F.q κ).size) (F.q κ))) ∧
    IsPPTOn encUnary (encList encNat) (fun κ =>
      OracleComp.replicate (F.d κ * ℓ_ks κ * n κ)
        (ProbComp.sampleModNat (κ + F.d κ * ℓ_ks κ * n κ + (F.q κ).size) (F.q κ))) ∧
    IsPPTOn (encProd encUnary (encList encNat)) encBits
      (fun p => Family.samplePKWord { F with η := fun _ => 1 } p.1 p.2) :=
  ⟨isPPTOn_autCommonDraws hd hq hn hℓg hS hSIn hBkErr,
   isPPTOn_autModDraws hq (by realize_ppt),
   isPPTOn_autModDraws hq (by realize_ppt),
   Family.isPPTOn_samplePKWord (F := { F with η := fun _ => 1 }) hd hq
     (ComputableInPolyTime.const 1) hEPk⟩

private def encAutPre :=
  let eL := encList encNat
  encProd (encProd (encProd (encProd (encList encIntBin) eL) eL) eL) encBkErrResidues

private theorem comput_padResidues_at {α : Type} {enc : α ↪ List Bool}
    {F : Family} {fκ : α → ℕ} {fs : α → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hκ : ComputableInPolyTime fκ enc encUnary)
    (hs : ComputableInPolyTime fs enc (encList encNat)) :
    ComputableInPolyTime (fun a => padResidues (F.d (fκ a)) (F.q (fκ a)) (fs a))
      enc (encList encNat) := by
  have _ := hd.comp hκ
  have _ := hq.comp hκ
  realize_ppt

private theorem comput_autAkKey {α : Type} {enc : α ↪ List Bool}
    {F : Family} {ℓ_ak b_ak : ℕ → ℕ} {fκ fk : α → ℕ} {fs fr : α → List ℕ}
    {fe : α → List (List ℕ)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hbak : ComputableInPolyTime b_ak encUnary encNat)
    (hκ : ComputableInPolyTime fκ enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary)
    (hs : ComputableInPolyTime fs enc (encList encNat))
    (hr : ComputableInPolyTime fr enc (encList encNat))
    (he : ComputableInPolyTime fe enc (encList (encList encNat)))
    (hsPad : ComputableInPolyTime (fun a => padResidues (F.d (fκ a)) (F.q (fκ a)) (fs a))
      enc (encList encNat)) :
    ComputableInPolyTime (fun a =>
      formatKSKRes (F.d (fκ a)) (F.q (fκ a)) 1 (b_ak (fκ a)) (ℓ_ak (fκ a)) (fs a)
        (galoisAutomorphResidues (F.d (fκ a)) (F.q (fκ a)) (fk a)
          (padResidues (F.d (fκ a)) (F.q (fκ a)) (fs a)))
        (fr a) (fe a)) enc encKeySwitchKeyResidues := by
  have hd' : ComputableInPolyTime (fun a => F.d (fκ a)) enc encUnary := by realize_ppt
  have hq' : ComputableInPolyTime (fun a => F.q (fκ a)) enc encNat := by realize_ppt
  have hbak' : ComputableInPolyTime (fun a => b_ak (fκ a)) enc encNat := by realize_ppt
  have hℓak' : ComputableInPolyTime (fun a => ℓ_ak (fκ a)) enc encUnary := by realize_ppt
  exact computableInPolyTime_formatKSKRes hd' hq' (ComputableInPolyTime.const 1) hbak' hℓak' hs
    (computableInPolyTime_galoisAutomorphResidues hd' hq' hk hsPad) hr he

/-- `automorphicTFHEKeyGenWithEvalKeys` is uniform strict PPT for unary `F.d, n, ℓ_g, ℓ_ak, ℓ_ks`
and binary `F.q, b_g, b_ak, b_ks, s_in`. -/
theorem isPPTOn_automorphicTFHEKeyGenWithEvalKeys
    {F : Family} {n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hbg : ComputableInPolyTime b_g encUnary encNat)
    (hbak : ComputableInPolyTime b_ak encUnary encNat)
    (hbks : ComputableInPolyTime b_ks encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hSIn : IsPPTOn encUnary (encList encIntBin) sampleSIn)
    (hBkErr : IsPPTOn encUnary encBkErrResidues sampleBkErr)
    (hAkErr : IsPPTOn encUnary encBkErrResidues sampleAkErr)
    (hKskErr : IsPPTOn encUnary (encList encNat) sampleKskErr) :
    IsPPTOn encUnary (encProd encBits encBits)
      (automorphicTFHEKeyGenWithEvalKeys F n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleKskErr) := by
  obtain ⟨hpre, hrAk, hrKs, hpk⟩ := isPPTOn_autDrawsBase hd hq hn hℓg hℓak hℓks hS hEPk hSIn hBkErr
  have hdraws := ((((hpre.prod_indep hrAk).prod_indep hrAk).prod_indep hAkErr).prod_indep
    hrKs).prod_indep hKskErr
  let eL := encList encNat
  let eLL := encBkErrResidues
  let eAll := encProd (encProd encUnary (encProd (encProd (encProd (encProd (encProd encAutPre eL)
      eL) eLL) eL) eL)) encBits
  have hκ : ComputableInPolyTime (fun a : _ => a.1.1) eAll encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun a : _ => a.1.2.1.1.1.1.1.1.1.1.2) eAll eL := by fun_prop
  have hak : ComputableInPolyTime (fun a : _ => a.1.2.1.1.2) eAll eLL := by fun_prop
  have hsPad := comput_padResidues_at hd hq hκ hs
  have hak5R := comput_autAkKey hd hq hℓak hbak hκ (ComputableInPolyTime.const 5) hs
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.2) eAll eL) hak.fst' hsPad
  have hret := comput_autEvalKeyPack hd hq hn hℓg hℓak hℓks hbg hbak hbks hκ
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.1.1.1) eAll
      (encList encIntBin)) hs
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.2) eAll eLL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.2) eAll eL) hak.snd'
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.2) eAll encBits) hsPad hak5R
  have hpkIn : ComputableInPolyTime (fun p : ℕ × _ => (p.1, p.2.1.1.1.1.1.1.1.1.2))
      (encProd encUnary (encProd (encProd (encProd (encProd (encProd encAutPre eL) eL) eLL) eL)
        eL)) (encProd encUnary eL) := by fun_prop
  exact (hdraws.bind_pair ((hpk.preprocess hpkIn).map_pair hret)).congr fun κ => by
    unfold automorphicTFHEKeyGenWithEvalKeys
    simp only [pmf_norm, bind_assoc, pure_bind]

/-- Word-level windowed-automorphic TFHE key generation returning
`(encProd encBits encBits (evk, pk), sk)` with `w` power-of-`5` automorphism keys reduced modulo
`2 * d` via `powMod`. -/
noncomputable def windowedAutomorphicTFHEKeyGenWithEvalKeys
    (F : Family) (w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d := F.d κ
  let q := F.q κ
  let sIn ← sampleSIn κ
  let s ← F.sampleS κ
  let rawA0 ← OracleComp.replicate (n κ * ℓ_g κ * d)
    (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q)
  let rawA1 ← OracleComp.replicate (n κ * ℓ_g κ * d)
    (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q)
  let bkErr ← sampleBkErr κ
  let rawAK ← OracleComp.replicate (w κ) (OracleComp.replicate (ℓ_ak κ * d)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q))
  let eAK ← OracleComp.replicate (w κ) (OracleComp.replicate (ℓ_ak κ) (sampleAkErr κ))
  let rawANeg ← OracleComp.replicate (ℓ_ak κ * d)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q)
  let eANeg ← OracleComp.replicate (ℓ_ak κ) (sampleAkNegErr κ)
  let rawAKsk ← OracleComp.replicate (d * ℓ_ks κ * n κ)
    (ProbComp.sampleModNat (κ + d * ℓ_ks κ * n κ + q.size) q)
  let kskErr ← sampleKskErr κ
  let sPad := padResidues d q s
  let bkRes := formatMonoBkRes d (n κ) q (b_g κ) (ℓ_g κ) sIn s rawA0 rawA1 bkErr.1 bkErr.2
  let akListRes := (List.range (w κ)).map fun r =>
    formatKSKRes d q 1 (b_ak κ) (ℓ_ak κ) s
      (galoisAutomorphResidues d q (powMod (2 * d) 5 (r + 1)) sPad)
      (rawAK.getD r []) (eAK.getD r [])
  let akNegRes := formatKSKRes d q 1 (b_ak κ) (ℓ_ak κ) s
    (galoisAutomorphResidues d q ((2 * d - 1) % (2 * d)) sPad) rawANeg eANeg
  let kskRes := formatLWEKskRes d (n κ) q (b_ks κ) (ℓ_ks κ) (sIn.map fun z => (z % (q : ℤ)).toNat) s
    rawAKsk kskErr
  let evk := encProd (encProd (encList encNat)
      (encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues)) (encList encNat)
    ((bkRes, (akListRes, akNegRes)), kskRes)
  let pk ← Family.samplePKWord { F with η := fun _ => 1 } κ s
  return (encProd encBits encBits (evk, pk),
    encProd encBits encBits (encList encIntBin sIn, encList encNat s))

/-- Joint `(epk, sk)` semantics of `windowedAutomorphicTFHEKeyGenWithEvalKeys` when
`F.d κ = 2 ^ m`. -/
theorem eval_windowedAutomorphicTFHEKeyGenWithEvalKeys
    (F : Family) (w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ))
    (κ m : ℕ) (hm : F.d κ = 2 ^ m) :
    let d := 2 ^ m
    let q := F.q κ
    ProbComp.eval (windowedAutomorphicTFHEKeyGenWithEvalKeys F w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr κ) = do
      let sIn ← ProbComp.eval (sampleSIn κ)
      let s_in : Fin (n κ) → ℤ := fun i => sIn.getD i.val 0
      let s ← ProbComp.eval (F.sampleS κ)
      let S := decodePolyResidues d q s
      let rawA0 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q))
      let rawA1 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * d + q.size) q))
      let bkErr ← ProbComp.eval (sampleBkErr κ)
      let rawAK ← ProbComp.eval (OracleComp.replicate (w κ) (OracleComp.replicate (ℓ_ak κ * d)
        (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q)))
      let eAK ← ProbComp.eval (OracleComp.replicate (w κ)
        (OracleComp.replicate (ℓ_ak κ) (sampleAkErr κ)))
      let rawANeg ← ProbComp.eval (OracleComp.replicate (ℓ_ak κ * d)
        (ProbComp.sampleModNat (κ + ℓ_ak κ * d + q.size) q))
      let eANeg ← ProbComp.eval (OracleComp.replicate (ℓ_ak κ) (sampleAkNegErr κ))
      let rawAKsk ← ProbComp.eval (OracleComp.replicate (d * ℓ_ks κ * n κ)
        (ProbComp.sampleModNat (κ + d * ℓ_ks κ * n κ + q.size) q))
      let kskErr ← ProbComp.eval (sampleKskErr κ)
      let bk : Fin (n κ) → RGSWCiphertext d q (ℓ_g κ) := fun i =>
        rgswEncrypt (b_g κ) S (negacyclicMonomial (s_in i : ZMod (2 * d)).val)
          (fun j : Fin (ℓ_g κ) => decodePolyResidues d q
            ((rawA0.drop ((i.val * ℓ_g κ + j.val) * d)).take d))
          (fun j : Fin (ℓ_g κ) => decodePolyResidues d q
            ((rawA1.drop ((i.val * ℓ_g κ + j.val) * d)).take d))
          (fun j : Fin (ℓ_g κ) => centerLiftPoly (decodePolyResidues d q
            (bkErr.1.getD (i.val * ℓ_g κ + j.val) [])))
          (fun j : Fin (ℓ_g κ) => centerLiftPoly (decodePolyResidues d q
            (bkErr.2.getD (i.val * ℓ_g κ + j.val) [])))
      let ak : Fin (w κ) → KeySwitchKey d q (ℓ_ak κ) := fun r =>
        kskEncrypt (b_ak κ) S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
          (fun j => decodePolyResidues d q (((rawAK.getD r.val []).drop (j.val * d)).take d))
          (fun j => centerLiftPoly (decodePolyResidues d q ((eAK.getD r.val []).getD j.val [])))
      let akNeg : KeySwitchKey d q (ℓ_ak κ) := kskEncrypt (b_ak κ) S
        (galoisAutomorph (2 * d - 1) (odd_two_mul_two_pow_sub_one m) S)
        (fun j => decodePolyResidues d q ((rawANeg.drop (j.val * d)).take d))
        (fun j => centerLiftPoly (decodePolyResidues d q (eANeg.getD j.val [])))
      let ksk : LWEKeySwitchKey d (n κ) q (ℓ_ks κ) := ⟨fun j r =>
        lweEncrypt (fun i => (s_in i : ZMod q))
          (fun k => ((rawAKsk.getD ((j.val * ℓ_ks κ + r.val) * n κ + k.val) 0 : ℕ) : ZMod q))
          (2 ^ (r.val * b_ks κ) * S.coeffs j +
            (valMinAbsResidue q (kskErr.getD (j.val * ℓ_ks κ + r.val) 0) : ZMod q))⟩
      let aL ← ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 S (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (encodeWindowedAutEvalKey ⟨bk, ak, akNeg⟩ ksk, pk),
        encProd encBits encBits (encList encIntBin sIn, encList encNat s)) := by
  unfold windowedAutomorphicTFHEKeyGenWithEvalKeys encodeWindowedAutEvalKey
  simp only [pmf_norm, Family.eval_samplePKWord, hm, formatMonoBkRes_eq, formatLWEKskRes_eq,
    List.map_range_eq_ofFn, powMod_of_ne_zero (by positivity : 2 * 2 ^ m ≠ 0),
    padResidues_eq_polyResidues, formatKSKRes_eq_kskResidues, Nat.cast_one, one_smul,
    galoisAutomorphResidues_mod_polyResidues (fun _ => NeZero.ne (F.q κ)) _ odd_five.pow,
    galoisAutomorphResidues_mod_polyResidues (fun _ => NeZero.ne (F.q κ)) _
      (odd_two_mul_two_pow_sub_one m),
    decodePolyResidues_polyResidues, kskEncrypt, kskFamilyResidues, kskResidues, ctResidues,
    castPoly_centerLiftPoly]
  simp only [intSecret_mod_cast_eq]
  generalize encProd (encProd (encList encNat)
      (encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues)) (encList encNat) = encE
  generalize encProd encBits encBits = encP
  generalize encBkResidues = encB
  generalize (fun {d q ℓ} (k : KeySwitchKey d q ℓ) => List.ofFn fun j : Fin ℓ =>
      (polyResidues (k.entries j).mask.coeffs, polyResidues (k.entries j).body.coeffs)) = encA
  generalize encKskResidues = encK
  simp only [encodePK_congr_d hm]

/-- Extracting `(pk, s)` from `windowedAutomorphicTFHEKeyGenWithEvalKeys` yields `F.keyGen κ`. -/
theorem windowedAutomorphicTFHEKeyGenWithEvalKeys_map_pk_sk
    (F : Family) (w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List ℤ))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ)
    (hη : F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) :
    (ProbComp.eval (windowedAutomorphicTFHEKeyGenWithEvalKeys F w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2,
        ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2)) = ProbComp.eval (F.keyGen κ) := by
  unfold windowedAutomorphicTFHEKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, Decoder.decode_enc, PMF.bind_const, Family.eval_samplePKWord]
  by_cases hd0 : F.d κ = 0
  · simp only [show ∀ (S a e : Negacyclic (ZMod (F.q κ)) (F.d κ)),
      keyGenDet 1 S a e = keyGenDet (F.η κ) S a e from fun _ _ _ =>
        Ciphertext.ext rfl (Negacyclic.ext (funext fun i => (hd0 ▸ i).elim0))]
    pmf_swap
  · simp only [keyGenDet, Nat.cast_one, hη hd0]
    pmf_swap

/-- `windowedAutomorphicTFHEKeyGenWithEvalKeys` is uniform strict PPT for unary
`F.d, w, n, ℓ_g, ℓ_ak, ℓ_ks` and binary `F.q, b_g, b_ak, b_ks, s_in`. -/
theorem isPPTOn_windowedAutomorphicTFHEKeyGenWithEvalKeys
    {F : Family} {w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hbg : ComputableInPolyTime b_g encUnary encNat)
    (hbak : ComputableInPolyTime b_ak encUnary encNat)
    (hbks : ComputableInPolyTime b_ks encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hSIn : IsPPTOn encUnary (encList encIntBin) sampleSIn)
    (hBkErr : IsPPTOn encUnary encBkErrResidues sampleBkErr)
    (hAkErr : IsPPTOn encUnary (encList encNat) sampleAkErr)
    (hAkNegErr : IsPPTOn encUnary (encList encNat) sampleAkNegErr)
    (hKskErr : IsPPTOn encUnary (encList encNat) sampleKskErr) :
    IsPPTOn encUnary (encProd encBits encBits)
      (windowedAutomorphicTFHEKeyGenWithEvalKeys F w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr) := by
  obtain ⟨hpre, hrAk, hrKs, hpk⟩ := isPPTOn_autDrawsBase hd hq hn hℓg hℓak hℓks hS hEPk hSIn hBkErr
  have hdraws := (((((hpre.prod_indep (hrAk.replicate hw)).prod_indep
    ((hAkErr.replicate hℓak).replicate hw)).prod_indep hrAk).prod_indep
    (hAkNegErr.replicate hℓak)).prod_indep hrKs).prod_indep hKskErr
  let eL := encList encNat
  let eLL := encBkErrResidues
  let eDraws := encProd (encProd (encProd (encProd (encProd (encProd encAutPre (encList eL))
    (encList (encList eL))) eL) (encList eL)) eL) eL
  let eAll := encProd (encProd encUnary eDraws) encBits
  have hκ : ComputableInPolyTime (fun a : _ => a.1.1) eAll encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun a : _ => a.1.2.1.1.1.1.1.1.1.1.1.2) eAll eL := by fun_prop
  have hsPad := comput_padResidues_at hd hq hκ hs
  let fst := ComputableInPolyTime.fst eAll encUnary
  let hr := ComputableInPolyTime.snd eAll encUnary
  have h2d : ComputableInPolyTime (fun p => 2 * F.d p.1.1.1) (encProd eAll encUnary) encUnary := by
    have _ := hd.comp (hκ.comp fst)
    realize_ppt
  have hkPow := computableInPolyTime_powMod_unary h2d (ComputableInPolyTime.const 5)
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hr (ComputableInPolyTime.const 1)))
  let rowFun κ s (rA : List (List ℕ)) (rE : List (List (List ℕ))) r :=
    formatKSKRes (F.d κ) (F.q κ) 1 (b_ak κ) (ℓ_ak κ) s
      (galoisAutomorphResidues (F.d κ) (F.q κ) (powMod (2 * F.d κ) 5 (r + 1))
        (padResidues (F.d κ) (F.q κ) s)) (rA.getD r []) (rE.getD r [])
  have hrow := (comput_autAkKey hd hq hℓak hbak (hκ.comp fst) hkPow (hs.comp fst)
    (ComputableInPolyTime.listGetDWithInput
      (by fun_prop : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2.1.1.1.1.1.2)
        (encProd eAll encUnary) (encList eL)) hr [])
    (ComputableInPolyTime.listGetDWithInput
      (by fun_prop : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2.1.1.1.1.2)
        (encProd eAll encUnary) (encList (encList eL))) hr [])
    (hsPad.comp fst)).of_enc_eq
      (g := fun p => rowFun p.1.1.1 p.1.1.2.1.1.1.1.1.1.1.1.1.2
        p.1.1.2.1.1.1.1.1.2 p.1.1.2.1.1.1.1.2 p.2) fun p =>
      congrArg encKeySwitchKeyResidues (by
        by_cases h0 : F.d p.1.1.1 = 0 <;> simp [h0, rowFun, galoisAutomorphResidues])
  have hakL := ComputableInPolyTime.listTabulate (g := fun a r =>
    rowFun a.1.1 a.1.2.1.1.1.1.1.1.1.1.1.2 a.1.2.1.1.1.1.1.2 a.1.2.1.1.1.1.2 r)
    (hw.comp hκ) hrow
  have hret := comput_autEvalKeyPack hd hq hn hℓg hℓak hℓks hbg hbak hbks hκ
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.1.1.1.1) eAll
      (encList encIntBin)) hs
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.1.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.1.1.1.2) eAll eLL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.1.2) eAll (encList eL))
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.1.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.1.2.2) eAll eL)
    (by fun_prop : ComputableInPolyTime (fun a => a.2) eAll encBits) hsPad hakL
  have hpk' := hpk.preprocess (by fun_prop : ComputableInPolyTime
    (fun p : ℕ × _ => (p.1, p.2.1.1.1.1.1.1.1.1.1.2)) (encProd encUnary eDraws)
    (encProd encUnary eL))
  exact (hdraws.bind_pair (hpk'.map_pair hret)).congr fun κ => by
    unfold windowedAutomorphicTFHEKeyGenWithEvalKeys
    simp only [pmf_norm, bind_assoc, pure_bind, rowFun]

/-! ### 4. Shared Statistical-Closeness Bridges -/

private theorem closeTo_cons_succ {α : Type} {μ₁ ν₁ : PMF α} {μ₂ ν₂ : PMF (List α)} {t κ : ℕ}
    (h₁ : CloseTo μ₁ ν₁ (1 / 2 ^ κ))
    (h₂ : CloseTo μ₂ ν₂ ((t : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0)) :
    CloseTo (μ₁.bind fun hd => μ₂.map fun tl => hd :: tl)
      (ν₁.bind fun hd => ν₂.map fun tl => hd :: tl)
      (((t + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0) := by
  refine (h₁.bind fun hd _ => h₂.map fun tl => hd :: tl).mono ?_
  push_cast
  ring_nf
  exact le_rfl

/-- Replicating `sampleUniformKSKRes` `w` times stays within `w / 2 ^ κ` of `kskFamilyResidues`
under independent `uniformKSK`. -/
theorem closeTo_uniformKSKRes_rep (w κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (OracleComp.replicate w (sampleUniformKSKRes κ d q ℓ)))
      ((Probability.PMF.pi fun _ : Fin w => uniformKSK d q ℓ).map kskFamilyResidues)
      ((w : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0) := by
  induction w with
  | zero =>
    have hpi : (Probability.PMF.pi fun _ : Fin 0 => uniformKSK d q ℓ).map kskFamilyResidues =
        PMF.pure [] := by
      ext y
      rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single Fin.elim0 fun g hg =>
        absurd (funext fun i => i.elim0) hg, Probability.PMF.pi_apply]
      simp [kskFamilyResidues]
    rw [show ProbComp.eval (OracleComp.replicate 0 (sampleUniformKSKRes κ d q ℓ)) = PMF.pure [] by
        simp [OracleComp.replicate], hpi]
    simp
  | succ w ih =>
    convert closeTo_cons_succ (closeTo_sampleUniformKSKRes κ d q ℓ) ih using 1
    · rw [OracleComp.replicate_succ, ProbComp.eval_bind]
      simp [pmf_norm]
    · rw [Probability.PMF.pi_fin_succ_dep]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine congrArg _ (funext fun hd => congrArg _ (funext fun tl => ?_))
      simp [kskFamilyResidues, List.ofFn_succ, kskResidues, ctResidues]

/-- Sampling one RLWE key-switching key with `κ + ℓ * d + q.size`-bit masks stays within `1 / 2^κ`
of `kskLaw`. -/
theorem closeTo_autKSK_one {d q : ℕ} [NeZero q] (κ b ℓ : ℕ)
    (S payload : Negacyclic (ZMod q) d) (sampleE : ProbComp (List ℕ)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate (ℓ * d)
          (ProbComp.sampleModNat (κ + ℓ * d + q.size) q))).bind fun rawA =>
        (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map fun eL =>
          kskEncrypt b S payload
            (fun j => decodePolyResidues d q ((rawA.drop (j.val * d)).take d))
            (fun j => centerLiftPoly (decodePolyResidues d q (eL.getD j.val []))))
      (kskLaw ℓ b ((ProbComp.eval sampleE).map fun l =>
          castPoly (centerLiftPoly (decodePolyResidues d q l))) S payload) (1 / 2 ^ κ) := by
  simpa only [kskEncrypt, Nat.cast_one, one_smul, castPoly_centerLiftPoly, PMF.map_comp,
    Function.comp_def] using closeTo_sampleKSK_law κ d q 1 b ℓ sampleE S payload

/-- Replicating `closeTo_autKSK_one` `t` times stays within `t / 2 ^ κ` of `PMF.pi kskLaw`. -/
theorem closeTo_autKSK_pi {d q : ℕ} [NeZero q] (t κ b ℓ : ℕ)
    (S : Negacyclic (ZMod q) d) (payloads : Fin t → Negacyclic (ZMod q) d)
    (sampleE : ProbComp (List ℕ)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate t (OracleComp.replicate (ℓ * d)
          (ProbComp.sampleModNat (κ + ℓ * d + q.size) q)))).bind fun rawAK =>
        (ProbComp.eval (OracleComp.replicate t (OracleComp.replicate ℓ sampleE))).map fun eAK =>
          List.ofFn fun r : Fin t => kskEncrypt b S (payloads r)
            (fun j => decodePolyResidues d q (((rawAK.getD r.val []).drop (j.val * d)).take d))
            (fun j => centerLiftPoly (decodePolyResidues d q ((eAK.getD r.val []).getD j.val []))))
      ((Probability.PMF.pi fun r : Fin t => kskLaw ℓ b ((ProbComp.eval sampleE).map fun l =>
          castPoly (centerLiftPoly (decodePolyResidues d q l))) S (payloads r)).map List.ofFn)
      ((t : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0) := by
  induction t with
  | zero =>
    have hpi : (Probability.PMF.pi fun r : Fin 0 => kskLaw ℓ b ((ProbComp.eval sampleE).map fun l =>
        castPoly (centerLiftPoly (decodePolyResidues d q l))) S (payloads r)).map List.ofFn =
        PMF.pure [] := by
      ext y
      rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single Fin.elim0 fun g hg =>
        absurd (funext fun i => i.elim0) hg, Probability.PMF.pi_apply]
      simp [List.ofFn_zero]
    rw [show ((ProbComp.eval (OracleComp.replicate 0 (OracleComp.replicate (ℓ * d)
        (ProbComp.sampleModNat (κ + ℓ * d + q.size) q)))).bind fun _ =>
        (ProbComp.eval (OracleComp.replicate 0 (OracleComp.replicate ℓ sampleE))).map fun _ =>
          List.ofFn fun r : Fin 0 => kskEncrypt b S (payloads r) _ _) = PMF.pure [] by
      simp [OracleComp.replicate, pmf_norm], hpi]
    simp
  | succ t ih =>
    convert closeTo_cons_succ (closeTo_autKSK_one κ b ℓ S (payloads 0) sampleE)
      (ih fun r => payloads r.succ) using 1
    · rw [OracleComp.replicate_succ, OracleComp.replicate_succ, ProbComp.eval_bind,
        ProbComp.eval_bind]
      simp only [pmf_norm, Function.comp_def, List.ofFn_succ, List.getD_cons_zero,
        Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
      pmf_swap
    · rw [Probability.PMF.pi_fin_succ_dep]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ]

/-- Approximate uniform `(bk, ksk)` residue-list pair stays within `1 / 2 ^ κ + 1 / 2 ^ κ` of the
exact uniform residue vectors. -/
theorem closeTo_uniform_evalKey_pair {m q ℓ_g ℓ_ks n : ℕ} [NeZero q] (κ : ℕ) :
    CloseTo
      (ProbComp.eval do
        let bkRes ← OracleComp.replicate (bkResidueCount (2 ^ m) n ℓ_g)
          (ProbComp.sampleModNat (κ + bkResidueCount (2 ^ m) n ℓ_g + q.size) q)
        let kskRes ← OracleComp.replicate (kskResidueCount (2 ^ m) n ℓ_ks)
          (ProbComp.sampleModNat (κ + kskResidueCount (2 ^ m) n ℓ_ks + q.size) q)
        pure (bkRes, kskRes))
      ((PMF.uniformOfFintype (Fin (bkResidueCount (2 ^ m) n ℓ_g) → ZMod q)).bind fun bkV =>
        (PMF.uniformOfFintype (Fin (kskResidueCount (2 ^ m) n ℓ_ks) → ZMod q)).map fun kskV =>
          (encBkResidues ((bkVectorEquiv (2 ^ m) n q ℓ_g).symm bkV),
            encKskResidues ((kskVectorEquiv (2 ^ m) n q ℓ_ks).symm kskV)))
      (1 / 2 ^ κ + 1 / 2 ^ κ) := by
  have hb := (ProbComp.closeTo_replicate_sampleModNat_add_size
    (bkResidueCount (2 ^ m) n ℓ_g) κ q).symm
  have hk := (ProbComp.closeTo_replicate_sampleModNat_add_size
    (kskResidueCount (2 ^ m) n ℓ_ks) κ q).symm
  convert hb.bind fun bkRes _ => hk.map fun kskRes => (bkRes, kskRes) using 1
  · simp [pmf_norm]
  · simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, encBkResidues, encKskResidues,
      Equiv.apply_symm_apply]

end Cslib.Crypto.RLWE.PublicKey
