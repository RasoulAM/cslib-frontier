/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time compiler and evaluator certificates for JLS21 `sPRG`

Certifies the deterministic polynomial-time components required to instantiate
`Cslib.Crypto.Obfuscation.SPRG.SPRGScheme` and discharge `SPRGScheme.IsPPT.eval_poly`:

1. **Runtime schedule certificates (`computableInPolyTime_lpnNoiseNum`, `secDim_poly`,
   `sampleLen_poly`, `outLen_poly`, `numBuckets_poly`, `prime_param_poly`):** uniform
   polynomial-time computation of every `(κ, n)` parameter and dyadic LPN noise numerator.
2. **Sparse `(arith-NC⁰, deg 2)` compiler (`genPoly_poly`, `toSPRGScheme`):** certifies
   linear-form expansion (`linFormRawTermsAux`), canonical bucket-slot computation
   (`canonicalSlotNat`), and sparse-term encoding, instantiating
   `JLS21SPRGParams.toSPRGScheme : SPRGScheme`.
3. **Evaluator certificate (`eval_poly`):** certifies sparse-polynomial word evaluation for `Eval'`.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.BucketCtx`, `encBucketCtx`, `GenPolyCtx`, `encGenPolyCtx`,
  `JLS21SPRGParams.genPolyCtxOfWord`: decoded index contexts for polynomial-time compilation and
  evaluation.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.toSPRGScheme`: full `SPRGScheme` instantiation.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.computableInPolyTime_lpnNoiseNum`: binary `lpnNoiseNum`
  certificate.
* `Cslib.Crypto.Obfuscation.SPRG.underCapacityNat_poly`, `canonicalSlotNat_poly`: polynomial-time
  certificates for bucket capacity and canonical slot computation on `BucketCtx`.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.genPoly_poly`: `HasArithNC0Deg2.genPoly_poly`.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.eval_poly`: `SPRGScheme.IsPPT.eval_poly`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Definitions 3.1-3.3
  (p. 7) and Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`):
  `CslibFrontier/Crypto/Computational/LWE/NormalForm.lean` (Samuel Schlesinger, real-roots),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth), and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/NthRoot.lean`
  (Christian Reitwiessner).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Crypto Cslib.Crypto.FieldLPN
open Turing.MultiTapeTM

/-! ### 1. Runtime schedule and matrix/vector decoding certificates -/

/-- `lpnNoiseNum δNum δDen ℓ κ` is computable in binary polynomial time from unary `(κ, ℓ)`. -/
theorem computableInPolyTime_lpnNoiseNum {δNum δDen : ℕ} :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpnNoiseNum δNum δDen p.2 p.1)
      (encProd encUnary encUnary) encNat := by
  have hite : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.2 == 0 then 0 else Nat.nthRoot δDen (2 ^ (p.1 * δDen) / p.2 ^ δNum))
      (encProd encUnary encUnary) encNat := by polytime
  refine hite.of_enc_eq fun p => congrArg encNat ?_
  dsimp only [lpnNoiseNum]
  by_cases h0 : p.2 = 0 <;> simp [h0]

private theorem decodeNatList_encFinNatVec {m B : ℕ} (φ : Fin m → Fin B) :
    (Decoder.list Decoder.nat).decode (encFinNatVec m B φ) = finVecToNatList φ := by
  simp only [encFinNatVec, finVecToNatList, Function.Embedding.coeFn_mk,
    (Decoder.list Decoder.nat).decode_enc]

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Uniform polynomial-time computability of `P.secDim` on `encSPRGParam`. -/
theorem secDim_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.secDim p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot (halfDeg P.prg.zDegree)
  unfold secDim
  polytime

/-- Uniform polynomial-time computability of `P.sampleLen` on `encSPRGParam`. -/
theorem sampleLen_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.sampleLen p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hsd := P.secDim_poly
  unfold sampleLen
  polytime

/-- Uniform polynomial-time computability of `P.outLen` on `encSPRGParam`. -/
theorem outLen_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.outLen p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot P.stretchDen
  have hsl := P.sampleLen_poly
  unfold outLen
  polytime

private theorem bucketScale_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => max 1 (Nat.nthRoot P.rootExp (P.secDim p.secParam p.seedParam)))
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot P.rootExp
  have hsd := P.secDim_poly
  polytime

/-- Uniform polynomial-time computability of `(P.bucketParams κ n).numBuckets`. -/
theorem numBuckets_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).numBuckets)
      encSPRGParam encUnary := by
  have hol := P.outLen_poly
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

private theorem matDim_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).matDim)
      encSPRGParam encUnary := by
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

private theorem rankCap_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).rankCap)
      encSPRGParam encUnary := by
  unfold bucketParams jlsBucketParams
  polytime

private theorem badCap_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).badCap)
      encSPRGParam encUnary := by
  have hol := P.outLen_poly
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

/-- Uniform polynomial-time computability of `P.prime p.secParam` on `encSPRGParam`. -/
theorem prime_param_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.prime p.secParam) encSPRGParam encNat := by
  have hp := P.prime_poly
  polytime

end JLS21SPRGParams

/-! ### 2. `linFormRawTermsAux`, `canonicalSlotNat`, `genPoly_poly`, and `toSPRGScheme` -/

private structure LinFormCtx where
  prime : ℕ
  secDim : ℕ
  aRows : List (List ℕ)
  vars : List ℕ

private enc_structure encLinFormCtx : LinFormCtx where
  prime : encNat, secDim : encUnary, aRows : (encList (encList encNat)),
  vars : (encList encUnary)

private theorem linFormRawTermsAux_poly :
    ∀ h : ℕ, ComputableInPolyTime
      (fun x : LinFormCtx => linFormRawTermsAux x.prime x.secDim x.aRows h x.vars)
      encLinFormCtx (encList encRawLinTerm)
  | 0 => by
    unfold linFormRawTermsAux
    polytime
  | h + 1 => by
    have ih := linFormRawTermsAux_poly h
    have htail : ComputableInPolyTime
        (fun x : LinFormCtx => linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1))
        encLinFormCtx (encList encRawLinTerm) :=
      ih.comp (by polytime : ComputableInPolyTime
        (fun x : LinFormCtx => LinFormCtx.mk x.prime x.secDim x.aRows (x.vars.drop 1))
        encLinFormCtx encLinFormCtx)
    have hite : ComputableInPolyTime
        (fun x : LinFormCtx =>
          if x.vars.length == 0 then
            (linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1)).map fun t =>
              RawLinTerm.mk t.coeff t.pubVars (x.secDim + (x.secDim + 1) * t.privIdx)
          else
            (linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1)).flatMap fun t =>
              ((List.range x.secDim).map fun c =>
                let negA :=
                  (x.prime - ((x.aRows.getD (x.vars.getD 0 0) []).getD c 0 % x.prime)) % x.prime
                RawLinTerm.mk ((negA * t.coeff) % x.prime) t.pubVars
                  (c + (x.secDim + 1) * t.privIdx)) ++
              [RawLinTerm.mk t.coeff (x.vars.getD 0 0 :: t.pubVars)
                (x.secDim + (x.secDim + 1) * t.privIdx)])
        encLinFormCtx (encList encRawLinTerm) := by polytime
    refine hite.of_enc_eq fun x => congrArg (encList encRawLinTerm) ?_
    cases hx : x.vars <;> simp [linFormRawTermsAux]

/-- Bucket parameters bundled with the decoded hash-map list `φList`. -/
structure BucketCtx where
  /-- Output length `m`. -/
  outLen : ℕ
  /-- Number of buckets `B`. -/
  numBuckets : ℕ
  /-- Square matrix dimension `s`. -/
  matDim : ℕ
  /-- Per-bucket rank cap `t`. -/
  rankCap : ℕ
  /-- Global bad-output cap `T`. -/
  badCap : ℕ
  /-- Decoded list representation of `φ`. -/
  phiList : List ℕ

/-- Framed encoding of `BucketCtx`: `encUnary` for the 5 sizes, `encNat` list for `phiList`. -/
enc_structure encBucketCtx : BucketCtx where
  outLen : encUnary, numBuckets : encUnary, matDim : encUnary, rankCap : encUnary,
  badCap : encUnary, phiList : (encList encNat)

/-- Forget `phiList` to recover `BucketParams`. -/
@[expose] def BucketCtx.toParams (c : BucketCtx) : BucketParams :=
  ⟨c.outLen, c.numBuckets, c.matDim, c.rankCap, c.badCap⟩

private theorem bucketFiberCountNat_poly :
    ComputableInPolyTime
      (fun (c, i) => bucketFiberCountNat c.outLen c.numBuckets c.phiList i)
      (encProd encBucketCtx encUnary) encUnary := by
  unfold bucketFiberCountNat
  polytime

/-- `underCapacityNat c.toParams c.phiList` is computable in polynomial time on `BucketCtx`. -/
theorem underCapacityNat_poly :
    ComputableInPolyTime (fun c : BucketCtx => underCapacityNat c.toParams c.phiList)
      encBucketCtx encBool := by
  have hcnt := bucketFiberCountNat_poly
  unfold underCapacityNat BucketCtx.toParams BucketParams.capacity
  polytime

private theorem bucketRankNat_poly :
    ComputableInPolyTime (fun (c, j) => bucketRankNat c.numBuckets c.phiList j)
      (encProd encBucketCtx encUnary) encUnary := by
  unfold bucketRankNat
  polytime

/-- `canonicalSlotNat c.toParams c.phiList j` is computable in polynomial time on
`BucketCtx × ℕ`. -/
theorem canonicalSlotNat_poly :
    ComputableInPolyTime (fun (c, j) => canonicalSlotNat c.toParams c.phiList j)
      (encProd encBucketCtx encUnary) (encProd encUnary encUnary) := by
  have huc := underCapacityNat_poly
  have hrk := bucketRankNat_poly
  change ComputableInPolyTime
    (fun (c, j) => if underCapacityNat c.toParams c.phiList then
      let r := bucketRankNat c.numBuckets c.phiList j
      (r / c.matDim, r % c.matDim) else (0, 0))
    (encProd encBucketCtx encUnary) (encProd encUnary encUnary)
  polytime

/-- Decoded index context shared by `genPoly_poly` and `eval_poly`. -/
structure GenPolyCtx where
  /-- Field modulus `p`. -/
  prime : ℕ
  /-- Sample count `n_prg`. -/
  sampleLen : ℕ
  /-- Secret dimension `ℓ`. -/
  secDim : ℕ
  /-- Bucket parameters and decoded `φ`. -/
  bkt : BucketCtx
  /-- Decoded rows of `A`. -/
  aRows : List (List ℕ)

/-- Framed encoding of `GenPolyCtx`: `encUnary` `sampleLen`/`secDim`, `encNat` `prime`/`aRows`,
and `encBucketCtx` for `bkt`. -/
enc_structure encGenPolyCtx : GenPolyCtx where
  prime : encNat, sampleLen : encUnary, secDim : encUnary, bkt : encBucketCtx,
  aRows : (encList (encList encNat))

private def evalG3TermsCoordWord (G : PRG.NC0PRGFamily) (ctx : GenPolyCtx) (j : ℕ) : List Bool :=
  let h := halfDeg G.zDegree
  let g1Words := (activeMonomials G ctx.sampleLen j).flatMap fun m =>
    let cMod := modDiff ctx.prime m.posCount m.negCount
    let L1 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows h (m.vars.take h)
    let L2 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows h (m.vars.drop h)
    L1.flatMap fun t1 => L2.map fun t2 =>
      encodeSparseTermWord (((cMod * t1.coeff) % ctx.prime * t2.coeff) % ctx.prime)
        (ctx.sampleLen :: (t1.pubVars ++ t2.pubVars)) [t1.privIdx, t2.privIdx]
  let slot := canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j
  let bktIdx := ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets
  let tLen := (ctx.secDim + 1) ^ h
  let uLen := ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap
  let g2Words := (List.range ctx.bkt.rankCap).map fun a =>
    encodeSparseTermWord (1 % ctx.prime) [ctx.sampleLen]
      [tLen + (bktIdx * ctx.bkt.matDim + slot.1) * ctx.bkt.rankCap + a,
       tLen + uLen + (bktIdx * ctx.bkt.rankCap + a) * ctx.bkt.matDim + slot.2]
  encList encBits (g1Words ++ g2Words)

private theorem evalG3TermsCoordWord_eq (G : PRG.NC0PRGFamily) (ctx : GenPolyCtx)
    (hp : 0 < ctx.prime) (j : ℕ) :
    evalG3TermsCoordWord G ctx j =
      encList (encSparseTerm ctx.prime)
        (evalG3TermsCoord G ctx.prime ctx.sampleLen ctx.secDim ctx.bkt.toParams
          ctx.aRows ctx.bkt.phiList j) := by
  have : NeZero ctx.prime := ⟨hp.ne'⟩
  rw [encList_eq_encList_bits_map]
  refine congrArg (encList encBits) ?_
  simp only [evalG3TermsCoord, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  congr 1
  · refine List.flatMap_congr fun m _ => List.flatMap_congr fun t1 _ =>
      List.map_congr_left fun t2 _ => encodeSparseTermWord_eq (Nat.mod_lt _ hp) _ _
  · refine List.map_congr_left fun a _ => ?_
    have h1 := encodeSparseTermWord_eq (Nat.mod_lt 1 hp) [ctx.sampleLen]
      [(ctx.secDim + 1) ^ halfDeg G.zDegree +
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets * ctx.bkt.matDim +
          (canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j).1) * ctx.bkt.rankCap + a,
       (ctx.secDim + 1) ^ halfDeg G.zDegree +
        ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap +
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets * ctx.bkt.rankCap + a) *
          ctx.bkt.matDim + (canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j).2]
    simpa only [ZMod.natCast_mod, Nat.cast_one, BucketCtx.toParams] using h1

private theorem evalG3TermsWord_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime
      (fun ctx : GenPolyCtx => encList encBits
        ((List.range ctx.bkt.outLen).map (evalG3TermsCoordWord G ctx)))
      encGenPolyCtx encBits := by
  have hact := activeMonomials_poly G
  have hlin : ComputableInPolyTime
      (fun ((p, ℓ), (aRows, vars)) => linFormRawTermsAux p ℓ aRows (halfDeg G.zDegree) vars)
      (encProd (encProd encNat encUnary) (encProd (encList (encList encNat)) (encList encUnary)))
      (encList encRawLinTerm) :=
    (linFormRawTermsAux_poly (halfDeg G.zDegree)).comp (by polytime : ComputableInPolyTime
      (fun ((p, ℓ), (aRows, vars)) => (⟨p, ℓ, aRows, vars⟩ : LinFormCtx))
      (encProd (encProd encNat encUnary) (encProd (encList (encList encNat)) (encList encUnary)))
      encLinFormCtx)
  have hslot := canonicalSlotNat_poly
  have hterm : ComputableInPolyTime (fun ((c, pub), priv) => encodeSparseTermWord c pub priv)
      (encProd (encProd encNat (encList encNat)) (encList encNat)) encBits := by
    unfold encodeSparseTermWord
    polytime
  have hg1 : ComputableInPolyTime
      (fun (ctx, j) => (activeMonomials G ctx.sampleLen j).flatMap fun m =>
        let cMod := modDiff ctx.prime m.posCount m.negCount
        let L1 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows (halfDeg G.zDegree)
          (m.vars.take (halfDeg G.zDegree))
        let L2 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows (halfDeg G.zDegree)
          (m.vars.drop (halfDeg G.zDegree))
        L1.flatMap fun t1 => L2.map fun t2 =>
          encodeSparseTermWord (((cMod * t1.coeff) % ctx.prime * t2.coeff) % ctx.prime)
            (ctx.sampleLen :: (t1.pubVars ++ t2.pubVars)) [t1.privIdx, t2.privIdx])
      (encProd encGenPolyCtx encUnary) (encList encBits) := by
    unfold modDiff
    polytime
  have hg2 : ComputableInPolyTime
      (fun (ctx, j) =>
        let slot := canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j
        let bktIdx := ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets
        let tLen := (ctx.secDim + 1) ^ halfDeg G.zDegree
        let uLen := ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap
        (List.range ctx.bkt.rankCap).map fun a =>
          encodeSparseTermWord (1 % ctx.prime) [ctx.sampleLen]
            [tLen + (bktIdx * ctx.bkt.matDim + slot.1) * ctx.bkt.rankCap + a,
             tLen + uLen + (bktIdx * ctx.bkt.rankCap + a) * ctx.bkt.matDim + slot.2])
      (encProd encGenPolyCtx encUnary) (encList encBits) := by polytime
  have hcoord : ComputableInPolyTime (fun (ctx, j) => evalG3TermsCoordWord G ctx j)
      (encProd encGenPolyCtx encUnary) encBits := by
    unfold evalG3TermsCoordWord
    polytime
  polytime

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Decode a framed index word `(A, φ)` at runtime parameter `p` into a `GenPolyCtx`. -/
@[expose] def genPolyCtxOfWord (p : SPRGParam) (idxWord : List Bool) : GenPolyCtx :=
  let bp := P.bucketParams p.secParam p.seedParam
  let aRows := PrimeLWE.decodeZModRows (P.prime p.secParam) (undelimit idxWord)
  let phiList := (Decoder.list Decoder.nat).decode (dropDelimited idxWord)
  ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
    ⟨bp.outLen, bp.numBuckets, bp.matDim, bp.rankCap, bp.badCap, phiList⟩, aRows⟩

/-- `P.genPolyCtxOfWord` is computable in polynomial time. -/
theorem genPolyCtxOfWord_poly :
    ComputableInPolyTime (fun x : SPRGParam × List Bool => P.genPolyCtxOfWord x.1 x.2)
      (encProd encSPRGParam encBits) encGenPolyCtx := by
  have hprime := P.prime_param_poly
  have hsamp := P.sampleLen_poly
  have hsec := P.secDim_poly
  have hout := P.outLen_poly
  have hnumB := P.numBuckets_poly
  have hmat := P.matDim_poly
  have hrank := P.rankCap_poly
  have hbad := P.badCap_poly
  have hdecNat := (Decoder.list Decoder.nat).computableInPolyTime
  have hdec := PrimeLWE.computableInPolyTime_decodeZModRows
    (by polytime : ComputableInPolyTime (fun x : SPRGParam × List Bool => P.prime x.1.secParam)
      (encProd encSPRGParam encBits) encNat)
    (by polytime : ComputableInPolyTime (fun x : SPRGParam × List Bool => undelimit x.2)
      (encProd encSPRGParam encBits) encBits)
  unfold genPolyCtxOfWord
  polytime

/-- `P.genPolyCtxOfWord` decodes `P.encIndex` back to `matrixToNatRows` and `finVecToNatList`. -/
theorem genPolyCtxOfWord_eq (p : SPRGParam) (idx : P.Index p.secParam p.seedParam) :
    P.genPolyCtxOfWord p (P.encIndex p.secParam p.seedParam idx) =
      ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
        ⟨(P.bucketParams p.secParam p.seedParam).outLen,
         (P.bucketParams p.secParam p.seedParam).numBuckets,
         (P.bucketParams p.secParam p.seedParam).matDim,
         (P.bucketParams p.secParam p.seedParam).rankCap,
         (P.bucketParams p.secParam p.seedParam).badCap,
         finVecToNatList idx.bucketMap⟩,
        matrixToNatRows idx.matrix⟩ := by
  rcases idx with ⟨A, φ⟩
  have henc : P.encIndex p.secParam p.seedParam ⟨A, φ⟩ =
      delimit (PrimeLWE.encMatrix (P.sampleLen p.secParam p.seedParam)
        (P.secDim p.secParam p.seedParam) (P.prime p.secParam) A) ++
      encFinNatVec (P.outLen p.secParam p.seedParam)
        (P.bucketParams p.secParam p.seedParam).numBuckets φ := rfl
  simp only [genPolyCtxOfWord, henc, undelimit_delimit_append, dropDelimited_delimit_append,
    PrimeLWE.decodeZModRows_encMatrix, decodeNatList_encFinNatVec, matrixToNatRows]

private theorem evalG3TermsCoordWord_map_eq (p : SPRGParam) (idx : P.Index p.secParam p.seedParam) :
    let ctx := P.genPolyCtxOfWord p (P.encIndex p.secParam p.seedParam idx)
    (List.range ctx.bkt.outLen).map (evalG3TermsCoordWord P.prg ctx) =
      (P.genPoly p idx).map (encList (encSparseTerm (P.prime p.secParam))) := by
  have hp : 0 < P.prime p.secParam := (Fact.out : Nat.Prime (P.prime p.secParam)).pos
  dsimp only
  rw [P.genPolyCtxOfWord_eq p idx]
  simp only [genPoly, evalG3Terms, List.map_map, Function.comp_def]
  exact List.map_congr_left fun j _ =>
    evalG3TermsCoordWord_eq P.prg
      ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
        ⟨(P.bucketParams p.secParam p.seedParam).outLen,
         (P.bucketParams p.secParam p.seedParam).numBuckets,
         (P.bucketParams p.secParam p.seedParam).matDim,
         (P.bucketParams p.secParam p.seedParam).rankCap,
         (P.bucketParams p.secParam p.seedParam).badCap,
         finVecToNatList idx.bucketMap⟩,
        matrixToNatRows idx.matrix⟩ hp j

/-- Deterministic polynomial-time certificate for `P.genPoly` (`HasArithNC0Deg2.genPoly_poly`). -/
theorem genPoly_poly :
    ComputableInPolyTime
      (fun x : ParamIndex SPRGParam (fun p => P.Index p.secParam p.seedParam) =>
        (⟨x.param, P.genPoly x.param x.index⟩ :
          SparsePolyList SPRGParam (fun p => P.prime p.secParam)))
      (encParamIndex SPRGParam encSPRGParam
        (fun p => P.Index p.secParam p.seedParam) (fun p => P.encIndex p.secParam p.seedParam))
      (encSparsePolyList SPRGParam encSPRGParam (fun p => P.prime p.secParam)) := by
  let IdxFn := fun p : SPRGParam => P.Index p.secParam p.seedParam
  let encIdxFn := fun p : SPRGParam => P.encIndex p.secParam p.seedParam
  let encIn := encParamIndex SPRGParam encSPRGParam IdxFn encIdxFn
  have hparam : ComputableInPolyTime (fun x : ParamIndex SPRGParam IdxFn => x.param)
      encIn encSPRGParam :=
    encParamIndex_param_polyTime SPRGParam encSPRGParam IdxFn encIdxFn ComputableInPolyTime.id'
  have hidxWord : ComputableInPolyTime (fun x : ParamIndex SPRGParam IdxFn =>
      P.encIndex x.param.secParam x.param.seedParam x.index) encIn encBits :=
    encParamIndex_index_polyTime SPRGParam encSPRGParam IdxFn encIdxFn ComputableInPolyTime.id'
  have hctx := P.genPolyCtxOfWord_poly
  have hwords := evalG3TermsWord_poly P.prg
  have hcomp : ComputableInPolyTime
      (fun x : ParamIndex SPRGParam IdxFn =>
        encProd encSPRGParam encBits (x.param,
          encList encBits ((List.range (P.genPolyCtxOfWord x.param
            (P.encIndex x.param.secParam x.param.seedParam x.index)).bkt.outLen).map
            (evalG3TermsCoordWord P.prg (P.genPolyCtxOfWord x.param
              (P.encIndex x.param.secParam x.param.seedParam x.index))))))
      encIn encBits := by polytime
  refine hcomp.of_enc_eq fun x => ?_
  rw [encSparsePolyList_apply, encSparsePolyListFields, encBits_apply]
  congr 1
  simp only [Prod.mk.injEq, true_and]
  rw [P.evalG3TermsCoordWord_map_eq x.param x.index, ← encList_eq_encList_bits_map]

/-- Full `SPRGScheme` instantiation of the JLS21 Section 4 structured-seed PRG. -/
@[expose] noncomputable def toSPRGScheme : SPRGScheme where
  prime := P.prime
  prime_fact := P.prime_fact
  Index := P.Index
  encIndex := P.encIndex
  pubLen := P.pubLen
  privLen := P.privLen
  outLen := P.outLen
  idSamp := P.idSamp
  sdSamp := P.sdSamp
  eval := P.eval
  arithPoly :=
    { pubDeg := P.prg.zDegree + 1
      genPoly := P.genPoly
      genPoly_poly := P.genPoly_poly
      genPoly_length := fun p I => by
        simp [genPoly, bucketParams, jlsBucketParams]
      terms_valid := fun p I q hq t ht =>
        evalG3Terms_valid P.prg (P.bucketParams p.secParam p.seedParam) _ _ hq ht
      eval_eq_poly := fun _ _ _ _ _ => rfl }
  seedLen_bound := P.seedLen_bound
  stretch := P.stretch

/-! ### 3. Deterministic evaluator (`eval_poly`) certificate -/

/-- Uniform deterministic polynomial-time certificate for `Eval'` (`SPRGScheme.IsPPT.eval_poly`). -/
theorem eval_poly :
    ComputableInPolyTime
      (fun x : EvalInput SPRGParam
          (fun p => P.pubLen p.secParam p.seedParam) (fun p => P.privLen p.secParam p.seedParam)
          (fun p => P.prime p.secParam) (fun p => P.Index p.secParam p.seedParam) =>
        (⟨x.param, P.eval x.param.secParam x.param.seedParam x.index
          x.seeds.pubSeed x.seeds.privSeed⟩ :
          ParamOutput SPRGParam (fun p => P.outLen p.secParam p.seedParam)
            (fun p => P.prime p.secParam)))
      (encEvalInput SPRGParam encSPRGParam
        (fun p => P.pubLen p.secParam p.seedParam) (fun p => P.privLen p.secParam p.seedParam)
        (fun p => P.prime p.secParam) (fun p => P.Index p.secParam p.seedParam)
        (fun p => P.encIndex p.secParam p.seedParam))
      (encParamOutput SPRGParam encSPRGParam
        (fun p => P.outLen p.secParam p.seedParam) (fun p => P.prime p.secParam)) := by
  let pubF := fun p : SPRGParam => P.pubLen p.secParam p.seedParam
  let privF := fun p : SPRGParam => P.privLen p.secParam p.seedParam
  let primeF := fun p : SPRGParam => P.prime p.secParam
  let IdxF := fun p : SPRGParam => P.Index p.secParam p.seedParam
  let encIdxF := fun p : SPRGParam => P.encIndex p.secParam p.seedParam
  let encIn := encEvalInput SPRGParam encSPRGParam pubF privF primeF IdxF encIdxF
  let idIn := ComputableInPolyTime.id' (encIn := encIn)
  have hparam := encEvalInput_param_polyTime _ _ _ _ _ _ _ idIn
  have hidxWord := encEvalInput_index_polyTime _ _ _ _ _ _ _ idIn
  have hseedsWord := encEvalInput_seeds_polyTime _ _ _ _ _ _ _ idIn
  have hprime := P.prime_param_poly.comp' hparam
  have hpubDec := PrimeLWE.computableInPolyTime_decodeZModVecRows hprime
    (ComputableInPolyTime.undelimit.comp' hseedsWord)
  have hprivDec := PrimeLWE.computableInPolyTime_decodeZModVecRows hprime
    (ComputableInPolyTime.dropDelimited.comp' hseedsWord)
  have hctx := P.genPolyCtxOfWord_poly
  have hwords := evalG3TermsWord_poly P.prg
  let evFn (x : EvalInput SPRGParam pubF privF primeF IdxF) (polyWord : List Bool) : ℕ :=
    let q := primeF x.param
    let sWord := encSeedPair (pubF x.param) (privF x.param) q x.seeds
    evalSparsePolyWord q (PrimeLWE.decodeZModVecRows q (undelimit sWord))
      (PrimeLWE.decodeZModVecRows q (dropDelimited sWord)) polyWord
  have hframes : ComputableInPolyTime
      (fun x : EvalInput SPRGParam pubF privF primeF IdxF =>
        let ctx := P.genPolyCtxOfWord x.param (encIdxF x.param x.index)
        frames (encList encBits
          ((List.range ctx.bkt.outLen).map (evalG3TermsCoordWord P.prg ctx))))
      encIn (encList encBits) := by polytime
  have hstep : ComputableInPolyTime (fun p => evFn p.1 p.2) (encProd encIn encBits) encNat :=
    evalSparsePolyWord_poly.comp' (by polytime : ComputableInPolyTime
      (fun (x, polyWord) =>
        let p := primeF x.param
        let sWord := encSeedPair (pubF x.param) (privF x.param) p x.seeds
        (EvalPolyCtx.mk p (PrimeLWE.decodeZModVecRows p (undelimit sWord))
          (PrimeLWE.decodeZModVecRows p (dropDelimited sWord)), polyWord))
      (encProd encIn encBits) (encProd encEvalPolyCtx encBits))
  refine (hparam.prod (PrimeLWE.computableInPolyTime_encodeNatVec
    (ComputableInPolyTime.mapWithInput (f := evFn) hframes hstep))).encoding_comp.of_enc_eq
      fun x => ?_
  have hp : 0 < P.prime x.param.secParam := (Fact.out : Nat.Prime (P.prime x.param.secParam)).pos
  rw [encParamOutput_apply, encParamOutputFields, encBits_apply]
  congr 1
  simp only [Prod.mk.injEq, true_and, evFn, primeF, pubF, privF, encIdxF, encSeedPair_apply,
    encSeedPairFields, undelimit_encProd, dropDelimited_encProd,
    PrimeLWE.decodeZModVecRows_encZModVec, frames_encList, encBits_apply,
    P.evalG3TermsCoordWord_map_eq x.param x.index, List.map_map, Function.comp_def]
  symm
  refine PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by simp [genPoly, bucketParams, jlsBucketParams])
    (fun _ hy => (List.mem_map.mp hy).elim fun q ⟨_, hq⟩ =>
      hq ▸ (evalSparsePolyWord_spec hp x.seeds.pubSeed x.seeds.privSeed q).1) fun j => ?_
  have hj : j.val < (P.genPoly x.param x.index).length := by
    simp [genPoly, bucketParams, jlsBucketParams]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]
  change _ = MvPolynomial.eval (Sum.elim x.seeds.pubSeed x.seeds.privSeed)
    (sparsePolyToMvPoly _ _ ((P.genPoly x.param x.index).getD j.val []))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact (evalSparsePolyWord_spec hp x.seeds.pubSeed x.seeds.privSeed
    ((P.genPoly x.param x.index)[j.val]'hj)).2

end JLS21SPRGParams

end Cslib.Crypto.Obfuscation.SPRG
