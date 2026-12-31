/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Deterministic polynomial-time seed-assembly encoder for JLS21 `sPRG`

Certifies the deterministic word-level seed-assembly pass consumed by `JLS21SPRGParams.sdSamp_ppt`
([JainLinSahai2021], `arXiv:2008.09317v1`, Section 4, pp. 10-19), pairing the computable
word-level encoder immediately with its semantic agreement theorem to
`JLS21SPRGParams.assembleSeeds`:

1. **Core state computation (`SeedCtx`, `SeedCore`, `computeSeedCore`, `computeSeedCore_poly`):**
   computes `b = A * s + e + σ`, bad-output indicator bits, bucket capacity/rank `flag`, and
   sparse correction values `G(σ)_j - P_j(b - A * s)` in uniform polynomial time.
2. **Seed-pair word assembly (`assembleSeedsWordFromCore`, `assembleSeedsWordFromCore_poly`):**
   encodes `pubSeed = Fin.snoc b flag` and `privSeed = privPack (sBar^{⊗ h}) U V` directly from
   `SeedCore` in uniform polynomial time.
3. **Semantic agreement (`JLS21SPRGParams.assembleSeedsWord_eq`):** proves that running
   `computeSeedCore` followed by `assembleSeedsWordFromCore` on a decoded `P.genPolyCtxOfWord`
   index matches `encParamSeedPair` of `P.assembleSeeds` identically.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.SeedCtx`, `encSeedCtx`, `SeedCore`, `encSeedCore`,
  `computeSeedCore`, `assembleSeedsWordFromCore`: decoded contexts and deterministic word-level
  seed-assembly encoder.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.computeSeedCore_poly`, `assembleSeedsWordFromCore_poly`:
  polynomial-time certificates for deterministic `SdSamp'` seed assembly.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.assembleSeedsWord_eq`: exact semantic agreement
  between word-level seed assembly and `JLS21SPRGParams.assembleSeeds`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`):
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger), and
  `CslibFrontier/Foundations/Data/List/RowMajor.lean` (Erik Demaine, Christian Reitwiessner).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Crypto Cslib.Crypto.FieldLPN
open Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### 1. Private tensor-power, active-rank, and factor-entry helpers -/

private def tensorListAux (p : ℕ) (v : List ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | h + 1 => (tensorListAux p v h).flatMap fun tv => v.map fun x0 => (x0 * tv) % p

private theorem length_tensorListAux (p : ℕ) (v : List ℕ) :
    ∀ h : ℕ, (tensorListAux p v h).length = v.length ^ h
  | 0 => by simp [tensorListAux]
  | h + 1 => by
    simp only [tensorListAux, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      length_tensorListAux p v h, List.length_map, pow_succ]

private theorem tensorListAux_lt {p : ℕ} (hp : 0 < p) (v : List ℕ) :
    ∀ (h : ℕ), ∀ x ∈ tensorListAux p v h, x < p
  | 0, x, hx => by
    simp only [tensorListAux, List.mem_singleton] at hx
    subst hx
    exact Nat.mod_lt _ hp
  | h + 1, x, hx => by
    simp only [tensorListAux, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx
    exact Nat.mod_lt _ hp

private theorem tensorListAux_getD_cast {ℓ p : ℕ} (v : List ℕ) (hv : v.length = ℓ + 1)
    (s : Fin ℓ → ZMod p) (hcast : ∀ r : Fin (ℓ + 1), (v.getD r.val 0 : ZMod p) = sBar s r) :
    ∀ (h : ℕ) (idx : Fin ((ℓ + 1) ^ h)),
      ((tensorListAux p v h).getD idx.val 0 : ZMod p) =
        tensorPow h (sBar s) (finFunctionFinEquiv.symm idx)
  | 0, idx => by
    have h0 : idx.val = 0 := by simpa using idx.isLt
    simp [tensorListAux, h0, tensorPow]
  | h + 1, idx => by
    have hqLt : idx.val / (ℓ + 1) < (ℓ + 1) ^ h := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos ℓ), mul_comm, ← pow_succ']
      exact idx.isLt
    have hrLt : idx.val % (ℓ + 1) < ℓ + 1 := Nat.mod_lt _ (Nat.succ_pos ℓ)
    have hflat : (tensorListAux p v (h + 1)).getD idx.val 0 =
        (v.getD (idx.val % (ℓ + 1)) 0 * (tensorListAux p v h).getD (idx.val / (ℓ + 1)) 0) % p := by
      have hlen : idx.val / (ℓ + 1) < (tensorListAux p v h).length := by
        simpa [length_tensorListAux, hv] using hqLt
      conv_lhs => rw [tensorListAux, List.flatMap_def, ← Nat.div_add_mod' idx.val (ℓ + 1)]
      rw [Cslib.ForMathlib.List.flatten_getD_of_length_eq _ (ℓ + 1)
        (fun b hb => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
          simp [hv])
        (idx.val / (ℓ + 1)) (idx.val % (ℓ + 1)) hrLt]
      simp [List.getD_eq_getElem?_getD, hlen, hv, hrLt]
    rw [hflat, ZMod.natCast_mod, Nat.cast_mul, hcast ⟨idx.val % (ℓ + 1), hrLt⟩,
      tensorListAux_getD_cast v hv s hcast h ⟨idx.val / (ℓ + 1), hqLt⟩]
    have h0 : finFunctionFinEquiv.symm idx 0 = ⟨idx.val % (ℓ + 1), hrLt⟩ :=
      Fin.ext (by simp [finFunctionFinEquiv_symm_apply_val])
    have hsucc (r : Fin h) : finFunctionFinEquiv.symm idx r.succ =
        finFunctionFinEquiv.symm (⟨idx.val / (ℓ + 1), hqLt⟩ : Fin ((ℓ + 1) ^ h)) r :=
      Fin.ext (by simp [finFunctionFinEquiv_symm_apply_val, pow_succ', Nat.div_div_eq_div_mul])
    simp [tensorPow, Fin.prod_univ_succ, h0, hsucc]

private theorem tensorListAux_poly :
    ∀ h : ℕ, ComputableInPolyTime
      (fun (p, v) => tensorListAux p v h) (encProd encNat (encList encNat)) (encList encNat)
  | 0 => by
    unfold tensorListAux
    polytime
  | h + 1 => by
    have ih := tensorListAux_poly h
    unfold tensorListAux
    polytime

private def activeRankNat (B : ℕ) (φList : List ℕ) (badList : List Bool) (j : ℕ) : ℕ :=
  let bkt := φList.getD j 0 % B
  ((List.range j).filter fun j' => (φList.getD j' 0 % B == bkt) && badList.getD j' false).length

private theorem activeRankNat_eq {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool)
    (badList : List Bool) (hbad : ∀ j : Fin m, badList.getD j.val false = act j) (j : Fin m) :
    activeRankNat B (finVecToNatList φ) badList j.val = activeRank φ act j := by
  dsimp only [activeRankNat, finVecToNatList, activeRank]
  have hmodj : (List.ofFn fun k => (φ k).val).getD j.val 0 % B = (φ j).val := by
    simp [List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  rw [hmodj, ← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  refine Finset.card_bij (fun a _ => ⟨a.val, a.isLt.trans j.isLt⟩)
    (fun a ha => by
      have haM := a.isLt.trans j.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, haM, ↓reduceDIte, Option.getD_some,
        Nat.mod_eq_of_lt (φ ⟨a.val, haM⟩).isLt, beq_iff_eq] at ha
      have haAct : act ⟨a.val, haM⟩ = true := by
        simpa [List.getD_eq_getElem?_getD] using (hbad ⟨a.val, haM⟩).symm.trans ha.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, Fin.ext ha.1, haAct⟩)
    (fun _ _ _ _ eq => Fin.ext (Fin.mk.inj eq))
    (fun j' hj' => by
      obtain ⟨-, hlt, hφ, hact⟩ := Finset.mem_filter.mp hj'
      refine ⟨⟨j'.val, hlt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      rw [hbad j', hact]
      simp [List.getD_eq_getElem?_getD, j'.isLt, hφ, Nat.mod_eq_of_lt (φ j).isLt])

private def factorUEntryNat (p : ℕ) (P : BucketParams) (φList : List ℕ) (badList : List Bool)
    (i k a : ℕ) : ℕ :=
  ((List.range P.outLen).filter fun j =>
    (φList.getD j 0 % P.numBuckets == i) &&
    badList.getD j false &&
    (activeRankNat P.numBuckets φList badList j == a) &&
    ((canonicalSlotNat P φList j).1 == k)).length % p

private def factorVEntryNat (p : ℕ) (P : BucketParams) (φList : List ℕ) (badList : List Bool)
    (corrList : List ℕ) (i a l : ℕ) : ℕ :=
  (List.range P.outLen).foldl (fun acc j =>
    if (φList.getD j 0 % P.numBuckets == i) &&
       badList.getD j false &&
       (activeRankNat P.numBuckets φList badList j == a) &&
       ((canonicalSlotNat P φList j).2 == l) then
      safeMod (acc + corrList.getD j 0) p
    else acc) 0

private theorem factorUEntryNat_cast {p : ℕ} (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (act : Fin P.outLen → Bool) (badList : List Bool)
    (hbad : ∀ j : Fin P.outLen, badList.getD j.val false = act j)
    (i : Fin P.numBuckets) (k : Fin P.matDim) (a : Fin P.rankCap) :
    (factorUEntryNat p P (finVecToNatList φ) badList i.val k.val a.val : ZMod p) =
      factorU (R := ZMod p) P.rankCap φ (canonicalSlot (s := P.matDim) φ) act i k a := by
  dsimp only [factorUEntryNat, factorU, Matrix.of_apply]
  rw [ZMod.natCast_mod, Finset.sum_boole]
  congr 1
  rw [← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  congr 1
  ext j
  have hφj : (finVecToNatList φ).getD j.val 0 % P.numBuckets = (φ j).val := by
    simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bucketFiber, Bool.and_eq_true,
    hφj, hbad j, activeRankNat_eq φ act badList hbad j, canonicalSlotNat_eq P φ j,
    beq_iff_eq, Fin.ext_iff, and_assoc]

private theorem factorVEntryNat_spec {p : ℕ} (hp : 0 < p) (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (act : Fin P.outLen → Bool) (badList : List Bool)
    (hbad : ∀ j : Fin P.outLen, badList.getD j.val false = act j)
    (corr : Fin P.outLen → ZMod p) (corrList : List ℕ)
    (hcorr : ∀ j : Fin P.outLen, (corrList.getD j.val 0 : ZMod p) = corr j)
    (i : Fin P.numBuckets) (a : Fin P.rankCap) (l : Fin P.matDim) :
    factorVEntryNat p P (finVecToNatList φ) badList corrList i.val a.val l.val < p ∧
      (factorVEntryNat p P (finVecToNatList φ) badList corrList i.val a.val l.val : ZMod p) =
        factorV P.rankCap φ (canonicalSlot (s := P.matDim) φ) act corr i a l := by
  have : NeZero p := ⟨hp.ne'⟩
  let pred (j : ℕ) : Bool :=
    ((finVecToNatList φ).getD j 0 % P.numBuckets == i.val) && badList.getD j false &&
      (activeRankNat P.numBuckets (finVecToNatList φ) badList j == a.val) &&
      ((canonicalSlotNat P (finVecToNatList φ) j).2 == l.val)
  have haux (k : ℕ) (hk : k ≤ P.outLen) :
      let res := (List.range k).foldl (fun acc j =>
        if pred j then safeMod (acc + corrList.getD j 0) p else acc) 0
      res < p ∧ (res : ZMod p) = ∑ j : Fin P.outLen with j.val < k,
        if pred j.val then corr j else 0 := by
    induction k with
    | zero => simp [hp]
    | succ k ih =>
      obtain ⟨hlt, hcast⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsplit : (Finset.univ.filter fun j : Fin P.outLen => j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin P.outLen => j.val < k) :=
        Finset.ext fun j => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
      rw [hsplit, Finset.sum_insert (by simp)]
      by_cases hpk : pred k = true
      · simp only [hpk, ↓reduceIte]
        refine ⟨by
          rw [safeMod_eq_mod _ hp]
          exact Nat.mod_lt _ hp, ?_⟩
        rw [safeMod_eq_mod _ hp, ZMod.natCast_mod, Nat.cast_add, hcast, hcorr ⟨k, hk⟩]
        ring
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨hlt, hcast⟩
  obtain ⟨hlt, hcast⟩ := haux P.outLen le_rfl
  refine ⟨hlt, ?_⟩
  rw [factorVEntryNat, hcast, factorV, Matrix.of_apply]
  have huniv : (Finset.univ.filter fun j : Fin P.outLen => j.val < P.outLen) = Finset.univ :=
    Finset.ext fun j => by simp
  rw [huniv, bucketFiber, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hφj : (finVecToNatList φ).getD j.val 0 % P.numBuckets = (φ j).val := by
    simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  simp only [pred, hφj, hbad j, activeRankNat_eq φ act badList hbad j,
    canonicalSlotNat_eq P φ j, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]
  by_cases hφ : (φ j).val = i.val <;> simp [hφ, and_assoc]

/-! ### 2. `SeedCtx`, `SeedCore`, and polynomial-time seed-assembly encoder -/

/-- Decoded inputs to deterministic `SdSamp'` seed assembly. -/
structure SeedCtx where
  /-- Runtime `(κ, n)` parameter. -/
  param : SPRGParam
  /-- Prime modulus `p`. -/
  prime : ℕ
  /-- Sample count `n_prg`. -/
  sampleLen : ℕ
  /-- Secret dimension `ℓ`. -/
  secDim : ℕ
  /-- Bucket parameters and decoded `φ`. -/
  bkt : BucketCtx
  /-- Decoded rows of `A`. -/
  aRows : List (List ℕ)
  /-- Sampled PRG seed bits `σ`. -/
  sigmaBits : List Bool
  /-- Sampled LPN secret vector `s`. -/
  sList : List ℕ
  /-- Sampled LPN noise vector `e`. -/
  eList : List ℕ

/-- Framed encoding of `SeedCtx`: `encUnary` for `sampleLen`/`secDim`, `encNat` for
`prime`/`aRows`/`sList`/`eList`, `encSPRGParam` for `param`, `encBucketCtx` for `bkt`, and
`encBits` for `sigmaBits`. -/
enc_structure encSeedCtx : SeedCtx where
  param : encSPRGParam, prime : encNat, sampleLen : encUnary, secDim : encUnary,
  bkt : encBucketCtx, aRows : (encList (encList encNat)),
  sigmaBits : encBits, sList : (encList encNat), eList : (encList encNat)

/-- Intermediate deterministic seed-assembly state (`b`, `bad`, `flag`, `corr`). -/
structure SeedCore where
  /-- Input context. -/
  ctx : SeedCtx
  /-- Public vector `b = A * s + e + σ`. -/
  bList : List ℕ
  /-- Bad-output indicator bits. -/
  badList : List Bool
  /-- Honest bucket flag `bucketFlag`. -/
  flag : Bool
  /-- Sparse correction values `G(σ)_j - P_j(b - A*s)`. -/
  corrList : List ℕ

/-- Framed encoding of `SeedCore`: `encSeedCtx` for `ctx`, `encList encNat` for `bList`/`corrList`,
`encBits` for `badList`, and `encBool` for `flag`. -/
enc_structure encSeedCore : SeedCore where
  ctx : encSeedCtx, bList : (encList encNat), badList : encBits, flag : encBool,
  corrList : (encList encNat)

/-- Compute `(bList, badList, flag, corrList)` deterministically from `SeedCtx`. -/
def computeSeedCore (G : PRG.NC0PRGFamily) (ctx : SeedCtx) : SeedCore :=
  let bList := (List.range ctx.sampleLen).map fun i =>
    let dot := (List.range ctx.secDim).foldl (fun acc c =>
      safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
        ctx.prime) 0
    (dot + ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime
  let badList := (List.range ctx.bkt.outLen).map fun j =>
    (activeMonomials G ctx.sampleLen j).any fun t =>
      t.vars.any fun i => decide (ctx.eList.getD i 0 % ctx.prime ≠ 0)
  let flag :=
    decide (((List.range ctx.bkt.outLen).filter fun j => badList.getD j false).length ≤
      ctx.bkt.badCap) &&
    underCapacityNat ctx.bkt.toParams ctx.bkt.phiList &&
    (List.range ctx.bkt.numBuckets).all fun i =>
      decide (((List.range ctx.bkt.outLen).filter fun j =>
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets == i) && badList.getD j false).length ≤
        ctx.bkt.rankCap)
  let xList := (List.range ctx.sampleLen).map fun i =>
    (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime
  let corrList := (List.range ctx.bkt.outLen).map fun j =>
    modDiff ctx.prime (if truncEvalBit G ctx.sampleLen j ctx.sigmaBits then 1 else 0)
      (prgPolyEvalNat G ctx.prime ctx.sampleLen xList j)
  ⟨ctx, bList, badList, flag, corrList⟩

/-- Encode `ParamSeedPair` directly from `SeedCore`. -/
def assembleSeedsWordFromCore (G : PRG.NC0PRGFamily) (sc : SeedCore) : List Bool :=
  let c := sc.ctx
  let h := halfDeg G.zDegree
  let pubList := sc.bList ++ [(if sc.flag then 1 else 0) % c.prime]
  let sBarList := (List.range c.secDim).map (fun r => c.sList.getD r 0 % c.prime) ++ [1 % c.prime]
  let tList := tensorListAux c.prime sBarList h
  let uList := if sc.flag then
      (List.range c.bkt.numBuckets).flatMap fun i =>
        (List.range c.bkt.matDim).flatMap fun k =>
          (List.range c.bkt.rankCap).map fun a =>
            factorUEntryNat c.prime c.bkt.toParams c.bkt.phiList sc.badList i k a
    else (List.range (c.bkt.numBuckets * c.bkt.matDim * c.bkt.rankCap)).map fun _ => 0
  let vList := if sc.flag then
      (List.range c.bkt.numBuckets).flatMap fun i =>
        (List.range c.bkt.rankCap).flatMap fun a =>
          (List.range c.bkt.matDim).map fun l =>
            factorVEntryNat c.prime c.bkt.toParams c.bkt.phiList sc.badList sc.corrList i a l
    else (List.range (c.bkt.numBuckets * c.bkt.rankCap * c.bkt.matDim)).map fun _ => 0
  let privList := (tList ++ uList) ++ vList
  encProd encSPRGParam encBits (c.param,
    encProd encBits encBits (PrimeLWE.encodeNatVec pubList, PrimeLWE.encodeNatVec privList))

private theorem bList_poly :
    ComputableInPolyTime
      (fun ctx : SeedCtx =>
        (List.range ctx.sampleLen).map fun i =>
          let dot := (List.range ctx.secDim).foldl (fun acc c =>
            safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
              ctx.prime) 0
          (dot + ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime)
      encSeedCtx (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun ((((ctx : SeedCtx), (row : List ℕ)), acc), c) =>
        safeMod (acc + row.getD c 0 * (ctx.sList.getD c 0 % ctx.prime)) ctx.prime)
      (encProd (encProd (encProd encSeedCtx (encList encNat)) encNat) encUnary) encNat := by
    polytime
  have hdot : ComputableInPolyTime
      (fun (ctx, i) => (List.range ctx.secDim).foldl (fun acc c =>
        safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
          ctx.prime) 0) (encProd encSeedCtx encUnary) encNat :=
    ComputableInPolyTime.foldlWith_nat_le
      (par := fun (p : SeedCtx × ℕ) => (p.1, p.1.aRows.getD p.2 []))
      (list := fun (p : SeedCtx × ℕ) => List.range p.1.secDim)
      (init := fun _ => 0) (bound := fun (p : SeedCtx × ℕ) => p.1.prime)
      (step := fun (par : SeedCtx × List ℕ) acc c =>
        safeMod (acc + par.2.getD c 0 * (par.1.sList.getD c 0 % par.1.prime)) par.1.prime)
      (by polytime) (by polytime) (by polytime) (by polytime) hstep
      (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => safeMod_le _ _)
  polytime

/-- `computeSeedCore G` is computable in polynomial time. -/
theorem computeSeedCore_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (computeSeedCore G) encSeedCtx encSeedCore := by
  have hbList := bList_poly
  have hact := activeMonomials_poly G
  have huc := underCapacityNat_poly
  have htr := truncEvalBit_poly G
  have hprg := prgPolyEvalNat_poly G
  have hbad : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).badList)
      encSeedCtx encBits := by
    unfold computeSeedCore
    have hinner : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => (activeMonomials G ctx.sampleLen j).any fun t =>
          t.vars.any fun i => decide (ctx.eList.getD i 0 % ctx.prime ≠ 0))
        (encProd encSeedCtx encUnary) encBool := by polytime
    polytime
  have hflag : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).flag)
      encSeedCtx encBool := by
    have hphiMod : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets)
        (encProd encSeedCtx encUnary) encNat := by polytime
    unfold computeSeedCore
    polytime
  have hcorr : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).corrList)
      encSeedCtx (encList encNat) := by
    have hbit : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) =>
          if truncEvalBit G ctx.sampleLen j ctx.sigmaBits then 1 else 0)
        (encProd encSeedCtx encUnary) encNat := by polytime
    have hxList : ComputableInPolyTime
        (fun ctx : SeedCtx => (List.range ctx.sampleLen).map fun i =>
          (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime)
        encSeedCtx (encList encNat) := by polytime
    have hval : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) =>
          prgPolyEvalNat G ctx.prime ctx.sampleLen
            ((List.range ctx.sampleLen).map fun i =>
              (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime) j)
        (encProd encSeedCtx encUnary) encNat :=
      hprg.comp' (by polytime : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => PrgPolyEvalArg.mk ctx.prime ctx.sampleLen
          ((List.range ctx.sampleLen).map fun i =>
            (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime) j)
        (encProd encSeedCtx encUnary) encPrgPolyEvalArg)
    dsimp only [computeSeedCore, modDiff]
    polytime
  exact encSeedCore_mk_polyTime ComputableInPolyTime.id' hbList hbad hflag hcorr

private theorem activeRankNat_poly :
    ComputableInPolyTime (fun ((bkt, bl), j) => activeRankNat bkt.numBuckets bkt.phiList bl j)
      (encProd (encProd encBucketCtx encBits) encUnary) encUnary := by
  unfold activeRankNat
  polytime

private theorem factorVEntryNat_poly :
    ComputableInPolyTime
      (fun (((sc, i), a), l) =>
        factorVEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList
          sc.badList sc.corrList i a l)
      (encProd (encProd (encProd encSeedCore encUnary) encUnary) encUnary) encNat := by
  have hark := activeRankNat_poly
  have hslot := canonicalSlotNat_poly
  let encIAL := encProd (encProd (encProd encSeedCore encUnary) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun ((((((sc : SeedCore), i), a), l), acc), j) =>
        if (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
           (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
           ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).2 == l) then
          safeMod (acc + sc.corrList.getD j 0) sc.ctx.prime
        else acc) (encProd (encProd encIAL encNat) encUnary) encNat := by polytime
  exact ComputableInPolyTime.foldlWith_nat_le
    (par := fun x : (((SeedCore × ℕ) × ℕ) × ℕ) => x)
    (list := fun (((sc, _), _), _) => List.range sc.ctx.bkt.outLen)
    (init := fun _ => 0) (bound := fun (((sc, _), _), _) => sc.ctx.prime)
    (step := fun (((sc, i), a), l) acc j =>
      if (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
         (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
         ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).2 == l) then
        safeMod (acc + sc.corrList.getD j 0) sc.ctx.prime
      else acc)
    (by polytime) (by polytime) (by polytime) (by polytime) hstep
    (fun _ => Nat.zero_le _) (fun _ _ _ _ hacc => by
      dsimp only
      split_ifs
      · exact safeMod_le _ _
      · exact hacc)

/-- `assembleSeedsWordFromCore G` is computable in polynomial time. -/
theorem assembleSeedsWordFromCore_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (assembleSeedsWordFromCore G) encSeedCore encBits := by
  have hten := tensorListAux_poly (halfDeg G.zDegree)
  have hark := activeRankNat_poly
  have hslot := canonicalSlotNat_poly
  have hvEnt := factorVEntryNat_poly
  have huEnt : ComputableInPolyTime
      (fun (((sc : SeedCore), i), k, a) =>
        factorUEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList sc.badList i k a)
      (encProd (encProd encSeedCore encUnary) (encProd encUnary encUnary)) encNat := by
    change ComputableInPolyTime
      (fun (((sc : SeedCore), i), k, a) =>
        ((List.range sc.ctx.bkt.outLen).filter fun j =>
          (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
          (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
          ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).1 == k)).length %
          sc.ctx.prime)
      (encProd (encProd encSeedCore encUnary) (encProd encUnary encUnary)) encNat
    polytime
  let tF (sc : SeedCore) : List ℕ := tensorListAux sc.ctx.prime
    ((List.range sc.ctx.secDim).map (fun r => sc.ctx.sList.getD r 0 % sc.ctx.prime) ++
      [1 % sc.ctx.prime]) (halfDeg G.zDegree)
  let uF (sc : SeedCore) : List ℕ :=
    if sc.flag then
      (List.range sc.ctx.bkt.numBuckets).flatMap fun i =>
        (List.range sc.ctx.bkt.matDim).flatMap fun k =>
          (List.range sc.ctx.bkt.rankCap).map fun a =>
            factorUEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList sc.badList i k a
    else (List.range (sc.ctx.bkt.numBuckets * sc.ctx.bkt.matDim * sc.ctx.bkt.rankCap)).map
      fun _ => 0
  let vF (sc : SeedCore) : List ℕ :=
    if sc.flag then
      (List.range sc.ctx.bkt.numBuckets).flatMap fun i =>
        (List.range sc.ctx.bkt.rankCap).flatMap fun a =>
          (List.range sc.ctx.bkt.matDim).map fun l =>
            factorVEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList
              sc.badList sc.corrList i a l
    else (List.range (sc.ctx.bkt.numBuckets * sc.ctx.bkt.rankCap * sc.ctx.bkt.matDim)).map
      fun _ => 0
  have htList : ComputableInPolyTime tF encSeedCore (encList encNat) := by
    dsimp only [tF]
    polytime
  have huList : ComputableInPolyTime uF encSeedCore (encList encNat) := by
    dsimp only [uF]
    polytime
  have hvList : ComputableInPolyTime vF encSeedCore (encList encNat) := by
    dsimp only [vF]
    polytime
  have hpubEnc := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime
      (fun sc : SeedCore => sc.bList ++ [(if sc.flag then 1 else 0) % sc.ctx.prime])
      encSeedCore (encList encNat))
  have hprivEnc := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime (fun sc => (tF sc ++ uF sc) ++ vF sc)
      encSeedCore (encList encNat))
  change ComputableInPolyTime
    (fun sc : SeedCore => encProd encSPRGParam encBits (sc.ctx.param,
      encProd encBits encBits (PrimeLWE.encodeNatVec
        (sc.bList ++ [(if sc.flag then 1 else 0) % sc.ctx.prime]),
        PrimeLWE.encodeNatVec ((tF sc ++ uF sc) ++ vF sc)))) encSeedCore encBits
  polytime

/-! ### 3. Semantic agreement with `JLS21SPRGParams.assembleSeeds` -/

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

private def honestSeedCtx (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) : SeedCtx :=
  let bp := P.bucketParams κ n
  ⟨⟨κ, n⟩, P.prime κ, P.sampleLen κ n, P.secDim κ n,
    ⟨bp.outLen, bp.numBuckets, bp.matDim, bp.rankCap, bp.badCap, finVecToNatList idx.bucketMap⟩,
    matrixToNatRows idx.matrix, σList, sList, eList⟩

private theorem foldl_range_safeMod_cast (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ) (k : ℕ) :
    (((List.range k).foldl (fun acc c => safeMod (acc + f c) p) 0 : ℕ) : ZMod p) =
      ∑ c ∈ Finset.range k, (f c : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, safeMod_eq_mod _ hp,
      ZMod.natCast_mod, Nat.cast_add, ih, Finset.sum_range_succ]

private theorem seedCore_bList_cast (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) (i : Fin (P.sampleLen κ n)) :
    ((computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)).bList.getD i.val 0 :
      ZMod (P.prime κ)) =
      (idx.matrix *ᵥ listToZModVec (P.secDim κ n) (P.prime κ) sList +
        listToZModVec (P.sampleLen κ n) (P.prime κ) eList +
        fun r => boolToZMod (P.prime κ) (BitString.ofList (P.sampleLen κ n) σList r)) i := by
  dsimp only [computeSeedCore, honestSeedCtx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
    Option.getD_some, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
    foldl_range_safeMod_cast _ (Fact.out : Nat.Prime (P.prime κ)).pos, ← Fin.sum_univ_eq_sum_range]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, matrixToNatRows, listToZModVec,
    BitString.ofList, List.getD_eq_getElem?_getD, i.isLt, Fin.is_lt, List.getElem?_ofFn,
    ↓reduceDIte, Option.getD_some, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val]
  cases σList[i.val]?.getD false <;> simp

private theorem seedCore_badList_eq (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) (j : Fin (P.bucketParams κ n).outLen) :
    (computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)).badList.getD j.val false =
      decide (j ∈ badOutputs
        (fun r : Fin (P.bucketParams κ n).outLen => depVars P.prg (P.sampleLen κ n) r.val)
        (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)) := by
  dsimp only [computeSeedCore, honestSeedCtx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
    Option.getD_some, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, mem_badOutputs]
  constructor
  · rintro ⟨t, ht, hvars⟩
    obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp hvars
    have hne' : eList.getD i 0 % P.prime κ ≠ 0 := decide_eq_true_eq.mp hne
    have hiLt := (activeMonomials_mem_spec P.prg _ _ ht).2.2.1 i hi
    refine ⟨⟨i, hiLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      List.any_eq_true.mpr ⟨t, ht, by simp [hi]⟩⟩, fun hz => hne' ?_⟩
    simpa [listToZModVec, ZMod.val_natCast] using congrArg ZMod.val hz
  · rintro ⟨i, hiDep, hne⟩
    simp only [depVars, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at hiDep
    obtain ⟨t, ht, hiMem⟩ := hiDep
    refine ⟨t, ht, List.any_eq_true.mpr ⟨i.val, hiMem, decide_eq_true fun hz => hne ?_⟩⟩
    dsimp only [listToZModVec]
    rw [← ZMod.natCast_mod, hz, Nat.cast_zero]

private theorem range_filter_length_eq_card {m : ℕ} (p : ℕ → Bool) (S : Finset (Fin m))
    (hp : ∀ j : Fin m, p j.val = true ↔ j ∈ S) :
    ((List.range m).filter p).length = S.card := by
  rw [← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  congr 1
  ext j
  simpa using hp j

private theorem seedCore_flag_eq (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) :
    (computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)).flag =
      bucketFlag (P.bucketParams κ n) idx.bucketMap
        (badOutputs (fun r : Fin (P.bucketParams κ n).outLen =>
          depVars P.prg (P.sampleLen κ n) r.val)
          (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)) := by
  rcases idx with ⟨A, φ⟩
  let bp := P.bucketParams κ n
  let φ' : Fin bp.outLen → Fin bp.numBuckets := φ
  let sc := computeSeedCore P.prg (P.honestSeedCtx κ n ⟨A, φ⟩ σList sList eList)
  let bad := badOutputs (fun r : Fin bp.outLen => depVars P.prg (P.sampleLen κ n) r.val)
    (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)
  have hbadEq : ∀ j : Fin bp.outLen, sc.badList.getD j.val false = decide (j ∈ bad) :=
    P.seedCore_badList_eq κ n ⟨A, φ⟩ σList sList eList
  have htot :
      ((List.range bp.outLen).filter fun j => sc.badList.getD j false).length = bad.card :=
    range_filter_length_eq_card _ bad fun j => by rw [hbadEq j, decide_eq_true_eq]
  have hcnt (i : Fin bp.numBuckets) :
      ((List.range bp.outLen).filter fun j =>
        ((finVecToNatList φ').getD j 0 % bp.numBuckets == i.val) &&
          sc.badList.getD j false).length = (bucketFiber φ' i ∩ bad).card :=
    range_filter_length_eq_card _ (bucketFiber φ' i ∩ bad) fun j => by
      have hφj : (finVecToNatList φ').getD j.val 0 % bp.numBuckets = (φ' j).val := by
        simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ' j).isLt]
      rw [Bool.and_eq_true, hφj, hbadEq j, beq_iff_eq, decide_eq_true_eq, Finset.mem_inter,
        mem_bucketFiber, Fin.ext_iff]
  change (decide (((List.range bp.outLen).filter fun j => sc.badList.getD j false).length ≤
      bp.badCap) && underCapacityNat bp (finVecToNatList φ') &&
    (List.range bp.numBuckets).all fun i => decide (((List.range bp.outLen).filter fun j =>
      ((finVecToNatList φ').getD j 0 % bp.numBuckets == i) &&
        sc.badList.getD j false).length ≤ bp.rankCap)) = bucketFlag bp φ' bad
  dsimp only [bucketFlag]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, underCapacityNat_eq, htot]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun i => ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun i hi => ?_⟩⟩
  · rw [← hcnt i]
    exact h3 i.val (List.mem_range.mpr i.isLt)
  · rw [hcnt ⟨i, List.mem_range.mp hi⟩]
    exact h3 ⟨i, List.mem_range.mp hi⟩

private theorem seedCore_corrList_cast (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) (j : Fin (P.bucketParams κ n).outLen) :
    let σ := BitString.ofList (P.sampleLen κ n) σList
    let s := listToZModVec (P.secDim κ n) (P.prime κ) sList
    let e := listToZModVec (P.sampleLen κ n) (P.prime κ) eList
    let b := idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
    ((computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)).corrList.getD j.val 0 :
      ZMod (P.prime κ)) =
      boolToZMod (P.prime κ)
        (truncEval P.prg (P.sampleLen κ n) (P.bucketParams κ n).outLen σ j) -
        prgPolyEval P.prg (P.prime κ) (P.sampleLen κ n) j.val (b - idx.matrix *ᵥ s) := by
  intro σ s e b
  have hp : 0 < P.prime κ := (Fact.out : Nat.Prime (P.prime κ)).pos
  dsimp only [computeSeedCore, honestSeedCtx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
    Option.getD_some, natCast_modDiff hp]
  have hbit : ((if truncEvalBit P.prg (P.sampleLen κ n) j.val σList then 1 else 0 : ℕ) :
      ZMod (P.prime κ)) =
      boolToZMod (P.prime κ)
        (truncEval P.prg (P.sampleLen κ n) (P.bucketParams κ n).outLen σ j) := by
    have heq : truncEvalBit P.prg (P.sampleLen κ n) j.val σList =
        truncEval P.prg (P.sampleLen κ n) (P.bucketParams κ n).outLen σ j := by
      dsimp only [truncEvalBit, truncEval, σ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      split_ifs <;> rfl
    rw [heq]
    cases truncEval P.prg (P.sampleLen κ n) (P.bucketParams κ n).outLen σ j <;> simp
  have hpoly := prgPolyEvalNat_cast P.prg hp (b - idx.matrix *ᵥ s)
    ((List.range (P.sampleLen κ n)).map fun i =>
      (eList.getD i 0 + (if σList.getD i false then 1 else 0)) % P.prime κ)
    (by simp) (fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
        Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add]
      dsimp only [b, e, σ, BitString.ofList]
      simp only [Pi.sub_apply, Pi.add_apply, listToZModVec, List.getD_eq_getElem?_getD]
      cases σList.getD i.val false <;> simp [boolToZMod] <;> ring) j.val
  rw [hbit, hpoly]

private theorem assembleSeedsWord_pub_eq (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) :
    let sc := computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)
    PrimeLWE.encodeNatVec (sc.bList ++ [(if sc.flag then 1 else 0) % P.prime κ]) =
      PrimeLWE.encZModVec (P.pubLen κ n) (P.prime κ)
        (P.assembleSeeds κ n idx (BitString.ofList (P.sampleLen κ n) σList)
          (listToZModVec (P.secDim κ n) (P.prime κ) sList)
          (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)).pubSeed := by
  intro sc
  have hb : sc.bList.length = P.sampleLen κ n := by simp [sc, computeSeedCore, honestSeedCtx]
  dsimp only [pubLen, assembleSeeds]
  refine PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by simp [hb]) (fun _ hx => by
    simp only [sc, computeSeedCore, honestSeedCtx, List.mem_append, List.mem_map,
      List.mem_singleton] at hx
    rcases hx with ⟨_, _, rfl⟩ | rfl <;> exact Nat.mod_lt _ (Fact.out : Nat.Prime (P.prime κ)).pos)
    (Fin.lastCases ?_ fun i => ?_)
  · rw [List.getD_eq_getElem?_getD, Fin.val_last, List.getElem?_append_right hb.le, hb,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ZMod.natCast_mod,
      P.seedCore_flag_eq, Fin.snoc_last]
    cases bucketFlag (P.bucketParams κ n) idx.bucketMap _ <;> simp
  · rw [List.getD_eq_getElem?_getD, Fin.val_castSucc, List.getElem?_append_left (hb.symm ▸ i.isLt),
      ← List.getD_eq_getElem?_getD, Fin.snoc_castSucc, P.seedCore_bList_cast]

private theorem getD_append3_mid {α : Type*} {a b c : List α} {d : α} {k : ℕ}
    (h1 : a.length ≤ k) (h2 : k < a.length + b.length) :
    ((a ++ b) ++ c).getD k d = b.getD (k - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [h2]), List.getElem?_append_right h1]

private theorem getD_append3_right {α : Type*} {a b c : List α} {d : α} {k : ℕ}
    (h2 : a.length + b.length ≤ k) :
    ((a ++ b) ++ c).getD k d = c.getD (k - (a.length + b.length)) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simpa [List.length_append] using h2), List.length_append]

private theorem flat3_if_flag_getD {a b c p q : ℕ} (flag : Bool) (f : ℕ → ℕ → ℕ → ℕ)
    (g : Fin a → Fin b → Fin c → ZMod p) (hq : q < a * b * c)
    (hfg : flag = true → ∀ i j k, (f i.val j.val k.val : ZMod p) = g i j k) :
    ∃ i j k, q = (finProdFinEquiv (finProdFinEquiv (i, j), k)).val ∧
      ((if flag then (List.range a).flatMap fun i => (List.range b).flatMap fun j =>
          (List.range c).map fun k => f i j k
        else (List.range (a * b * c)).map fun _ => 0).getD q 0 : ZMod p) =
        if flag then g i j k else 0 := by
  rcases h1 : finProdFinEquiv.symm (⟨q, hq⟩ : Fin ((a * b) * c)) with ⟨ij, k⟩
  rcases h2 : finProdFinEquiv.symm ij with ⟨i, j⟩
  have hqEq : q = (finProdFinEquiv (finProdFinEquiv (i, j), k)).val := by
    have hij := finProdFinEquiv.apply_symm_apply ij
    rw [h2] at hij
    have hq' := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨q, hq⟩ : Fin ((a * b) * c)))
    rw [h1, ← hij] at hq'
    exact hq'.symm
  refine ⟨i, j, k, hqEq, ?_⟩
  cases flag
  · simp [List.getD_eq_getElem?_getD, hq]
  · simp only [↓reduceIte]
    have hbc : j.val * c + k.val < b * c := by
      have := (Nat.add_one_mul j.val c).symm ▸ Nat.mul_le_mul_right c j.isLt
      omega
    have hidx : (finProdFinEquiv (finProdFinEquiv (i, j), k)).val =
        i.val * (b * c) + (j.val * c + k.val) := by
      simp only [finProdFinEquiv_apply_val]
      ring
    have hget : ((List.range a).flatMap fun i => (List.range b).flatMap fun j =>
        (List.range c).map fun k => f i j k)[
          (finProdFinEquiv (finProdFinEquiv (i, j), k)).val]? =
        some (f i.val j.val k.val) := by
      rw [hidx, List.getElem?_flatMap_mul_add (List.range a) _ (b * c)
        (fun _ _ => by simp [List.length_flatMap]) (by simp) hbc]
      simp only [List.getElem_range]
      rw [List.getElem?_flatMap_mul_add (List.range b) _ c
        (fun _ _ => by simp) (by simp) k.isLt]
      simp [k.isLt]
    rw [hqEq, List.getD_eq_getElem?_getD, hget, Option.getD_some, hfg rfl]

private theorem assembleSeedsWord_priv_getD (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) :
    let bp := P.bucketParams κ n
    let sc := computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)
    let sBarList := (List.range (P.secDim κ n)).map (fun r => sList.getD r 0 % P.prime κ) ++
      [1 % P.prime κ]
    let tList := tensorListAux (P.prime κ) sBarList (halfDeg P.prg.zDegree)
    let uList := if sc.flag then (List.range bp.numBuckets).flatMap fun i =>
        (List.range bp.matDim).flatMap fun k => (List.range bp.rankCap).map fun a =>
          factorUEntryNat (P.prime κ) bp (finVecToNatList idx.bucketMap) sc.badList i k a
      else (List.range (bp.numBuckets * bp.matDim * bp.rankCap)).map fun _ => 0
    let vList := if sc.flag then (List.range bp.numBuckets).flatMap fun i =>
        (List.range bp.rankCap).flatMap fun a => (List.range bp.matDim).map fun l =>
          factorVEntryNat (P.prime κ) bp (finVecToNatList idx.bucketMap) sc.badList sc.corrList
            i a l
      else (List.range (bp.numBuckets * bp.rankCap * bp.matDim)).map fun _ => 0
    ∀ k : Fin (P.privLen κ n),
      (((tList ++ uList) ++ vList).getD k.val 0 : ZMod (P.prime κ)) =
        (P.assembleSeeds κ n idx (BitString.ofList (P.sampleLen κ n) σList)
          (listToZModVec (P.secDim κ n) (P.prime κ) sList)
          (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)).privSeed k := by
  intro bp sc sBarList tList uList vList k
  set h := halfDeg P.prg.zDegree
  have hsBarLen : sBarList.length = P.secDim κ n + 1 := by simp [sBarList]
  have htLen : tList.length = (P.secDim κ n + 1) ^ h := by rw [length_tensorListAux, hsBarLen]
  have huLen : uList.length = bp.numBuckets * bp.matDim * bp.rankCap := by
    dsimp only [uList]
    split_ifs <;> simp [List.length_flatMap, List.sum_replicate, mul_assoc]
  have hbadEq := P.seedCore_badList_eq κ n idx σList sList eList
  have hflagEq := P.seedCore_flag_eq κ n idx σList sList eList
  dsimp only [assembleSeeds]
  by_cases h1 : k.val < (P.secDim κ n + 1) ^ h
  · have hsBarCast : ∀ r : Fin (P.secDim κ n + 1), (sBarList.getD r.val 0 : ZMod (P.prime κ)) =
        sBar (listToZModVec (P.secDim κ n) (P.prime κ) sList) r :=
      Fin.lastCases (by simp [sBarList, sBar, List.getD_eq_getElem?_getD]) fun r => by
        simp [sBarList, sBar, List.getD_eq_getElem?_getD, r.isLt, listToZModVec]
    rw [show ((tList ++ uList) ++ vList).getD k.val 0 = tList.getD k.val 0 by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, htLen, h1],
      tensorListAux_getD_cast sBarList hsBarLen _ hsBarCast h ⟨k.val, h1⟩]
    exact (privPack_tensor (tensorPow h _) _ _ ⟨k.val, h1⟩).symm
  · by_cases h2 : k.val < (P.secDim κ n + 1) ^ h + bp.numBuckets * bp.matDim * bp.rankCap
    · obtain ⟨i, r, a, hqEq, hval⟩ := flat3_if_flag_getD (p := P.prime κ) (a := bp.numBuckets)
        (q := k.val - (P.secDim κ n + 1) ^ h) sc.flag
        (factorUEntryNat (P.prime κ) bp (finVecToNatList idx.bucketMap) sc.badList)
        (factorU bp.rankCap idx.bucketMap (canonicalSlot idx.bucketMap) _) (by omega)
        (fun _ => factorUEntryNat_cast bp idx.bucketMap _ sc.badList hbadEq)
      rw [getD_append3_mid (htLen.symm ▸ not_lt.mp h1) (by omega), htLen]
      refine hval.trans (Eq.trans ?_ ((congrArg (privPack (tensorPow h _) _ _)
        (Fin.ext (hqEq ▸ Nat.add_sub_of_le (not_lt.mp h1)).symm)).trans
        (privPack_u (tensorPow h _) _ _ i r a)).symm)
      rw [hflagEq]
      cases bucketFlag bp idx.bucketMap _ <;> rfl
    · have hkLt : k.val < (P.secDim κ n + 1) ^ h + bp.numBuckets * bp.matDim * bp.rankCap +
          bp.numBuckets * bp.rankCap * bp.matDim := k.isLt
      obtain ⟨i, a, l, hqEq, hval⟩ := flat3_if_flag_getD (p := P.prime κ) (a := bp.numBuckets)
        (q := k.val - ((P.secDim κ n + 1) ^ h + bp.numBuckets * bp.matDim * bp.rankCap)) sc.flag
        (factorVEntryNat (P.prime κ) bp (finVecToNatList idx.bucketMap) sc.badList sc.corrList)
        (factorV bp.rankCap idx.bucketMap (canonicalSlot idx.bucketMap) _ _) (by omega)
        (fun _ i a l => (factorVEntryNat_spec (Nat.Prime.pos Fact.out) bp idx.bucketMap _ sc.badList
          hbadEq _ sc.corrList (P.seedCore_corrList_cast κ n idx σList sList eList) i a l).2)
      rw [getD_append3_right (by omega), htLen, huLen]
      refine hval.trans (Eq.trans ?_ ((congrArg (privPack (tensorPow h _) _ _)
        (Fin.ext (hqEq ▸ Nat.add_sub_of_le (not_lt.mp h2)).symm)).trans
        (privPack_v (tensorPow h _) _ _ i a l)).symm)
      rw [hflagEq]
      cases bucketFlag bp idx.bucketMap _ <;> rfl

private theorem mem_flat3_if_lt {a b c p : ℕ} (hp : 0 < p) (flag : Bool) (f : ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ i < a, ∀ j < b, ∀ k < c, f i j k < p) {x : ℕ}
    (hx : x ∈ if flag then (List.range a).flatMap fun i => (List.range b).flatMap fun j =>
        (List.range c).map fun k => f i j k
      else (List.range (a * b * c)).map fun _ => 0) : x < p := by
  cases flag <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_range] at hx
  · exact hx.elim fun _ ⟨_, e⟩ => e ▸ hp
  · exact hx.elim fun i ⟨hi, h⟩ => h.elim fun j ⟨hj, h⟩ => h.elim fun k ⟨hk, e⟩ =>
      e ▸ hf i hi j hj k hk

/-- Deterministic word-level seed assembly on a decoded `P.genPolyCtxOfWord` index agrees with
`encParamSeedPair` of `P.assembleSeeds`. -/
theorem assembleSeedsWord_eq (κ n : ℕ) (idx : P.Index κ n)
    (σList : List Bool) (sList eList : List ℕ) :
    let g := P.genPolyCtxOfWord ⟨κ, n⟩ (P.encIndex κ n idx)
    assembleSeedsWordFromCore P.prg
        (computeSeedCore P.prg
          ⟨⟨κ, n⟩, g.prime, g.sampleLen, g.secDim, g.bkt, g.aRows, σList, sList, eList⟩) =
      encParamSeedPair SPRGParam encSPRGParam
        (fun q => P.pubLen q.secParam q.seedParam) (fun q => P.privLen q.secParam q.seedParam)
        (fun q => P.prime q.secParam)
        ⟨⟨κ, n⟩, P.assembleSeeds κ n idx (BitString.ofList (P.sampleLen κ n) σList)
          (listToZModVec (P.secDim κ n) (P.prime κ) sList)
          (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)⟩ := by
  intro g
  have hctx : (⟨⟨κ, n⟩, g.prime, g.sampleLen, g.secDim, g.bkt, g.aRows, σList, sList, eList⟩ :
      SeedCtx) = P.honestSeedCtx κ n idx σList sList eList := by
    dsimp only [g]
    rw [P.genPolyCtxOfWord_eq ⟨κ, n⟩ idx]
    rfl
  rw [hctx]
  set sc := computeSeedCore P.prg (P.honestSeedCtx κ n idx σList sList eList)
  have hp : 0 < P.prime κ := (Fact.out : Nat.Prime (P.prime κ)).pos
  simp only [assembleSeedsWordFromCore, encParamSeedPair_apply, encParamSeedPairFields,
    encSeedPair_apply, encSeedPairFields, encProd_apply, encBits_apply]
  refine congrArg (delimit (encSPRGParam ⟨κ, n⟩) ++ ·) (congrArg₂ (· ++ ·)
    (congrArg delimit (P.assembleSeedsWord_pub_eq κ n idx σList sList eList))
    (PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by
      simp only [List.length_append, length_tensorListAux, List.length_map, List.length_range,
        List.length_singleton, privLen, privLenOf, sc, computeSeedCore, honestSeedCtx]
      split_ifs <;> simp [List.length_flatMap, List.sum_replicate, mul_assoc])
      (fun _ hx => by
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact tensorListAux_lt hp _ _ _ hx
        · exact mem_flat3_if_lt hp sc.flag _ (fun _ _ _ _ _ _ => Nat.mod_lt _ hp) hx
        · exact mem_flat3_if_lt hp sc.flag _ (fun i hi a ha l hl =>
            (factorVEntryNat_spec hp (P.bucketParams κ n) idx.bucketMap _ sc.badList
              (P.seedCore_badList_eq κ n idx σList sList eList) _ sc.corrList
              (P.seedCore_corrList_cast κ n idx σList sList eList) ⟨i, hi⟩ ⟨a, ha⟩ ⟨l, hl⟩).1) hx)
      (P.assembleSeedsWord_priv_getD κ n idx σList sList eList)))

end JLS21SPRGParams

end Cslib.Crypto.Obfuscation.SPRG
