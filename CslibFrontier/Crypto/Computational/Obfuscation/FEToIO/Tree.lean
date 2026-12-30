/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Crypto.Computational.Obfuscation.Basic
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.NodeCircuit
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depth-`n` binary `CompactPKFE` evaluation tree

Intermediate construction, correctness, efficiency, and hybrid-interface step toward proving
indistinguishability obfuscation from sublinear-encryption-time `CompactPKFE` and an `NC⁰` PRG
family (following Ananth-Jain, Bitansky-Vaikuntanathan, and Jain-Lin-Sahai). Security
(`IndistinguishabilityObfuscator.IsSubExpIO`) via the `2 ^ n`-step hybrid argument over this tree
is proved in downstream modules using the exposed definitions (`feToIO`, `feToIOObf`,
`normalNodeOut`) and uniform-coin encryption laws (`eval_feEncRunCoins_eq_enc_tree`) exported here
and in `FEToIO.NodeCircuit`.

1. **Evaluation tree (`TreeProgram`, `feToIOObf`, `feToIOEval`, `feToIO`):** builds the depth-`n`
   binary `CompactPKFE` evaluation tree with uniform random trapdoor masks (needing no function
   hiding), proves perfect correctness (`feToIO_correct`) and uniform strict-PPT efficiency
   (`feToIO_isPPT`), and exports challenge admissibility hooks (`feToIOObf_zero_eq_of_funcEquiv`,
   `nodeChallenge_admissible`, `leafChallenge_admissible`).
2. **Concrete non-vacuity and negative witnesses:** instantiates `feToIO_correct` and `feToIO_isPPT`
   on a concrete plaintext-pass-through `CompactPKFE` and constant-false `NC0PRGFamily` at `n = 0`,
   `n = 1`, and `n = 2`, and refutes `FEChallenge.Admissible` on `leafMultiCircuit` for
   non-equivalent circuits.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.TreeProgram`, `encTreeProgram`: structured obfuscated tree
  program and its framed binary encoding.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIOObf`, `feToIOEval`, `feToIO`: depth-`n` binary
  `CompactPKFE` tree obfuscator and deterministic evaluator.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_correct`: perfect functional correctness across all
  `2 ^ n` inputs (including `n = 0`).
* `Cslib.Crypto.Obfuscation.FEToIO.computableInPolyTime_feToIOEval`, `feToIO_isPPT`:
  uniform strict-PPT efficiency.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIOObf_zero_eq_of_funcEquiv`, `nodeChallenge_admissible`,
  `leafChallenge_admissible`: hybrid-switching admissibility hooks.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986], Sec. 3.2.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1).
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Computability/Circuit/Boolean/Decoding.lean` (Samuel Schlesinger, Olivia Daniels),
  `CslibFrontier/Computability/Circuit/Boolean/Encoding/PolyTime.lean` (Christian Reitwiessner),
  and `CslibFrontier/Foundations/Data/List/Lookup.lean` (Christian Reitwiessner,
  Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.GGM
open Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability
open Turing Turing.MultiTapeTM

/-! ### `TreeProgram`, `feToIOObf`, `feToIOEval`, and `feToIO` -/

/-- Structured obfuscated program produced by `feToIOObf`. -/
structure TreeProgram where
  /-- `true` when `C` has arity `0` (constant circuit). -/
  isLeaf : Bool
  /-- Output bit when `isLeaf = true`. -/
  leafBit : Bool
  /-- Inner security parameter `κ₂` passed to `E.dec`. -/
  secParam : ℕ
  /-- Half-output ciphertext width `2 * treeEncTimeMax + 1` separating left and right child CTs. -/
  maxCtLen : ℕ
  /-- Root ciphertext encrypting `(false, 0^n, pad(C), rootPrfSeed, 0^{κ₂})`. -/
  rootCt : List Bool
  /-- Internal-level function secret keys `[sk_0, ..., sk_{n-2}]`. -/
  nodeSks : List (List Bool)
  /-- Leaf-level function secret key `sk_{n-1}`. -/
  leafSk : List Bool

/-- Framed binary encoding of `TreeProgram`. -/
enc_structure encTreeProgram : TreeProgram where
  isLeaf : encBool, leafBit : encBool, secParam : encUnary, maxCtLen : encUnary,
  rootCt : encBits, nodeSks : (encList encBits), leafSk : encBits

private def decTreeProgram (bs : List Bool) : TreeProgram :=
  let r1 := dropDelimited bs
  let r2 := dropDelimited r1
  let r3 := dropDelimited r2
  let r4 := dropDelimited r3
  let r5 := dropDelimited r4
  ⟨(undelimit bs).headD false, (undelimit r1).headD false, (undelimit r2).length,
    (undelimit r3).length, undelimit r4, frames (undelimit r5), dropDelimited r5⟩

private theorem decTreeProgram_encTreeProgram (P : TreeProgram) :
    decTreeProgram (encTreeProgram P) = P := by
  rcases P with ⟨il, lb, sp, mc, rc, nsk, lsk⟩
  simp [decTreeProgram, encTreeProgram_apply, encTreeProgramFields,
    Turing.MultiTapeTM.encProd_apply, encUnary_apply, frames_encList]

/-- Depth-`n` binary `CompactPKFE` evaluation-tree obfuscator with random trapdoor masks (needing
no function hiding). -/
@[expose] noncomputable def feToIOObf {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κExp : ℕ) (κ : ℕ) (C : BoolCircuit) : ProbComp (List Bool) :=
  if C.1 = 0 then
    pure (encTreeProgram ⟨true, (Cslib.Complexity.evalCircuitOutputs C.2.code []).getD 0 false,
      0, 0, [], [], []⟩)
  else do
    let n := C.1
    let S_C := C.2.size
    let κ₂ := innerSecParam κExp κ n
    let msgLen := nodeMsgLen κ₂ n S_C
    let sizeMax := treeSizeMax hEnc G κ₂ n S_C
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let ctLen := treeCtLen hEnc G κ₂ n S_C
    let kps ← (List.range n).mapM fun _ => E.setup κ₂ msgLen sizeMax
    let traps ← (List.range (n - 1)).mapM fun _ => BitString.sampleList (2 * ctLen)
    let rootSeed ← BitString.sampleList κ₂
    let nodeSks ← (List.range (n - 1)).mapM fun i =>
      let msk_i := (kps.getD i ⟨[], []⟩).msk
      let mpk_next := (kps.getD (i + 1) ⟨[], []⟩).mpk
      let mask_i := BitString.ofList (2 * ctLen) (traps.getD i [])
      E.keyGen κ₂ msk_i (nodeMultiCircuit hEnc G κ₂ n S_C i T mpk_next mask_i)
    let leafSk ← E.keyGen κ₂ (kps.getD (n - 1) ⟨[], []⟩).msk (leafMultiCircuit n S_C κ₂)
    let rootPt := normalPlaintext (fun _ : Fin n => false)
      (toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C)) (BitString.ofList κ₂ rootSeed)
    let rootCt ← E.enc κ₂ (kps.getD 0 ⟨[], []⟩).mpk (encodeNodePlaintext rootPt)
    pure (encTreeProgram ⟨false, false, κ₂, ctLen, rootCt, nodeSks, leafSk⟩)

/-- Deterministic evaluator walking internal `CompactPKFE` levels to the leaf. -/
def feToIOEval (E : CompactPKFE) (progWord x : List Bool) : Bool :=
  let P := decTreeProgram progWord
  if P.isLeaf then P.leafBit
  else
    let leafCt := (P.nodeSks.zipIdx).foldl
      (fun ct step =>
        let decOut := E.dec P.secParam step.1 ct
        let half := if x.getD step.2 false then decOut.drop P.maxCtLen else decOut.take P.maxCtLen
        (undelimit half).take P.maxCtLen)
      (P.rootCt.take P.maxCtLen)
    let leafOut := E.dec P.secParam P.leafSk leafCt
    leafOut.getD (if x.getD P.nodeSks.length false then 1 else 0) false

/-- The `CompactPKFE`-to-`iO` obfuscator from a sublinear-encryption-time `CompactPKFE` and an
`NC⁰` PRG family. -/
@[expose] noncomputable def feToIO (E : CompactPKFE) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κExp : ℕ) : IndistinguishabilityObfuscator where
  obf := feToIOObf hEnc G κExp
  eval := feToIOEval E

/-! ### Perfect functional correctness (`feToIO_correct`) -/

private theorem ofFn_append_cast {w : ℕ} (u v : BitString w) :
    List.ofFn (Fin.append u v ∘ Fin.cast (by omega : 2 * w = w + w)) =
      List.ofFn u ++ List.ofFn v :=
  (List.ofFn_congr (Nat.two_mul w).symm (Fin.append u v)).symm.trans (List.ofFn_fin_append u v)

private theorem treeEncTimeMax_le_treeCtLen {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) :
    treeEncTimeMax hEnc G κ₂ n S_C ≤ treeCtLen hEnc G κ₂ n S_C := by
  unfold treeCtLen
  omega

private theorem feToIOEval_node_step {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hCorr : E.Correct) (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (hκ : 1 ≤ κ₂) (k : ℕ) (b : Bool)
    {kp kpNext : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support)
    (hkpNext : kpNext ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support)
    {mask : BitString (2 * (2 * treeEncTimeMax hEnc G κ₂ n S_C + 1))} {sk prevCt : List Bool}
    {pref : BitString n} {code : BitString (codeLen n S_C)} {seed : BitString κ₂}
    (hsk : sk ∈ (ProbComp.eval (E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C k
      (treeEncTimeMax hEnc G κ₂ n S_C) kpNext.mpk mask))).support)
    (hprev : prevCt ∈ (ProbComp.eval (E.enc κ₂ kp.mpk
      (encodeNodePlaintext (normalPlaintext pref code seed)))).support) :
    let ctLen := treeCtLen hEnc G κ₂ n S_C
    let decOut := E.dec κ₂ sk prevCt
    (undelimit (if b then decOut.drop ctLen else decOut.take ctLen)).take ctLen ∈
      (ProbComp.eval (E.enc κ₂ kpNext.mpk
        (encodeNodePlaintext (childPlaintext G (treeEncTimeMax hEnc G κ₂ n S_C) k
          (normalPlaintext pref code seed) b)))).support := by
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  let pt := normalPlaintext pref code seed
  dsimp only
  rw [hCorr κ₂ (treeSizeMax hEnc G κ₂ n S_C) _ (size_nodeCircuit_le hEnc G κ₂ n S_C k _ _)
    (encodeNodePlaintext pt) (length_encodeNodePlaintext _) kp hkp sk hsk prevCt hprev]
  simp only [MultiBoolCircuit.evalList, nodeMultiCircuit, ofList_encodeNodePlaintext, pt,
    eval_nodeCircuit_normal hEnc G (treeEncTimeMax hEnc G κ₂ n S_C) k hκ, normalNodeOut,
    ofFn_append_cast]
  have hlenOut (c : Bool) : (feEncRunCoins hEnc (List.ofFn (prfChildCoins G κ₂ T hκ pt.prfSeed c))
      (encFEEncInput ⟨κ₂, kpNext.mpk, encodeNodePlaintext (childPlaintext G T k pt c)⟩)).length
      ≤ T := by
    simpa only [List.length_ofFn] using
      length_feEncRunCoins_le hEnc (List.ofFn (prfChildCoins G κ₂ T hκ pt.prfSeed c)) _
  have hl (u₀ : List Bool) :
      (List.ofFn (toFixedBitString T u₀)).length = treeCtLen hEnc G κ₂ n S_C := by
    simp [treeCtLen, T]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [List.take_left' (hl _), undelimit_ofFn_toFixedBitString (hlenOut false),
      List.take_of_length_le ((hlenOut false).trans (treeEncTimeMax_le_treeCtLen ..))]
    exact feEncRunCoins_mem_support_tree hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkpNext _
  · rw [List.drop_left' (hl _), undelimit_ofFn_toFixedBitString (hlenOut true),
      List.take_of_length_le ((hlenOut true).trans (treeEncTimeMax_le_treeCtLen ..))]
    exact feEncRunCoins_mem_support_tree hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkpNext _

private def treeSeedAt (G : PRG.NC0PRGFamily) (κ₂ T : ℕ) (rootSeed x : List Bool) :
    ℕ → BitString κ₂
  | 0 => BitString.ofList κ₂ rootSeed
  | k + 1 => prfChildSeed G κ₂ T (treeSeedAt G κ₂ T rootSeed x k) (x.getD k false)

private theorem feToIOEval_walk_mem_support {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hCorr : E.Correct) (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (hκ : 1 ≤ κ₂) (hn1 : 1 ≤ n)
    (code : BitString (codeLen n S_C)) (rootSeed : List Bool) (x : Fin n → Bool)
    {kps : List MasterKeyPair} {traps nodeSks : List (List Bool)} {rootCt : List Bool}
    (hsksLen : nodeSks.length = n - 1)
    (hkpAt : ∀ i < n, kps.getD i ⟨[], []⟩ ∈
      (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).support)
    (hskAt : ∀ i (hi : i < n - 1), nodeSks[i]'(by omega) ∈ (ProbComp.eval (E.keyGen κ₂
      (kps.getD i ⟨[], []⟩).msk (nodeMultiCircuit hEnc G κ₂ n S_C i
        (treeEncTimeMax hEnc G κ₂ n S_C) (kps.getD (i + 1) ⟨[], []⟩).mpk
        (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) (traps.getD i []))))).support)
    (hrootCt : rootCt ∈ (ProbComp.eval (E.enc κ₂ (kps.getD 0 ⟨[], []⟩).mpk
      (encodeNodePlaintext (normalPlaintext (fun _ : Fin n => false) code
        (BitString.ofList κ₂ rootSeed))))).support) :
    ∀ k ≤ n - 1,
      let ctLen := treeCtLen hEnc G κ₂ n S_C
      (((nodeSks.zipIdx).take k).foldl (fun ct step =>
        let decOut := E.dec κ₂ step.1 ct
        (undelimit (if (List.ofFn x).getD step.2 false then decOut.drop ctLen
          else decOut.take ctLen)).take ctLen) (rootCt.take ctLen)) ∈
        (ProbComp.eval (E.enc κ₂ (kps.getD k ⟨[], []⟩).mpk (encodeNodePlaintext
          (normalPlaintext (fun j : Fin n => if j.val < k then x j else false) code
            (treeSeedAt G κ₂ (treeEncTimeMax hEnc G κ₂ n S_C) rootSeed
              (List.ofFn x) k))))).support := by
  intro k
  dsimp only
  induction k with
  | zero =>
    intro _
    have hlen := length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _)
      (hkpAt 0 (by omega)) hrootCt
    simpa [treeSeedAt,
      List.take_of_length_le (hlen.trans (treeEncTimeMax_le_treeCtLen ..))] using hrootCt
  | succ k ih =>
    intro hk
    rw [List.take_succ_eq_append_getElem (by simpa [hsksLen] using Nat.lt_of_succ_le hk),
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_zipIdx]
    have hstep := feToIOEval_node_step hEnc hCorr G hκ k ((List.ofFn x).getD k false)
      (hkpAt k (by omega)) (hkpAt (k + 1) (by omega)) (hskAt k (by omega)) (ih (by omega))
    have hpref : (fun j : Fin n => if j.val = k then (List.ofFn x).getD k false
        else if j.val < k then x j else false) =
        fun j : Fin n => if j.val < k + 1 then x j else false := funext fun j => by
      by_cases hjk : j.val = k
      · simp only [hjk, ↓reduceIte, Nat.lt_succ_self, List.getD_ofFn_of_lt x (by omega : k < n)]
        exact congrArg x (Fin.ext hjk.symm)
      · by_cases hlt : j.val < k <;> simp [hjk, hlt, show j.val < k + 1 ↔ j.val < k by omega]
    simpa only [zero_add, childPlaintext, normalPlaintext, treeSeedAt, hpref] using hstep

/-- Perfect functional correctness of `feToIO` across all `2^n` inputs (including `n = 0`). -/
theorem feToIO_correct {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hCorr : E.Correct) (G : PRG.NC0PRGFamily) (κExp : ℕ) :
    (feToIO E hEnc G κExp).Correct := by
  intro κ C progWord hP x
  unfold feToIO feToIOObf at hP ⊢
  dsimp only at hP ⊢
  by_cases h0 : C.1 = 0
  · rw [ite_eq_left h0, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    subst hP
    simp only [feToIOEval, decTreeProgram_encTreeProgram, ↓reduceIte]
    rw [← (List.eq_nil_of_length_eq_zero (by simp [h0]) : List.ofFn x = []),
      Cslib.Complexity.evalCircuitOutputs_code, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  · rw [ite_eq_right h0] at hP
    let n := C.1
    let S_C := C.2.size
    let κ₂ := innerSecParam κExp κ n
    have hκ := one_le_innerSecParam κExp κ n
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    supp_cases hP with
      ⟨kps, hkps, traps, -, rootSeed, -, nodeSks, hsks, leafSk, hleafSk, rootCt, hrootCt, rfl⟩
    obtain ⟨hkpsLen, hkpsMem⟩ :=
      List.forall₂_iff_get.mp ((ProbComp.mem_support_mapM_iff ..).mp hkps)
    obtain ⟨hsksLen, hsksMem⟩ :=
      List.forall₂_iff_get.mp ((ProbComp.mem_support_mapM_iff ..).mp hsks)
    simp only [List.length_range] at hkpsLen hsksLen
    have hkpAt (i : ℕ) (hi : i < n) : kps.getD i ⟨[], []⟩ ∈ (ProbComp.eval
        (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).support := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < kps.length),
        Option.getD_some, List.get_eq_getElem] using
        hkpsMem i (by simpa using hi) (by omega)
    have hskAt (i : ℕ) (hi : i < n - 1) := by
      simpa only [List.get_eq_getElem, List.getElem_range] using
        hsksMem i (by simpa using hi) (by omega)
    have hleafCt := feToIOEval_walk_mem_support hEnc hCorr G hκ hn1
      (toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C)) rootSeed x hsksLen.symm hkpAt
      hskAt hrootCt (n - 1) le_rfl
    rw [List.take_of_length_le (by simpa using hsksLen.symm.le)] at hleafCt
    simp only [feToIOEval, decTreeProgram_encTreeProgram, Bool.false_eq_true, ↓reduceIte,
      hsksLen.symm]
    rw [hCorr κ₂ (treeSizeMax hEnc G κ₂ n S_C) (leafMultiCircuit n S_C κ₂)
      (size_leafCircuit_le hEnc G κ₂ n S_C) _ (length_encodeNodePlaintext _) _
      (hkpAt (n - 1) (by omega)) leafSk hleafSk _ hleafCt,
      List.getD_ofFn_of_lt x (by omega : n - 1 < n)]
    simp only [MultiBoolCircuit.evalList, leafMultiCircuit, ofList_encodeNodePlaintext]
    rw [List.getD_ofFn_of_lt _ (show (if x ⟨n - 1, by omega⟩ = true then 1 else 0) < 2 by
        cases x ⟨n - 1, by omega⟩ <;> simp),
      eval_leafCircuit hn1 C.2 le_rfl _ rfl]
    refine congrArg (C.2.eval interpretation · 0) (funext fun j => ?_)
    by_cases hjl : j = ⟨n - 1, by omega⟩
    · subst hjl
      cases x ⟨n - 1, by omega⟩ <;> simp
    · rw [Function.update_of_ne hjl]
      simp [normalPlaintext,
        Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) (fun h => hjl (Fin.ext h))]

/-! ### Uniform strict-PPT efficiency (`feToIO_isPPT`) -/

open ComputableInPolyTime in
private theorem computableInPolyTime_decTreeProgram :
    ComputableInPolyTime decTreeProgram encBits encTreeProgram := by
  unfold decTreeProgram
  have hhead : ComputableInPolyTime (fun bs : List Bool => bs.headD false) encBits encBool :=
    ((bitsGetD false).comp (id'.prod (.const 0))).of_enc_eq fun bs => by cases bs <;> rfl
  have h1 : ComputableInPolyTime (fun bs => (undelimit bs).headD false) encBits encBool := by
    polytime
  have h2 : ComputableInPolyTime (fun bs => (undelimit (dropDelimited bs)).headD false)
      encBits encBool := by polytime
  have h3 : ComputableInPolyTime (fun bs => (undelimit (dropDelimited (dropDelimited bs))).length)
      encBits encUnary := by polytime
  have h4 : ComputableInPolyTime (fun bs =>
      (undelimit (dropDelimited (dropDelimited (dropDelimited bs)))).length)
      encBits encUnary := by polytime
  have h5 : ComputableInPolyTime (fun bs =>
      undelimit (dropDelimited (dropDelimited (dropDelimited (dropDelimited bs)))))
      encBits encBits := by polytime
  have h6 : ComputableInPolyTime (fun bs =>
      frames (undelimit (dropDelimited (dropDelimited (dropDelimited (dropDelimited
        (dropDelimited bs))))))) encBits (encList encBits) :=
    computableInPolyTime_frames.comp (by polytime)
  have h7 : ComputableInPolyTime (fun bs =>
      dropDelimited (dropDelimited (dropDelimited (dropDelimited (dropDelimited
        (dropDelimited bs)))))) encBits encBits := by polytime
  exact encTreeProgram_mk_polyTime h1 h2 h3 h4 h5 h6 h7

private theorem maxCtLen_decTreeProgram_le (bs : List Bool) :
    (decTreeProgram bs).maxCtLen ≤ bs.length := by
  have hd (l : List Bool) := length_undelimit_add_dropDelimited_le l
  have h1 := hd bs
  have h2 := hd (dropDelimited bs)
  have h3 := hd (dropDelimited (dropDelimited bs))
  have h4 := hd (dropDelimited (dropDelimited (dropDelimited bs)))
  dsimp only [decTreeProgram]
  omega

open ComputableInPolyTime in
/-- `feToIOEval` is deterministic polynomial time on `encEvalInput`. -/
theorem computableInPolyTime_feToIOEval {E : CompactPKFE}
    (hDec : ComputableInPolyTime (fun x : FEDecInput => E.dec x.secParam x.sk x.ct)
      encFEDecInput encBits) :
    ComputableInPolyTime (fun x : EvalInput => feToIOEval E x.program x.inputBits)
      encEvalInput encBool := by
  have hP := computableInPolyTime_decTreeProgram.comp (encEvalInput_program_polyTime id')
  have hx := encEvalInput_inputBits_polyTime id'
  have hSec := encTreeProgram_secParam_polyTime hP
  have hMax := encTreeProgram_maxCtLen_polyTime hP
  have hSks := encTreeProgram_nodeSks_polyTime hP
  let Par := (ℕ × ℕ) × List Bool
  let encPar := encProd (encProd encUnary encUnary) encBits
  let Step := List Bool × ℕ
  let encStep := encProd encBits encUnary
  let stepFn (par : Par) (ct : List Bool) (st : Step) : List Bool :=
    let decOut := E.dec par.1.1 st.1 ct
    (undelimit (if par.2.getD st.2 false then decOut.drop par.1.2 else decOut.take par.1.2)).take
      par.1.2
  have hstep : ComputableInPolyTime (fun q : (Par × List Bool) × Step => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encPar encBits) encStep) encBits := by
    let encQ := encProd (encProd encPar encBits) encStep
    have hmc : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.1.1.1.2)
        encQ encUnary := by polytime
    have hdec := hDec.comp (encFEDecInput_mk_polyTime
      (by polytime : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.1.1.1.1) encQ
        encUnary)
      (by polytime : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.2.1) encQ encBits)
      (by polytime : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.1.2) encQ encBits))
    have hbit := (bitsGetD false).comp
      ((by polytime : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.1.1.2) encQ
        encBits).prod
      (by polytime : ComputableInPolyTime (fun q : (Par × List Bool) × Step => q.2.2) encQ
        encUnary))
    exact bitsTakeWithInput (undelimit.comp (hbit.ite (bitsDropWithInput hdec hmc)
      (bitsTakeWithInput hdec hmc))) hmc
  have hB : PolyBounded (fun q : EvalInput => (encEvalInput q).length)
      (fun q => (decTreeProgram q.program).maxCtLen) :=
    PolyBounded.of_forall_le 1 1 fun q => by
      have hmax := maxCtLen_decTreeProgram_le q.program
      have hp : q.program.length ≤ (encEvalInput q).length := by
        simp only [encEvalInput_apply, encEvalInputFields, Turing.MultiTapeTM.encProd_apply,
          Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit]
        omega
      simp only [pow_one, one_mul]
      omega
  have hfold := foldlWith (encIn := encEvalInput) (encP := encPar) (encA := encStep)
    (encB := encBits) (encL := encList encStep) (step := stepFn) ((hSec.prod hMax).prod hx)
    ((zipIdx encBits).comp hSks) (bitsTakeWithInput (encTreeProgram_rootCt_polyTime hP) hMax)
    hstep hB fun q i _ => by
      have htake (xs : List Step) : ∀ acc : List Bool,
          acc.length ≤ (decTreeProgram q.program).maxCtLen → (xs.foldl (stepFn
            (((decTreeProgram q.program).secParam, (decTreeProgram q.program).maxCtLen),
              q.inputBits)) acc).length ≤ (decTreeProgram q.program).maxCtLen := by
        induction xs with
        | nil => exact fun _ h => h
        | cons _ _ ih => exact fun _ _ => ih _ (by simp [stepFn])
      simpa only [Turing.MultiTapeTM.encBits_apply, Function.comp_apply] using htake _ _ (by simp)
  exact ((encTreeProgram_isLeaf_polyTime hP).ite (encTreeProgram_leafBit_polyTime hP)
    ((bitsGetD false).comp ((hDec.comp (encFEDecInput_mk_polyTime hSec
      (encTreeProgram_leafSk_polyTime hP) hfold)).prod (((bitsGetD false).comp
        (hx.prod ((length_list encBits).comp hSks))).ite (.const 1) (.const 0))))).of_enc_eq
    fun _ => rfl

open ComputableInPolyTime in
private theorem computableInPolyTime_obfParams (κExp : ℕ) :
    ComputableInPolyTime (fun x : ObfInput => x.circuit.1) encObfInput encUnary ∧
    ComputableInPolyTime (fun x : ObfInput => x.circuit.2.size) encObfInput encUnary ∧
    ComputableInPolyTime (fun x : ObfInput => innerSecParam κExp x.secParam x.circuit.1)
      encObfInput encUnary ∧
    ComputableInPolyTime (fun x : ObfInput => encCircuitBound x.circuit.1 x.circuit.2.size)
      encObfInput encUnary ∧
    ComputableInPolyTime (fun x : ObfInput =>
      nodeMsgLen (innerSecParam κExp x.secParam x.circuit.1) x.circuit.1 x.circuit.2.size)
      encObfInput encUnary := by
  have hκ := encObfInput_secParam_polyTime id'
  have hArCode := (Boolean.computableInPolyTime_arity_code 1).comp
    (encObfInput_circuit_polyTime id')
  have hn := (fst encUnary encCode).comp hArCode
  have hS : ComputableInPolyTime (fun x : ObfInput => x.circuit.2.size) encObfInput encUnary :=
    ((length_list (encProd encOp (encList encNat))).comp
      ((fst _ _).comp ((snd encUnary encCode).comp hArCode))).of_enc_eq fun x =>
      congrArg encUnary (Circuit.length_code_fst x.circuit.2).symm
  have hk2 : ComputableInPolyTime (fun x : ObfInput => innerSecParam κExp x.secParam x.circuit.1)
      encObfInput encUnary := (unary_pow κExp).comp (by polytime)
  have hBound : ComputableInPolyTime
      (fun x : ObfInput => encCircuitBound x.circuit.1 x.circuit.2.size)
      encObfInput encUnary := by
    unfold encCircuitBound
    polytime
  have hMsg : ComputableInPolyTime (fun x : ObfInput =>
      nodeMsgLen (innerSecParam κExp x.secParam x.circuit.1) x.circuit.1 x.circuit.2.size)
      encObfInput encUnary := by
    unfold nodeMsgLen codeLen
    polytime
  exact ⟨hn, hS, hk2, hBound, hMsg⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_encodeRootPlaintext {κExp : ℕ} :
    ComputableInPolyTime
      (fun q : ObfInput × List Bool =>
        encodeNodePlaintext (normalPlaintext (fun _ : Fin q.1.circuit.1 => false)
          (toFixedBitString (encCircuitBound q.1.circuit.1 q.1.circuit.2.size)
            (encCircuit 1 q.1.circuit))
          (BitString.ofList (innerSecParam κExp q.1.secParam q.1.circuit.1) q.2)))
      (encProd encObfInput encBits) encBits := by
  let encQ := encProd encObfInput encBits
  have hObf := fst encObfInput encBits
  obtain ⟨hn0, _, hk20, hBound0, _⟩ := computableInPolyTime_obfParams κExp
  have hn := hn0.comp hObf
  have hk2 := hk20.comp hObf
  have hSeed := snd encObfInput encBits
  have hPad : ComputableInPolyTime (fun q : ObfInput × List Bool =>
      List.ofFn (BitString.ofList (2 * encCircuitBound q.1.circuit.1 q.1.circuit.2.size + 1)
        (delimit (encCircuit 1 q.1.circuit)))) encQ encBits :=
    computableInPolyTime_ofFn_ofList_delimit.comp
      ((hBound0.comp hObf).prod ((encObfInput_circuit_polyTime hObf).of_enc_eq fun _ => rfl))
  exact (by polytime : ComputableInPolyTime (fun q : ObfInput × List Bool =>
      [false] ++ List.replicate q.1.circuit.1 false ++
        List.ofFn (BitString.ofList (2 * encCircuitBound q.1.circuit.1 q.1.circuit.2.size + 1)
          (delimit (encCircuit 1 q.1.circuit))) ++
        (q.2 ++ List.replicate (innerSecParam κExp q.1.secParam q.1.circuit.1) false).take
          (innerSecParam κExp q.1.secParam q.1.circuit.1) ++
        List.replicate (innerSecParam κExp q.1.secParam q.1.circuit.1) false)
      encQ encBits).of_enc_eq fun q => congrArg encBits <| by
    rw [encodeNodePlaintext_eq_append, ← BitString.ofFn_ofList_eq_take]
    simp only [normalPlaintext, toFixedBitString, List.ofFn_const]
    rfl

open ComputableInPolyTime in
private theorem isPPTOn_feToIOObf_nodeSks {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) (κExp : ℕ) :
    IsPPTOn (encProd (encProd encObfInput (encList encMasterKeyPair)) (encList encBits))
      (encList encBits)
      (fun st => (List.range (st.1.1.circuit.1 - 1)).mapM fun i =>
        let x := st.1.1
        let κ₂ := innerSecParam κExp x.secParam x.circuit.1
        E.keyGen κ₂ (st.1.2.getD i ⟨[], []⟩).msk
          (nodeMultiCircuit hEnc G κ₂ x.circuit.1 x.circuit.2.size i
            (treeEncTimeMax hEnc G κ₂ x.circuit.1 x.circuit.2.size)
            (st.1.2.getD (i + 1) ⟨[], []⟩).mpk
            (BitString.ofList (2 * treeCtLen hEnc G κ₂ x.circuit.1 x.circuit.2.size)
              (st.2.getD i [])))) := by
  let encSt := encProd (encProd encObfInput (encList encMasterKeyPair)) (encList encBits)
  have hx := (fst encObfInput (encList encMasterKeyPair)).comp ((fst _ (encList encBits)).comp
    (fst encSt encUnary))
  have hi := snd encSt encUnary
  obtain ⟨hn0, hS0, hk20, _, hMsg0⟩ := computableInPolyTime_obfParams κExp
  have hT := (computableInPolyTime_treeEncTimeMax hEnc G).comp
    (((hk20.comp hx).prod (hn0.comp hx)).prod (hS0.comp hx))
  have h2Ct : ComputableInPolyTime (fun p :
      ((ObfInput × List MasterKeyPair) × List (List Bool)) × ℕ =>
      2 * (2 * treeEncTimeMax hEnc G (innerSecParam κExp p.1.1.1.secParam p.1.1.1.circuit.1)
        p.1.1.1.circuit.1 p.1.1.1.circuit.2.size + 1)) (encProd encSt encUnary) encUnary := by
    polytime
  have hKps := (snd encObfInput (encList encMasterKeyPair)).comp
    ((fst _ (encList encBits)).comp (fst encSt encUnary))
  have hNodeCode := (computableInPolyTime_code_nodeCircuit hEnc G).comp
    (encNodeCircInput_mk_polyTime (hk20.comp hx) (hn0.comp hx) (hS0.comp hx) hi hT
      (encMasterKeyPair_mpk_polyTime (listGetDWithInput hKps
        (unary_add' hi (.const 1)) ⟨[], []⟩))
      (listGetDWithInput ((snd _ (encList encBits)).comp (fst encSt encUnary)) hi []))
  exact IsPPTOn.mapMWith ((hPPT.keyGen_ppt.preprocess (encFEKeyGenInput_mk_polyTime (hk20.comp hx)
    (encMasterKeyPair_msk_polyTime (listGetDWithInput hKps hi ⟨[], []⟩))
    ((h2Ct.prod ((hMsg0.comp hx).prod hNodeCode)).of_enc_eq fun _ => rfl))).congr fun _ => rfl)
    (range.comp (unary_sub' (hn0.comp ((fst encObfInput _).comp (fst _ _))) (.const 1)))

open ComputableInPolyTime in
private theorem feToIOObf_isPPT {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) (hPPT : E.IsPPT)
    (G : PRG.NC0PRGFamily) (κExp : ℕ) :
    IsPPTOn encObfInput encBits
      (fun x : ObfInput => feToIOObf hEnc G κExp x.secParam x.circuit) := by
  obtain ⟨hn, hS, hk2, _, hMsg⟩ := computableInPolyTime_obfParams κExp
  have hCode := (snd encUnary encCode).comp
    ((Boolean.computableInPolyTime_arity_code 1).comp (encObfInput_circuit_polyTime id'))
  have hTrip := (hk2.prod hn).prod hS
  have hSz := (computableInPolyTime_treeSizeMax hEnc G).comp hTrip
  have hT := (computableInPolyTime_treeEncTimeMax hEnc G).comp hTrip
  have hCt : ComputableInPolyTime (fun x : ObfInput => treeCtLen hEnc G
      (innerSecParam κExp x.secParam x.circuit.1) x.circuit.1 x.circuit.2.size)
      encObfInput encUnary := unary_add' (unary_mul' (.const 2) hT) (.const 1)
  have hZeroBit : ComputableInPolyTime (fun x : ObfInput =>
      (Cslib.Complexity.evalCircuitOutputs x.circuit.2.code []).getD 0 false)
      encObfInput encBool :=
    (bitsGetD false).comp ((Cslib.Complexity.computableInPolyTime_evalCircuitOutputs
      hCode (.const [])).prod (.const 0))
  have hKps := IsPPTOn.mapMWith (program := fun (x : ObfInput) (_ : ℕ) =>
    E.setup (innerSecParam κExp x.secParam x.circuit.1)
      (nodeMsgLen (innerSecParam κExp x.secParam x.circuit.1) x.circuit.1 x.circuit.2.size)
      (treeSizeMax hEnc G (innerSecParam κExp x.secParam x.circuit.1) x.circuit.1 x.circuit.2.size))
    ((hPPT.setup_ppt.preprocess (encFESetupInput_mk_polyTime (hk2.comp (fst encObfInput encUnary))
      (hMsg.comp (fst encObfInput encUnary)) (hSz.comp (fst encObfInput encUnary)))).congr
      fun _ => rfl) (range.comp hn)
  have hTraps := IsPPTOn.mapMWith (program := fun (x : ObfInput) (_ : ℕ) =>
      BitString.sampleList (2 * treeCtLen hEnc G (innerSecParam κExp x.secParam x.circuit.1)
        x.circuit.1 x.circuit.2.size))
    ((unary_mul' (.const 2) (hCt.comp (fst encObfInput encUnary))).sampleList.congr fun _ => rfl)
    (range.comp (unary_sub' hn (.const 1)))
  have hNodeSks := isPPTOn_feToIOObf_nodeSks hEnc hPPT G κExp
  have hLeafSk : IsPPTOn (encProd encObfInput (encList encMasterKeyPair)) encBits (fun p =>
      E.keyGen (innerSecParam κExp p.1.secParam p.1.circuit.1)
        (p.2.getD (p.1.circuit.1 - 1) ⟨[], []⟩).msk
        (leafMultiCircuit p.1.circuit.1 p.1.circuit.2.size
          (innerSecParam κExp p.1.secParam p.1.circuit.1))) :=
    (hPPT.keyGen_ppt.preprocess (encFEKeyGenInput_mk_polyTime (hk2.comp (fst _ _))
      (encMasterKeyPair_msk_polyTime (listGetDWithInput (snd _ _)
        (unary_sub' (hn.comp (fst _ _)) (.const 1)) ⟨[], []⟩))
      (((const (encOut := encUnary) 2).prod ((hMsg.comp (fst _ _)).prod
        (computableInPolyTime_code_leafCircuit.comp (hTrip.comp (fst _ _))))).of_enc_eq
        (g := fun p : ObfInput × List MasterKeyPair => leafMultiCircuit p.1.circuit.1
          p.1.circuit.2.size (innerSecParam κExp p.1.secParam p.1.circuit.1))
        fun _ => rfl))).congr fun _ => rfl
  have hRootCt : IsPPTOn (encProd (encProd encObfInput (encList encMasterKeyPair)) encBits) encBits
      (fun p => E.enc (innerSecParam κExp p.1.1.secParam p.1.1.circuit.1)
        (p.1.2.getD 0 ⟨[], []⟩).mpk (encodeNodePlaintext (normalPlaintext
          (fun _ : Fin p.1.1.circuit.1 => false)
          (toFixedBitString (encCircuitBound p.1.1.circuit.1 p.1.1.circuit.2.size)
            (encCircuit 1 p.1.1.circuit))
          (BitString.ofList (innerSecParam κExp p.1.1.secParam p.1.1.circuit.1) p.2)))) :=
    (hPPT.enc_ppt.preprocess (encFEEncInput_mk_polyTime (hk2.comp ((fst _ _).comp (fst _ _)))
      (encMasterKeyPair_mpk_polyTime (listGetDWithInput ((snd _ _).comp (fst _ _)) (.const 0)
        ⟨[], []⟩)) ((computableInPolyTime_encodeRootPlaintext (κExp := κExp)).comp
        (((fst _ _).comp (fst _ _)).prod (snd _ _))))).congr fun _ => rfl
  unfold feToIOObf
  realize_ppt

/-- Uniform strict-PPT efficiency of `feToIO` (obfuscation and evaluation). -/
theorem feToIO_isPPT {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) (hPPT : E.IsPPT)
    (G : PRG.NC0PRGFamily) (κExp : ℕ) : (feToIO E hEnc G κExp).IsPPT :=
  ⟨feToIOObf_isPPT hEnc hPPT G κExp, computableInPolyTime_feToIOEval hPPT.dec_poly⟩

/-! ### Hybrid-level switching admissibility hooks -/

/-- Functionally equivalent `0`-input circuits produce identical `feToIOObf` distributions. -/
theorem feToIOObf_zero_eq_of_funcEquiv {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κExp κ : ℕ) {C₀ C₁ : BoolCircuit} (h0 : C₀.1 = 0)
    (heq : C₀.FuncEquiv C₁) : feToIOObf hEnc G κExp κ C₀ = feToIOObf hEnc G κExp κ C₁ := by
  obtain ⟨har, hev⟩ := heq
  have h1 : C₁.1 = 0 := har.symm.trans h0
  simp only [feToIOObf, h0, h1, ↓reduceIte]
  have hb (C : BoolCircuit) (hC : C.1 = 0) (v : Fin C.1 → Bool) :
      (Cslib.Complexity.evalCircuitOutputs C.2.code []).getD 0 false =
        C.2.eval interpretation v 0 := by
    rw [← (by simp [hC] : List.ofFn v = []), Cslib.Complexity.evalCircuitOutputs_code]
    simp
  rw [hb C₀ h0 (Fin.elim0 ∘ Fin.cast h0), hb C₁ h1 ((Fin.elim0 ∘ Fin.cast h0) ∘ Fin.cast har.symm),
    hev]

/-- Internal-level `CompactPKFE` challenge admissibility for hybrid level switching. -/
theorem nodeChallenge_admissible {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (pref₀ pref₁ : BitString n) (code₀ code₁ : BitString (codeLen n S_C))
    (prfSeed otpSeed : BitString κ₂) :
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let normPt := normalPlaintext pref₀ code₀ prfSeed
    let trapPt := trapdoorPlaintext pref₁ code₁ otpSeed
    let maskedTrap : BitString (2 * (2 * T + 1)) := fun j =>
      xor (normalNodeOut hEnc G T level hκ mpk normPt j) (otpMaskBits G κ₂ T hκ otpSeed j)
    (⟨nodeMultiCircuit hEnc G κ₂ n S_C level T mpk maskedTrap,
      encodeNodePlaintext normPt, encodeNodePlaintext trapPt⟩ : FEChallenge).Admissible
      (treeSizeMax hEnc G κ₂ n S_C) :=
  ⟨size_nodeCircuit_le hEnc G κ₂ n S_C level mpk _, length_encodeNodePlaintext _,
    length_encodeNodePlaintext _,
    eval_nodeCircuit_normal_eq_trapdoor hEnc G _ level hκ mpk pref₀ pref₁ code₀ code₁ prfSeed
      otpSeed⟩

/-- Leaf-level `CompactPKFE` challenge admissibility for leaf-level switching. -/
theorem leafChallenge_admissible {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ : ℕ} {C₀ C₁ : BoolCircuit} (hn : 1 ≤ C₀.1)
    (hshape : C₀.SameShape C₁) (heq : C₀.FuncEquiv C₁)
    (pt₀ pt₁ : NodePlaintext κ₂ C₀.1 C₀.2.size)
    (hpref : ∀ j : Fin C₀.1, j.val < C₀.1 - 1 → pt₀.prefixBits j = pt₁.prefixBits j)
    (hc₀ : pt₀.circCode = toFixedBitString (encCircuitBound C₀.1 C₀.2.size) (encCircuit 1 C₀))
    (hc₁ : pt₁.circCode = toFixedBitString (encCircuitBound C₀.1 C₀.2.size)
      (encCircuit 1 ⟨C₀.1, hshape.1.symm ▸ C₁.2⟩)) :
    (⟨leafMultiCircuit C₀.1 C₀.2.size κ₂,
      encodeNodePlaintext pt₀, encodeNodePlaintext pt₁⟩ : FEChallenge).Admissible
      (treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size) := by
  rcases C₀ with ⟨n, c₀⟩
  rcases C₁ with ⟨n₁, c₁⟩
  dsimp only at *
  have hn1 : 1 ≤ n := hn
  obtain rfl : n = n₁ := hshape.1
  have hsz : c₀.size = c₁.size := hshape.2
  refine ⟨size_leafCircuit_le hEnc G κ₂ n c₀.size,
    length_encodeNodePlaintext _, length_encodeNodePlaintext _, ?_⟩
  simp only [MultiBoolCircuit.evalList, leafMultiCircuit, ofList_encodeNodePlaintext]
  refine congrArg List.ofFn (funext fun b => ?_)
  rw [eval_leafCircuit hn1 c₀ le_rfl pt₀ hc₀ b, eval_leafCircuit hn1 c₁ hsz.symm.le pt₁ hc₁ b]
  have hupd : Function.update (pt₀.prefixBits : BitString n) ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩
      (b.val == 1) = Function.update (pt₁.prefixBits : BitString n)
      ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩ (b.val == 1) :=
    funext fun j => by
      by_cases hjl : j = ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩
      · subst hjl
        simp
      · rw [Function.update_of_ne hjl, Function.update_of_ne hjl]
        exact hpref j (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) (fun h => hjl (Fin.ext h)))
  rw [hupd]
  exact (BoolCircuit.funcEquiv_iff_of_eq c₀ c₁).mp heq _

/-! ### Concrete non-vacuity and negative witnesses -/

/-- Concrete plaintext-pass-through `CompactPKFE` witnessing
`IsPPT ∧ HasSublinearEncTime ∧ Correct`. -/
private def plainPKFE : CompactPKFE where
  setup _ _ _ := pure ⟨[], []⟩
  keyGen _ _ C := pure (encCode C.circuit.code)
  enc _ _ msg := pure msg
  dec _ sk ct := Cslib.Complexity.evalCircuitOutputs (decCode.decode sk) ct

private theorem plainPKFE_props :
    plainPKFE.IsPPT ∧ plainPKFE.HasSublinearEncTime ∧ plainPKFE.Correct := by
  have hKey : ComputableInPolyTime (fun x : FEKeyGenInput => encCode x.circuit.circuit.code)
      encFEKeyGenInput encBits :=
    (by
      have hc : ComputableInPolyTime (fun x : FEKeyGenInput => encMultiBoolCircuit x.circuit)
          encFEKeyGenInput encBits :=
        (encFEKeyGenInput_circuit_polyTime .id').of_enc_eq fun _ => rfl
      polytime : ComputableInPolyTime (fun x : FEKeyGenInput =>
        dropDelimited (dropDelimited (encMultiBoolCircuit x.circuit)))
        encFEKeyGenInput encBits).of_enc_eq fun x => by
      simp [encMultiBoolCircuit, encCircuit_apply, Turing.MultiTapeTM.encProd_apply, encCode,
        Circuit.encCode]
  have hPPT : plainPKFE.IsPPT :=
    ⟨by
       unfold plainPKFE
       realize_ppt,
     by
       unfold plainPKFE
       realize_ppt,
     by
       unfold plainPKFE
       have hm := encFEEncInput_msg_polyTime .id'
       realize_ppt,
     Cslib.Complexity.computableInPolyTime_evalCircuitOutputs
       (decCode.computableInPolyTime.comp (encFEDecInput_sk_polyTime .id'))
       (encFEDecInput_ct_polyTime .id')⟩
  obtain ⟨k, State, hfin, machine, c, d, hrun⟩ := hPPT.enc_ppt.exists_halting_polyClock
  have hEnc : plainPKFE.HasSublinearEncTime := by
    refine ⟨0, 1, fun n => c * (2 * n + 2 + 1) ^ d, fun x => c * ((encFEEncInput x).length + 1) ^ d,
      Nat.one_pos, Nat.one_pos, by fun_prop, ⟨k, State, hfin, machine, hrun⟩,
      fun κ msgLen _ msg hmsg key hkey => ?_⟩
    simp only [plainPKFE, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hkey
    subst hkey
    have hlen : (encFEEncInput ⟨κ, [], msg⟩).length = 2 * κ + 2 + msgLen := by
      simp only [encFEEncInput_apply, encFEEncInputFields, Turing.MultiTapeTM.encProd_apply,
        Turing.MultiTapeTM.encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_append,
        length_delimit, List.length_nil, List.length_replicate, hmsg]
      omega
    simp only [IsSublinearBound, pow_one, pow_zero, mul_one, hlen]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hCorr : plainPKFE.Correct := by
    intro κ _ C _ msg hmsg kp _ sk hsk ct hct
    simp only [plainPKFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk hct
    subst hsk hct
    simp only [plainPKFE]
    rw [decCode.decode_enc, ← BitString.ofFn_ofList hmsg,
      Cslib.Complexity.evalCircuitOutputs_code]
    simp [MultiBoolCircuit.evalList, BitString.ofList_ofFn]
  exact ⟨hPPT, hEnc, hCorr⟩

private def witnessNC0PRG : PRG.NC0PRGFamily :=
  PRG.NC0PRGFamily.ofLocality (fun n => n ^ 2) (fun _ _ _ => false) 0 2 (by norm_num)
    (Filter.Eventually.of_forall fun n => by
      have hpow : (n : ℝ) ^ (2 : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by
        rw [Real.rpow_two]
        push_cast
        ring
      rw [hpow, Nat.floor_natCast])
    (fun _ _ => by simp [BitString.essVars_const_false])
    ((ComputableInPolyTime.bitsReplicate false |>.comp
      (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 ^ 2)
        (encProd encUnary encBits) encUnary)).of_enc_eq fun p => congrArg encBits (by simp))

/-- Concrete non-vacuity witness: `feToIO` instantiated on `plainPKFE` and `witnessNC0PRG` is PPT
and perfectly correct on concrete 0-input, 1-input, and 2-input circuits. -/
private example :
    let hEnc := plainPKFE_props.2.1
    let O := feToIO plainPKFE hEnc witnessNC0PRG 1
    O.IsPPT ∧
      (∀ P ∈ (ProbComp.eval (O.obf 1 ⟨0, Circuit.oneGate (.const false) Fin.elim0⟩)).support,
        O.eval P [] = false) ∧
      (∀ (b : Bool) (P : List Bool),
        P ∈ (ProbComp.eval (O.obf 1 ⟨1, Circuit.id signature 1⟩)).support →
        O.eval P [b] = b) ∧
      (∀ (a b : Bool) (P : List Bool),
        P ∈ (ProbComp.eval (O.obf 1 ⟨2, Circuit.oneGate Op.and id⟩)).support →
        O.eval P [a, b] = (a && b)) :=
  ⟨feToIO_isPPT plainPKFE_props.2.1 plainPKFE_props.1 witnessNC0PRG 1,
   fun P hP => by
     simpa [interpretation] using feToIO_correct plainPKFE_props.2.1 plainPKFE_props.2.2
       witnessNC0PRG 1 1 ⟨0, Circuit.oneGate (.const false) Fin.elim0⟩ P hP Fin.elim0,
   fun b P hP => by
     simpa using feToIO_correct plainPKFE_props.2.1 plainPKFE_props.2.2 witnessNC0PRG 1 1
       ⟨1, Circuit.id signature 1⟩ P hP (fun _ => b),
   fun a b P hP => by
     simpa [interpretation, List.ofFn_succ] using
       feToIO_correct plainPKFE_props.2.1 plainPKFE_props.2.2 witnessNC0PRG 1 1
         ⟨2, Circuit.oneGate Op.and id⟩ P hP (fun i : Fin 2 => if i.val = 0 then a else b)⟩

/-- Concrete negative witness: `leafMultiCircuit` rejects non-equivalent 1-input circuits (`false`
vs `true`) as inadmissible for `FEChallenge.Admissible`. -/
private example (S : ℕ) :
    let c₀ : Circuit signature 1 1 := Circuit.oneGate (.const false) Fin.elim0
    let c₁ : Circuit signature 1 1 := Circuit.oneGate (.const true) Fin.elim0
    let pt₀ : NodePlaintext 1 1 1 := normalPlaintext (fun _ => false)
      (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 ⟨1, c₀⟩)) (fun _ => false)
    let pt₁ : NodePlaintext 1 1 1 := normalPlaintext (fun _ => false)
      (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 ⟨1, c₁⟩)) (fun _ => false)
    ¬ (⟨leafMultiCircuit 1 1 1, encodeNodePlaintext pt₀, encodeNodePlaintext pt₁⟩ :
        FEChallenge).Admissible S := by
  intro c₀ c₁ pt₀ pt₁ hAdm
  have hev := congrArg (fun l => l.getD 0 false) hAdm.eval_eq
  simp only [MultiBoolCircuit.evalList, leafMultiCircuit, ofList_encodeNodePlaintext,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 2 by omega, ↓reduceDIte,
    Option.getD_some] at hev
  rw [eval_leafCircuit (by omega) c₀ (by decide) pt₀ rfl ⟨0, by omega⟩,
    eval_leafCircuit (by omega) c₁ (by decide) pt₁ rfl ⟨0, by omega⟩] at hev
  simp [c₀, c₁, interpretation] at hev

end Cslib.Crypto.Obfuscation.FEToIO
