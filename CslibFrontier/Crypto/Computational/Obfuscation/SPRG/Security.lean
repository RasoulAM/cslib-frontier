/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Sampling
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Computational.SubExp.LeakageSim
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# JLS21 Section 4 `sPRG` hybrid security proof (Lemma 4.1, Claims 4.2-4.4, Theorem 4.1)

Proves sub-exponential pseudorandomness of the runtime-`(κ, n)` JLS21 Section 4 structured-seed
PRG `JLS21SPRGParams.toSPRGScheme : SPRGScheme` ([JainLinSahai2021], `arXiv:2008.09317v1`,
Section 4, pp. 13-19) from registered `SubExpFieldLPN` and `PRG.SubExpNC0PRG`:

1. **Prefix-truncation PRG lemma & Lemma 4.1 (`circuitIndistinguishableAt_truncEval_of_le`,
   `lemma41_indistinguishable`):** proves `(A, φ, A*s + e + σ, truncEval G(σ))` is
   circuit-indistinguishable from `(A, φ, u, r)` from single-secret LPN and `NC⁰` PRG security,
   using private `ComputableInPolyTime` word-level codecs synthesized into circuits.
2. **Leakage simulation and Claims 4.2-4.4:** applies 1-bit leakage simulation, tests the simulated
   flag with a 0-gate wiring circuit, postprocesses to `encIndexSeedOutput`, and transitions through
   `H_3` and `H_4` to `idealExactDist` and `idealDist`.
3. **Theorem 4.1 (`isSubExpPseudorandomAt_of_subExpFieldLPN`,
   `isSubExpPseudorandomWithError_const`):** proves per-schedule security directly from registered
   `SubExpFieldLPN` + `PRG.SubExpNC0PRG`, and uniform `SPRGScheme.IsSubExpPseudorandomWithError`
   across ALL `PolynomiallyBounded` schedules `n : ℕ → ℕ` (including constant `n = 0`/`1`),
   followed by concrete small-parameter boundary witnesses.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.mainRealDist`,
  `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.mainUnifDist`,
  `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.shiftOverheadArg`.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.circuitIndistinguishableAt_truncEval_of_le`: prefix truncation
  preserves `NC⁰` PRG circuit indistinguishability at cost `+ 2` gates.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.lemma41_indistinguishable`: JLS21 Lemma 4.1.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.isSubExpPseudorandomAt_of_subExpFieldLPN`,
  `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.isSubExpPseudorandomWithError_const`: JLS21
  Section 4 Theorem 4.1.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`):
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger, Olivia Daniels),
  and `CslibFrontier/Probability/StatisticalDistance/BindBad.lean`
  (Samuel Schlesinger, Phillipp Schoppmann).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.FieldLPN
open Cslib.Crypto.SubExp Cslib.Probability Cslib.ProbComp
open Turing.MultiTapeTM Filter Finset
open scoped BigOperators NNReal ENNReal _root_.Matrix

/-! ### 1. Word-level reduction codecs (`shiftLPNWord`, `postMaskWord`) -/

private structure ShiftLPNAux where
  modulus : ℕ
  samples : ℕ
  secDim : ℕ
  phiWord : List Bool
  seedBits : List Bool
  outBits : List Bool

private enc_structure encShiftLPNAux : ShiftLPNAux where
  modulus : encNat,
  samples : encUnary,
  secDim : encUnary,
  phiWord : encBits,
  seedBits : encBits,
  outBits : encBits

private def shiftLPNWord (aux : ShiftLPNAux) (matWord : List Bool) : List Bool :=
  let rows := PrimeLWE.decodeZModRows aux.modulus matWord
  let aRows := (List.range aux.samples).map fun i =>
    (List.range aux.secDim).map fun c => (rows.getD i []).getD (c + 1) 0 % aux.modulus
  let bList := (List.range aux.samples).map fun i =>
    ((rows.getD i []).getD 0 0 + if aux.seedBits.getD i false then 1 else 0) % aux.modulus
  delimit (delimit (PrimeLWE.encodeNatRows aRows) ++ aux.phiWord) ++
    (delimit (PrimeLWE.encodeNatVec bList) ++ aux.outBits)

private def shiftLPNRow (p : ShiftLPNAux × List Bool) (i : ℕ) : List ℕ :=
  (PrimeLWE.decodeZModRows p.1.modulus (undelimit p.2)).getD i []

private def shiftLPNCell (q : (ShiftLPNAux × List Bool) × ℕ) (c : ℕ) : ℕ :=
  (shiftLPNRow q.1 q.2).getD c 0

private theorem computableInPolyTime_shiftLPNFramed :
    ComputableInPolyTime
      (fun (aux, word) => delimit (shiftLPNWord aux (undelimit word)))
      (encProd encShiftLPNAux encBits) encBits := by
  let encP := encProd encShiftLPNAux encBits
  have hRows := PrimeLWE.computableInPolyTime_decodeZModRows
    (by polytime : ComputableInPolyTime (fun p : ShiftLPNAux × List Bool => p.1.modulus)
      encP encNat)
    (by polytime : ComputableInPolyTime (fun p : ShiftLPNAux × List Bool => undelimit p.2)
      encP encBits)
  have hRow : ComputableInPolyTime (fun (p, i) => shiftLPNRow p i)
      (encProd encP encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []
  have hCell : ComputableInPolyTime (fun (q, c) => shiftLPNCell q c)
      (encProd (encProd encP encUnary) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have hEncA := PrimeLWE.computableInPolyTime_encodeNatRows
    (by polytime : ComputableInPolyTime
      (fun p : ShiftLPNAux × List Bool => (List.range p.1.samples).map fun i =>
        (List.range p.1.secDim).map fun c => shiftLPNCell (p, i) (c + 1) % p.1.modulus)
      encP (encList (encList encNat)))
  have hEncB := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime
      (fun p : ShiftLPNAux × List Bool => (List.range p.1.samples).map fun i =>
        (shiftLPNCell (p, i) 0 + if p.1.seedBits.getD i false then 1 else 0) % p.1.modulus)
      encP (encList encNat))
  change ComputableInPolyTime (fun p : ShiftLPNAux × List Bool =>
    delimit (delimit (delimit (PrimeLWE.encodeNatRows ((List.range p.1.samples).map fun i =>
        (List.range p.1.secDim).map fun c => shiftLPNCell (p, i) (c + 1) % p.1.modulus)) ++
        p.1.phiWord) ++
      (delimit (PrimeLWE.encodeNatVec ((List.range p.1.samples).map fun i =>
        (shiftLPNCell (p, i) 0 + if p.1.seedBits.getD i false then 1 else 0) % p.1.modulus)) ++
        p.1.outBits)))
    encP encBits
  polytime

private structure PostMaskAux where
  outLen : ℕ
  mainFramedLen : ℕ

private enc_structure encPostMaskAux : PostMaskAux where
  outLen : encUnary,
  mainFramedLen : encUnary

private def postMaskWord (aux : PostMaskAux) (word : List Bool) : List Bool :=
  let mainWord := undelimit word
  let flag := word.getD aux.mainFramedLen false
  let idxWord := undelimit mainWord
  let rest := dropDelimited mainWord
  let bWord := undelimit rest
  let yWord := dropDelimited rest
  let bSnocWord := bWord ++ if flag then delimit (encIntBin 1) else delimit (encIntBin 0)
  let yOutWord := PrimeLWE.encodeNatVec
    ((List.range aux.outLen).map fun j => if flag && yWord.getD j false then 1 else 0)
  delimit idxWord ++ (delimit bSnocWord ++ yOutWord)

private theorem computableInPolyTime_postMaskFramed :
    ComputableInPolyTime
      (fun (aux, word) => delimit (postMaskWord aux (undelimit word)))
      (encProd encPostMaskAux encBits) encBits := by
  have hYOut := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime
      (fun (aux, word) => (List.range aux.outLen).map fun j =>
        if (undelimit word).getD aux.mainFramedLen false &&
          (dropDelimited (dropDelimited (undelimit (undelimit word)))).getD j false
        then 1 else 0) (encProd encPostMaskAux encBits) (encList encNat))
  unfold postMaskWord
  polytime

/-- Prefix-truncation PRG lemma: whenever `m ≤ G.outLen nPrg`, `truncEval G nPrg m` inherits
`CircuitIndistinguishableAt` from `G.eval nPrg` at cost `+ 2` gates and zero error loss. -/
theorem circuitIndistinguishableAt_truncEval_of_le (G : PRG.NC0PRGFamily)
    {nPrg m s : ℕ} {err : ℝ≥0} (hle : m ≤ G.outLen nPrg)
    (h : CircuitIndistinguishableAt (G.outLen nPrg) (s + 2) err
      ((PRG.Generator.mk (G.eval nPrg)).outputDist.map List.ofFn)
      (BitString.uniformList (G.outLen nPrg))) :
    CircuitIndistinguishableAt m s err
      ((PRG.Generator.mk (truncEval G nPrg m)).outputDist.map List.ofFn)
      (BitString.uniformList m) := by
  let sub (j : Fin (2 * m + 1)) : Fin (2 * G.outLen nPrg + 1) ⊕ Bool :=
    if h1 : j.val < 2 * m then .inl ⟨j.val, by omega⟩ else .inr false
  have hsub {bs : List Bool} (hlen : bs.length = G.outLen nPrg) :
      toFixedBitString m (bs.take m) = substitute sub (toFixedBitString (G.outLen nPrg) bs) := by
    funext j
    rcases Nat.even_or_odd' j.val with ⟨k, hk | hk⟩
    · have hjeq : j = ⟨2 * k, by omega⟩ := Fin.ext hk
      rw [hjeq, toFixedBitString_even]
      simp only [substitute, sub, List.length_take, hlen, Nat.min_eq_left hle]
      by_cases h1 : 2 * k < 2 * m
      · simp [h1, toFixedBitString_even, hlen, show k < m by omega,
          show k < G.outLen nPrg by omega]
      · simp [h1, show ¬ k < m by omega]
    · have hjeq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      rw [hjeq, toFixedBitString_odd]
      simp only [substitute, sub, show 2 * k + 1 < 2 * m by omega, ↓reduceDIte, Sum.elim_inl,
        toFixedBitString_odd]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega)]
  let F : Circuit signature (2 * G.outLen nPrg + 1) (2 * m + 1) := substituteCircuit sub
  have hmap := h.map_circuit F (by simp [F])
    (fun bs hbs => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      simp [Nat.min_eq_left hle])
    (fun bs hbs => by
      have hl := BitString.length_of_mem_support_uniformList hbs
      simp [hl, Nat.min_eq_left hle])
    (fun bs hbs => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact (eval_substituteCircuit _ _).trans (hsub (by simp)).symm)
    (fun bs hbs => (eval_substituteCircuit _ _).trans
      (hsub (BitString.length_of_mem_support_uniformList hbs)).symm)
  have hL : ((PRG.Generator.mk (G.eval nPrg)).outputDist.map List.ofFn).map (List.take m) =
      (PRG.Generator.mk (truncEval G nPrg m)).outputDist.map List.ofFn := by
    simp only [PRG.Generator.outputDist, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun σ =>
      List.ext_getElem (by simp [hle]) fun j hj _ => ?_)
    have hjm : j < m := by simpa [hle] using hj
    simp [truncEval, lt_of_lt_of_le hjm hle]
  have hR : (BitString.uniformList (G.outLen nPrg)).map (List.take m) =
      BitString.uniformList m := by
    have hsplit := BitString.uniformList_map_split m (G.outLen nPrg - m) (fun s₁ _ => s₁)
    rw [Nat.add_sub_of_le hle] at hsplit
    exact hsplit.trans ((congrArg (PMF.bind (BitString.uniformList m))
      (funext fun _ => PMF.map_const _ _)).trans (PMF.bind_pure _))
  rwa [hL, hR] at hmap

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

private theorem shiftLPNWord_encMatrix (κ n : ℕ)
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (σ : BitString (P.sampleLen κ n)) (y : BitString (P.outLen κ n))
    (A : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ)))
    (b₀ : Fin (P.sampleLen κ n) → ZMod (P.prime κ)) :
    shiftLPNWord
      ⟨P.prime κ, P.sampleLen κ n, P.secDim κ n,
        encFinNatVec (P.outLen κ n) (P.bucketParams κ n).numBuckets φ, List.ofFn σ, List.ofFn y⟩
      (PrimeLWE.encMatrix (P.sampleLen κ n) (P.secDim κ n + 1) (P.prime κ)
        (LWE.augmentedMatrix A b₀)) =
      P.encMainWord κ n A φ (b₀ + fun i => boolToZMod (P.prime κ) (σ i)) y := by
  have hp : 0 < P.prime κ := (Fact.out : Nat.Prime (P.prime κ)).pos
  dsimp only [shiftLPNWord, encMainWord]
  rw [PrimeLWE.decodeZModRows_encMatrix, encProd_apply, encIndex_apply, encIndexFields,
    encProd_apply, encProd_apply, encBits_apply]
  refine congrArg₂ (· ++ ·) (congrArg delimit (congrArg (· ++ _) (congrArg delimit ?_)))
    (congrArg (· ++ _) (congrArg delimit ?_))
  · refine PrimeLWE.encodeNatRows_eq_encMatrix _ A (by simp) (fun row hrow => ?_) (fun i c => ?_)
    · simp only [List.mem_map, List.mem_range] at hrow
      obtain ⟨i, -, rfl⟩ := hrow
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact Nat.mod_lt _ hp
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, List.getElem?_range c.isLt, List.getElem?_ofFn,
        i.isLt, Nat.succ_lt_succ c.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
        ZMod.natCast_mod]
      change (((LWE.augmentedMatrix A b₀ i c.succ).val : ℕ) : ZMod (P.prime κ)) = A i c
      simp [LWE.augmentedMatrix]
  · refine PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by simp) (fun x hx => ?_) (fun i => ?_)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Nat.mod_lt _ hp
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some, List.getElem?_ofFn,
        i.isLt, Nat.zero_lt_succ, ↓reduceDIte, ZMod.natCast_mod, Nat.cast_add, Pi.add_apply]
      have h0 : (LWE.augmentedMatrix A b₀ i ⟨0, Nat.zero_lt_succ _⟩).val = (b₀ i).val := by
        change (LWE.augmentedMatrix A b₀ i 0).val = (b₀ i).val
        simp [LWE.augmentedMatrix]
      rw [h0, ZMod.natCast_zmod_val]
      cases σ i <;> simp [boolToZMod]

private theorem postMaskWord_eq (κ n : ℕ)
    (A : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ)))
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (b : Fin (P.sampleLen κ n) → ZMod (P.prime κ)) (y : BitString (P.outLen κ n)) (flag : Bool) :
    postMaskWord ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩
      (List.ofFn (toFixedBitString (P.mainWidth κ n) (P.encMainWord κ n A φ b y)) ++ [flag]) =
      encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
        ⟨⟨A, φ⟩, Fin.snoc b (boolToZMod (P.prime κ) flag),
          fun j => if flag then boolToZMod (P.prime κ) (y j) else 0⟩ := by
  have hp1 : 1 < P.prime κ := (Fact.out : Nat.Prime (P.prime κ)).one_lt
  have hmainLen := P.length_encMainWord_le κ n A φ b y
  have hund : undelimit (List.ofFn (toFixedBitString (P.mainWidth κ n)
      (P.encMainWord κ n A φ b y)) ++ [flag]) = P.encMainWord κ n A φ b y := by
    rw [ofFn_toFixedBitString hmainLen, List.append_assoc, undelimit_delimit_append]
  have hflag : (List.ofFn (toFixedBitString (P.mainWidth κ n) (P.encMainWord κ n A φ b y)) ++
      [flag]).getD (2 * P.mainWidth κ n + 1) false = flag := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  have hsnoc : PrimeLWE.encZModVec (P.sampleLen κ n) (P.prime κ) b ++
      (if flag then delimit (encIntBin 1) else delimit (encIntBin 0)) =
      PrimeLWE.encZModVec (P.pubLen κ n) (P.prime κ)
        (Fin.snoc b (boolToZMod (P.prime κ) flag)) := by
    have hlist : List.ofFn (Fin.snoc (α := fun _ => ZMod (P.prime κ)) b
        (boolToZMod (P.prime κ) flag)) = List.ofFn b ++ [boolToZMod (P.prime κ) flag] :=
      List.ext_getElem (by simp) fun i hi₁ _ => by
        simp only [List.length_ofFn] at hi₁
        by_cases hlt : i < P.sampleLen κ n
        · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
          simpa using Fin.snoc_castSucc (α := fun _ => ZMod (P.prime κ))
            (boolToZMod (P.prime κ) flag) b ⟨i, hlt⟩
        · have heq : i = P.sampleLen κ n := by omega
          subst heq
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
          exact Fin.snoc_last (α := fun _ => ZMod (P.prime κ))
            (boolToZMod (P.prime κ) flag) b
    change encList (PrimeLWE.encZMod (P.prime κ)) (List.ofFn b) ++ _ =
      encList (PrimeLWE.encZMod (P.prime κ)) (List.ofFn (Fin.snoc b (boolToZMod (P.prime κ) flag)))
    rw [hlist, encList_append, encList_cons, encList_nil, List.append_nil]
    congr 1
    dsimp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk]
    cases flag <;> simp [boolToZMod, ZMod.cast_eq_val, ZMod.val_one]
  have hyOut : PrimeLWE.encodeNatVec ((List.range (P.outLen κ n)).map fun j =>
        if flag && (List.ofFn y).getD j false then 1 else 0) =
      PrimeLWE.encZModVec (P.outLen κ n) (P.prime κ)
        (fun j => if flag then boolToZMod (P.prime κ) (y j) else 0) := by
    refine PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by simp) (fun x hx => ?_) (fun j => ?_)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, -, rfl⟩ := hx
      split_ifs <;> omega
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
      cases flag <;> cases y j <;> simp [boolToZMod]
  dsimp only [postMaskWord]
  rw [hund, hflag, encIndexSeedOutput_apply, encIndexSeedOutputFields]
  have hmain : P.encMainWord κ n A φ b y = delimit (P.encIndex κ n ⟨A, φ⟩) ++
      (delimit (PrimeLWE.encZModVec (P.sampleLen κ n) (P.prime κ) b) ++ List.ofFn y) := rfl
  change delimit (undelimit (P.encMainWord κ n A φ b y)) ++
      (delimit (undelimit (dropDelimited (P.encMainWord κ n A φ b y)) ++ _) ++ _) =
    delimit (P.encIndex κ n ⟨A, φ⟩) ++
      (delimit (PrimeLWE.encZModVec (P.pubLen κ n) (P.prime κ)
        (Fin.snoc b (boolToZMod (P.prime κ) flag))) ++
        PrimeLWE.encZModVec (P.outLen κ n) (P.prime κ)
          (fun j => if flag then boolToZMod (P.prime κ) (y j) else 0))
  simp only [hmain, undelimit_delimit_append, dropDelimited_delimit_append, hsnoc, hyOut]

/-! ### 2. Intermediate main-view distributions and JLS21 Lemma 4.1 -/

/-- Main-view distribution `X_real = encMainWord (A, φ, A*s + e + σ, truncEval G(σ))`. -/
@[expose] noncomputable def mainRealDist (κ n : ℕ) : PMF (List Bool) :=
  (P.exactSeedLaw κ n).map fun ⟨idx, σ, s, e⟩ =>
    P.encMainWord κ n idx.matrix idx.bucketMap
      (idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i))
      (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ)

private noncomputable def mainMidDist (κ n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
    (ZMod (P.prime κ)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind fun φ =>
    (PMF.uniformOfFintype (Fin (P.sampleLen κ n) → ZMod (P.prime κ))).bind fun u =>
    (PMF.uniformOfFintype (BitString (P.sampleLen κ n))).map fun σ =>
      P.encMainWord κ n A φ u (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ)

/-- Uniform main-view distribution `X_u = encMainWord (A, φ, u, r)`. -/
@[expose] noncomputable def mainUnifDist (κ n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
    (ZMod (P.prime κ)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind fun φ =>
    (PMF.uniformOfFintype (Fin (P.sampleLen κ n) → ZMod (P.prime κ))).bind fun u =>
    (PMF.uniformOfFintype (BitString (P.outLen κ n))).map fun r => P.encMainWord κ n A φ u r

private noncomputable def mainLPNUnifDist (κ n : ℕ) : PMF (List Bool) :=
  (P.exactSeedLaw κ n).bind fun ⟨idx, σ, s, e⟩ =>
    (PMF.uniformOfFintype (BitString (P.outLen κ n))).map fun r =>
      P.encMainWord κ n idx.matrix idx.bucketMap
        (idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)) r

/-- Polynomial input-length bound passed to the `shiftLPNWord` circuit-size polynomial. -/
@[expose] def shiftOverheadArg (κ n : ℕ) : ℕ :=
  16 * ((P.prime κ).size + P.sampleLen κ n + P.secDim κ n +
    encFinNatVecMaxLen (P.outLen κ n) (P.bucketParams κ n).numBuckets + P.outLen κ n + 1) +
    (2 * PrimeLWE.encMatrixMaxLen (P.sampleLen κ n) (P.secDim κ n + 1) (P.prime κ) + 1) +
    (2 * P.mainWidth κ n + 1)

private theorem length_shiftLPNAux_le (κ n : ℕ)
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (σ : BitString (P.sampleLen κ n)) (y : BitString (P.outLen κ n)) :
    (encShiftLPNAux ⟨P.prime κ, P.sampleLen κ n, P.secDim κ n,
      encFinNatVec (P.outLen κ n) (P.bucketParams κ n).numBuckets φ,
      List.ofFn σ, List.ofFn y⟩).length +
      (2 * PrimeLWE.encMatrixMaxLen (P.sampleLen κ n) (P.secDim κ n + 1) (P.prime κ) + 1) +
      (2 * P.mainWidth κ n + 1) ≤ P.shiftOverheadArg κ n := by
  have hphi := length_encFinNatVec_le φ
  simp only [encShiftLPNAux_apply, encProd_apply, encNat_apply, encUnary_apply, encBits_apply,
    List.length_append, length_delimit, List.length_replicate, List.length_ofFn,
    Nat.size_eq_bits_len, shiftOverheadArg]
  omega

private theorem circuitIndistinguishableAt_shiftLPN (nSched : ℕ → ℕ) (κ : ℕ)
    {pShift : ℕ → ℕ} (hpMono : Monotone pShift)
    (hSynth : ∀ (aux : ShiftLPNAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pShift ((encShiftLPNAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn,
        D.eval interpretation x = BitString.ofList wOut
          (delimit (shiftLPNWord aux (undelimit (List.ofFn x)))))
    (μAux : PMF ((Fin (P.outLen κ (nSched κ)) → Fin (P.bucketParams κ (nSched κ)).numBuckets) ×
      BitString (P.sampleLen κ (nSched κ)) × BitString (P.outLen κ (nSched κ))))
    {sizeBound : ℕ} {err : ℝ≥0}
    (hLPN : CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (sizeBound + pShift (P.shiftOverheadArg κ (nSched κ))) err
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ)) :
    CircuitIndistinguishableAt (P.mainWidth κ (nSched κ)) sizeBound err
      (μAux.bind fun ⟨φ, σ, y⟩ =>
        (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
          (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ).map
          (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
            encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
            List.ofFn σ, List.ofFn y⟩))
      (μAux.bind fun ⟨φ, σ, y⟩ =>
        (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
          (fun k => P.sampleLen k (nSched k)) P.prime κ).map
          (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
            encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
            List.ofFn σ, List.ofFn y⟩)) := by
  let n := nSched κ
  refine CircuitIndistinguishableAt.bind_of_support μAux _ _ fun ⟨φ, σ, y⟩ _ => ?_
  set aux : ShiftLPNAux := ⟨P.prime κ, P.sampleLen κ n, P.secDim κ n,
    encFinNatVec (P.outLen κ n) (P.bucketParams κ n).numBuckets φ, List.ofFn σ, List.ofFn y⟩
  set wIn := PrimeLWE.encMatrixMaxLen (P.sampleLen κ n) (P.secDim κ n + 1) (P.prime κ)
  obtain ⟨F, hFsize, hFeval⟩ := hSynth aux (2 * wIn + 1) (2 * P.mainWidth κ n + 1)
  have hFbound : F.size ≤ pShift (P.shiftOverheadArg κ n) :=
    hFsize.trans (hpMono (P.length_shiftLPNAux_le κ n φ σ y))
  have hlenOut (M : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n + 1)) (ZMod (P.prime κ))) :
      (shiftLPNWord aux
        (PrimeLWE.encMatrix (P.sampleLen κ n) (P.secDim κ n + 1) (P.prime κ) M)).length ≤
        P.mainWidth κ n := by
    let pM := LWE.augmentedMatrixEquiv.symm M
    have hM : M = LWE.augmentedMatrix pM.1 pM.2 :=
      (LWE.augmentedMatrixEquiv.apply_symm_apply M).symm
    rw [hM, P.shiftLPNWord_encMatrix κ n φ σ y pM.1 pM.2]
    exact P.length_encMainWord_le κ n pM.1 φ _ y
  have hlenR : ∀ bs ∈ (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
      (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ).support,
      (shiftLPNWord aux bs).length ≤ P.mainWidth κ n := fun bs hbs => by
    obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact hlenOut M
  have hlenU : ∀ bs ∈ (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
      (fun k => P.sampleLen k (nSched k)) P.prime κ).support,
      (shiftLPNWord aux bs).length ≤ P.mainWidth κ n := fun bs hbs => by
    obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact hlenOut M
  have heqF (bs : List Bool) (hbs : bs.length ≤ wIn) :
      F.eval interpretation (toFixedBitString wIn bs) =
        toFixedBitString (P.mainWidth κ n) (shiftLPNWord aux bs) := by
    rw [hFeval, undelimit_ofFn_toFixedBitString hbs]
    rfl
  exact hLPN.map_circuit F hFbound hlenR hlenU
    (fun bs hbs => heqF bs (hLPN.1 bs hbs)) (fun bs hbs => heqF bs (hLPN.2.1 bs hbs))

private theorem shiftLPN_real_map (nSched : ℕ → ℕ) (κ : ℕ)
    (φ : Fin (P.outLen κ (nSched κ)) → Fin (P.bucketParams κ (nSched κ)).numBuckets)
    (σ : BitString (P.sampleLen κ (nSched κ))) (y : BitString (P.outLen κ (nSched κ))) :
    (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
      (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ).map
      (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
        encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
        List.ofFn σ, List.ofFn y⟩) =
      (PMF.uniformOfFintype (Fin (P.secDim κ (nSched κ)) → ZMod (P.prime κ))).bind fun s =>
      (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ (nSched κ)))
        (Fin (P.secDim κ (nSched κ))) (ZMod (P.prime κ)))).bind fun A =>
        (PMF.pi fun _ : Fin (P.sampleLen κ (nSched κ)) => P.lpnNoise κ (nSched κ)).map fun e =>
          P.encMainWord κ (nSched κ) A φ
            (A *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)) y := by
  simp only [PrimeLWE.realEnsemble, LWE.publicMatrixLaw, PMF.map, PMF.bind_bind, PMF.pure_bind,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def]
  refine congrArg _ (funext fun s => congrArg _ (funext fun A => congrArg _ (funext fun e => ?_)))
  exact congrArg PMF.pure (P.shiftLPNWord_encMatrix κ (nSched κ) φ σ y A (A *ᵥ s + e))

private theorem shiftLPN_unif_map (nSched : ℕ → ℕ) (κ : ℕ)
    (φ : Fin (P.outLen κ (nSched κ)) → Fin (P.bucketParams κ (nSched κ)).numBuckets)
    (σ : BitString (P.sampleLen κ (nSched κ))) (y : BitString (P.outLen κ (nSched κ))) :
    (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
      (fun k => P.sampleLen k (nSched k)) P.prime κ).map
      (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
        encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
        List.ofFn σ, List.ofFn y⟩) =
      (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ (nSched κ)))
        (Fin (P.secDim κ (nSched κ))) (ZMod (P.prime κ)))).bind fun A =>
        (PMF.uniformOfFintype (Fin (P.sampleLen κ (nSched κ)) → ZMod (P.prime κ))).map fun u =>
          P.encMainWord κ (nSched κ) A φ u y := by
  rw [PrimeLWE.uniformEnsemble, ← LWE.uniformOfFintype_augmentedMatrix]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun A => ?_)
  have hshift : ((PMF.uniformOfFintype (Fin (P.sampleLen κ (nSched κ)) → ZMod (P.prime κ))).map
      fun u => P.encMainWord κ (nSched κ) A φ
        (u + fun i => boolToZMod (P.prime κ) (σ i)) y) =
      (PMF.uniformOfFintype (Fin (P.sampleLen κ (nSched κ)) → ZMod (P.prime κ))).map fun u =>
        P.encMainWord κ (nSched κ) A φ u y := by
    simp only [PMF.map, Function.comp_def]
    relabel_uniform (Equiv.addRight (fun i => boolToZMod (P.prime κ) (σ i)))
  exact (congrArg (PMF.map · _) (funext fun u =>
    P.shiftLPNWord_encMatrix κ (nSched κ) φ σ y A u)).trans hshift

private theorem mainRealDist_eq_shiftLPN (nSched : ℕ → ℕ) (κ : ℕ) :
    P.mainRealDist κ (nSched κ) =
      ((PMF.uniformOfFintype (Fin (P.outLen κ (nSched κ)) →
          Fin (P.bucketParams κ (nSched κ)).numBuckets)).bind fun φ =>
        (PMF.uniformOfFintype (BitString (P.sampleLen κ (nSched κ)))).map fun σ =>
          (φ, σ, truncEval P.prg (P.sampleLen κ (nSched κ)) (P.outLen κ (nSched κ)) σ)).bind
        fun ⟨φ, σ, y⟩ =>
          (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ).map
            (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
              encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
              List.ofFn σ, List.ofFn y⟩) := by
  simp only [pmf_norm]
  simp_rw [P.shiftLPN_real_map nSched κ]
  simp only [mainRealDist, exactSeedLaw, pmf_norm]
  pmf_swap

private theorem mainMidDist_eq_shiftLPN (nSched : ℕ → ℕ) (κ : ℕ) :
    P.mainMidDist κ (nSched κ) =
      ((PMF.uniformOfFintype (Fin (P.outLen κ (nSched κ)) →
          Fin (P.bucketParams κ (nSched κ)).numBuckets)).bind fun φ =>
        (PMF.uniformOfFintype (BitString (P.sampleLen κ (nSched κ)))).map fun σ =>
          (φ, σ, truncEval P.prg (P.sampleLen κ (nSched κ)) (P.outLen κ (nSched κ)) σ)).bind
        fun ⟨φ, σ, y⟩ =>
          (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime κ).map
            (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
              encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
              List.ofFn σ, List.ofFn y⟩) := by
  simp only [pmf_norm]
  simp_rw [P.shiftLPN_unif_map nSched κ]
  simp only [mainMidDist, pmf_norm]
  pmf_swap

private theorem mainLPNUnifDist_eq_shiftLPN (nSched : ℕ → ℕ) (κ : ℕ) :
    P.mainLPNUnifDist κ (nSched κ) =
      ((PMF.uniformOfFintype (Fin (P.outLen κ (nSched κ)) →
          Fin (P.bucketParams κ (nSched κ)).numBuckets)).bind fun φ =>
        (PMF.uniformOfFintype (BitString (P.sampleLen κ (nSched κ)))).bind fun σ =>
          (PMF.uniformOfFintype (BitString (P.outLen κ (nSched κ)))).map fun r => (φ, σ, r)).bind
        fun ⟨φ, σ, y⟩ =>
          (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ).map
            (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
              encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
              List.ofFn σ, List.ofFn y⟩) := by
  simp only [mainLPNUnifDist, exactSeedLaw, pmf_norm]
  simp_rw [P.shiftLPN_real_map nSched κ]
  pmf_swap

private theorem mainUnifDist_eq_shiftLPN (nSched : ℕ → ℕ) (κ : ℕ) :
    P.mainUnifDist κ (nSched κ) =
      ((PMF.uniformOfFintype (Fin (P.outLen κ (nSched κ)) →
          Fin (P.bucketParams κ (nSched κ)).numBuckets)).bind fun φ =>
        (PMF.uniformOfFintype (BitString (P.sampleLen κ (nSched κ)))).bind fun σ =>
          (PMF.uniformOfFintype (BitString (P.outLen κ (nSched κ)))).map fun r => (φ, σ, r)).bind
        fun ⟨φ, σ, y⟩ =>
          (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime κ).map
            (shiftLPNWord ⟨P.prime κ, P.sampleLen κ (nSched κ), P.secDim κ (nSched κ),
              encFinNatVec (P.outLen κ (nSched κ)) (P.bucketParams κ (nSched κ)).numBuckets φ,
              List.ofFn σ, List.ofFn y⟩) := by
  simp only [mainUnifDist, pmf_norm]
  simp_rw [P.shiftLPN_unif_map nSched κ]
  simp only [PMF.bind_const, pmf_norm]
  pmf_swap

private theorem lemma41_indistinguishable_of_synth (nSched : ℕ → ℕ) (κ : ℕ)
    {pShift : ℕ → ℕ} (hpMono : Monotone pShift)
    (hSynth : ∀ (aux : ShiftLPNAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pShift ((encShiftLPNAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn,
        D.eval interpretation x = BitString.ofList wOut
          (delimit (shiftLPNWord aux (undelimit (List.ofFn x)))))
    {sizeBound : ℕ} {εLPN εPRG : ℝ≥0}
    (hle : P.outLen κ (nSched κ) ≤ P.prg.outLen (P.sampleLen κ (nSched κ)))
    (hLPN : CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (sizeBound + pShift (P.shiftOverheadArg κ (nSched κ))) εLPN
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime
        (fun k => bernoulliFieldNoise (P.prime k) (lpnRate (P.secDim k (nSched k)) P.delta)
          (lpnRate_le_one _ P.delta_pos.le)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ))
    (hPRG : CircuitIndistinguishableAt (P.prg.outLen (P.sampleLen κ (nSched κ)))
      (sizeBound + 4) εPRG
      ((PRG.Generator.mk (P.prg.eval (P.sampleLen κ (nSched κ)))).outputDist.map List.ofFn)
      (BitString.uniformList (P.prg.outLen (P.sampleLen κ (nSched κ))))) :
    CircuitIndistinguishableAt (P.mainWidth κ (nSched κ)) sizeBound (εLPN + εPRG)
      (P.mainRealDist κ (nSched κ)) (P.mainUnifDist κ (nSched κ)) := by
  set n := nSched κ
  have hPRG_trunc := circuitIndistinguishableAt_truncEval_of_le (s := sizeBound + 2) P.prg hle
    (hPRG.mono (by omega) le_rfl)
  have hHopA : CircuitIndistinguishableAt (P.mainWidth κ n) sizeBound εLPN
      (P.mainRealDist κ n) (P.mainMidDist κ n) := by
    rw [P.mainRealDist_eq_shiftLPN nSched κ, P.mainMidDist_eq_shiftLPN nSched κ]
    exact P.circuitIndistinguishableAt_shiftLPN nSched κ hpMono hSynth _ hLPN
  have hHopB : CircuitIndistinguishableAt (P.mainWidth κ n) sizeBound εPRG
      (P.mainMidDist κ n) (P.mainUnifDist κ n) := by
    let μPref := (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
      (ZMod (P.prime κ)))).bind fun A =>
      (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind
        fun φ => (PMF.uniformOfFintype (Fin (P.sampleLen κ n) → ZMod (P.prime κ))).map
          fun u => (A, φ, u)
    let pref : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ)) ×
        (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets) ×
        (Fin (P.sampleLen κ n) → ZMod (P.prime κ)) → List Bool
      | (A, φ, u) => delimit (P.encIndex κ n ⟨A, φ⟩) ++
          delimit (PrimeLWE.encZModVec (P.sampleLen κ n) (P.prime κ) u)
    have hmid : P.mainMidDist κ n = μPref.bind fun q =>
        ((PRG.Generator.mk (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n))).outputDist.map
          List.ofFn).map (pref q ++ ·) := by
      simp [mainMidDist, μPref, pref, encMainWord, encProd_apply, encBits_apply,
        PRG.Generator.outputDist, PMF.bind_bind, PMF.bind_map, PMF.map_comp, List.append_assoc,
        Function.comp_def]
    have hunif : P.mainUnifDist κ n = μPref.bind fun q =>
        (BitString.uniformList (P.outLen κ n)).map (pref q ++ ·) := by
      simp [mainUnifDist, μPref, pref, encMainWord, encProd_apply, encBits_apply,
        BitString.uniformList, PMF.bind_bind, PMF.bind_map, PMF.map_comp, List.append_assoc,
        Function.comp_def]
    rw [hmid, hunif]
    refine CircuitIndistinguishableAt.bind_map_append μPref pref _ _ (fun ⟨A, φ, u⟩ _ => ?_)
      (fun _ _ => hPRG_trunc)
    simp only [pref, List.length_append, length_delimit, mainWidth]
    have h1 := P.length_encIndex_le κ n ⟨A, φ⟩
    have h2 := PrimeLWE.length_encZModVec_le u
    omega
  exact hHopA.trans hHopB

/-- **JLS21 Lemma 4.1 (concrete)**: there exists a universal monotone polynomially bounded
circuit-size overhead schedule `pShift` such that for any schedule `nSched`, security parameter `κ`,
circuit size `sizeBound`, and advantages `εLPN, εPRG`, whenever
`P.outLen κ (nSched κ) ≤ P.prg.outLen (P.sampleLen κ (nSched κ))`, single-secret sparse LPN and
`NC⁰` PRG circuit indistinguishability imply `(A, φ, A*s + e + σ, truncEval G(σ))` is
circuit-indistinguishable from `(A, φ, u, r)`. -/
theorem lemma41_indistinguishable :
    ∃ pShift : ℕ → ℕ, PolynomiallyBounded pShift ∧ Monotone pShift ∧
      ∀ (nSched : ℕ → ℕ) (κ sizeBound : ℕ) {εLPN εPRG : ℝ≥0},
        P.outLen κ (nSched κ) ≤ P.prg.outLen (P.sampleLen κ (nSched κ)) →
        CircuitIndistinguishableAt
          (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ))
            (P.secDim κ (nSched κ) + 1) (P.prime κ))
          (sizeBound + pShift (P.shiftOverheadArg κ (nSched κ))) εLPN
          (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime
            (fun k => bernoulliFieldNoise (P.prime k) (lpnRate (P.secDim k (nSched k)) P.delta)
              (lpnRate_le_one _ P.delta_pos.le)) κ)
          (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
            (fun k => P.sampleLen k (nSched k)) P.prime κ) →
        CircuitIndistinguishableAt (P.prg.outLen (P.sampleLen κ (nSched κ)))
          (sizeBound + 4) εPRG
          ((PRG.Generator.mk (P.prg.eval (P.sampleLen κ (nSched κ)))).outputDist.map List.ofFn)
          (BitString.uniformList (P.prg.outLen (P.sampleLen κ (nSched κ)))) →
        CircuitIndistinguishableAt (P.mainWidth κ (nSched κ)) sizeBound (εLPN + εPRG)
          (P.mainRealDist κ (nSched κ)) (P.mainUnifDist κ (nSched κ)) := by
  obtain ⟨pShift, hpPoly, hpMono, hSynth⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux computableInPolyTime_shiftLPNFramed
  exact ⟨pShift, hpPoly, hpMono, fun nSched κ _ _ _ hle hLPN hPRG =>
    P.lemma41_indistinguishable_of_synth nSched κ hpMono hSynth hle hLPN hPRG⟩

/-! ### 3. Hops 2-6: leakage simulation, simulator failure bound, and postprocessing -/

private theorem circuitIndistinguishableAt_ofFn_toFixed {w s : ℕ} {err : ℝ≥0}
    {X Y : PMF (List Bool)} (h : CircuitIndistinguishableAt w (s + 2) err X Y) :
    CircuitIndistinguishableAt (2 * w + 1) s err
      (X.map fun bs => List.ofFn (toFixedBitString w bs))
      (Y.map fun bs => List.ofFn (toFixedBitString w bs)) := by
  let F : Circuit signature (2 * w + 1) (2 * (2 * w + 1) + 1) :=
    substituteCircuit (delimitExactSub (2 * w + 1))
  exact h.map_circuit F (by simp [F]) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun bs _ => (eval_substituteCircuit _ _).trans (toFixedBitString_ofFn_eq_substitute _).symm)
    (fun bs _ => (eval_substituteCircuit _ _).trans (toFixedBitString_ofFn_eq_substitute _).symm)

private theorem circuitIndistinguishableAt_append_true {w s : ℕ} {err : ℝ≥0}
    {X Y : PMF (List Bool)}
    (hXlen : ∀ bs ∈ X.support, bs.length = w) (hYlen : ∀ bs ∈ Y.support, bs.length = w)
    (h : CircuitIndistinguishableAt w (s + 2) err X Y) :
    CircuitIndistinguishableAt (w + 1) s err
      (X.map fun bs => bs ++ [true]) (Y.map fun bs => bs ++ [true]) := by
  let sub (j : Fin (2 * (w + 1) + 1)) : Fin (2 * w + 1) ⊕ Bool :=
    if h1 : j.val < 2 * w then .inl ⟨j.val, by omega⟩ else .inr (decide (j.val ≤ 2 * w + 1))
  have hsub {bs : List Bool} (hlen : bs.length = w) :
      toFixedBitString (w + 1) (bs ++ [true]) = substitute sub (toFixedBitString w bs) := by
    funext ⟨j, hj⟩
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;> simp only [toFixedBitString_even,
      toFixedBitString_odd, substitute, sub, List.length_append, List.length_singleton, hlen]
    · split_ifs with h1
      · simp [toFixedBitString_even, hlen, show k < w by omega, show k ≤ w by omega]
      · simp [show k ≤ w ↔ 2 * k ≤ 2 * w + 1 by omega]
    · split_ifs with h1
      · simp [toFixedBitString_odd, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : k < bs.length)]
      · simp [show k = w by omega, List.getD_eq_getElem?_getD, hlen]
  exact h.map_circuit (substituteCircuit sub) (by simp)
    (fun bs hbs => by simp [hXlen bs hbs]) (fun bs hbs => by simp [hYlen bs hbs])
    (fun bs hbs => (eval_substituteCircuit _ _).trans (hsub (hXlen bs hbs)).symm)
    (fun bs hbs => (eval_substituteCircuit _ _).trans (hsub (hYlen bs hbs)).symm)

private def postOverheadArg (κ n : ℕ) : ℕ :=
  (2 * P.outLen κ n + 1) + (2 * P.mainWidth κ n + 1) +
    (2 * (2 * P.mainWidth κ n + 2) + 1) + (2 * P.sprgOutputWidth κ n + 1)

private theorem length_postMaskAux_le (κ n : ℕ) :
    (encPostMaskAux ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩).length +
      (2 * (2 * P.mainWidth κ n + 2) + 1) + (2 * P.sprgOutputWidth κ n + 1) ≤
      P.postOverheadArg κ n := by
  simp only [encPostMaskAux_apply, encProd_apply, encUnary_apply, List.length_append,
    length_delimit, List.length_replicate, postOverheadArg]
  omega

private theorem prob_trailing_false_le {W s : ℕ} {err : ℝ≥0}
    (μ₁ μ₂ : PMF (BitString W × Bool))
    (hind : CircuitIndistinguishableAt (W + 1) s err
      (μ₁.map fun p => List.ofFn p.1 ++ [p.2]) (μ₂.map fun p => List.ofFn p.1 ++ [p.2])) :
    ((μ₂.map Prod.snd) false).toNNReal ≤ ((μ₁.map Prod.snd) false).toNNReal + err := by
  let Dlast : Circuit signature (2 * (W + 1) + 1) 1 :=
    Circuit.wiring signature fun _ => ⟨2 * W + 1, by omega⟩
  have hEval (μ : PMF (BitString W × Bool)) : ((μ.map fun p => List.ofFn p.1 ++ [p.2]).map
      fun bs => Dlast.eval interpretation (toFixedBitString (W + 1) bs) 0) = μ.map Prod.snd :=
    (PMF.map_comp ..).trans <| congrArg (PMF.map · μ) <| funext fun ⟨x, b⟩ => by
      simp [Dlast, Circuit.eval_wiring, toFixedBitString_odd (w := W + 1) (i := W) _ (by omega),
        List.getD_eq_getElem?_getD]
  have hsum (ν : PMF Bool) : Pr[ν] + (ν false).toReal = 1 := by
    simpa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), tsum_bool]
      using congrArg ENNReal.toReal ν.tsum_coe
  have hAdv := (abs_le.mp (by
    simpa only [coe_circuitDistinguishingAdvantage, hEval μ₁, hEval μ₂] using
      NNReal.coe_le_coe.mpr (hind.2.2 Dlast (Nat.zero_le s)))).2
  exact NNReal.coe_le_coe.mp (by
    change ((μ₂.map Prod.snd) false).toReal ≤ ((μ₁.map Prod.snd) false).toReal + (err : ℝ)
    linarith [hsum (μ₁.map Prod.snd), hsum (μ₂.map Prod.snd)])

private theorem exactSeedLaw_honestFlag_false (κ n : ℕ) :
    ((P.exactSeedLaw κ n).map fun ⟨idx, _, _, e⟩ => P.honestFlag κ n idx.bucketMap e) false =
      (P.probFlagFalse κ n : ℝ≥0∞) := by
  have hm : ((P.exactSeedLaw κ n).map fun ⟨idx, _, _, e⟩ => P.honestFlag κ n idx.bucketMap e) =
      (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind
        fun φ => (PMF.pi fun _ : Fin (P.sampleLen κ n) => P.lpnNoise κ n).map fun e =>
          P.honestFlag κ n φ e := by
    simp only [exactSeedLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [hm]
  exact (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm

private theorem postMask_len_mainUnif (κ n : ℕ) {bs : List Bool}
    (hbs : bs ∈ ((P.mainUnifDist κ n).map fun mw =>
      List.ofFn (toFixedBitString (P.mainWidth κ n) mw) ++ [true]).support) :
    (postMaskWord ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩ bs).length ≤ P.sprgOutputWidth κ n := by
  dsimp only [mainUnifDist] at hbs
  supp_cases hbs
  rw [P.postMaskWord_eq]
  exact P.length_encIndexSeedOutput_le κ n _

private theorem concrete_hybrid_leakage (κ n s1 : ℕ) {εSim δ41 : ℝ≥0} (hεSim : 0 < εSim)
    (h41 : CircuitIndistinguishableAt (P.mainWidth κ n)
      (s1 + leakageSimSize 1 s1 (leakageSimRounds 1 εSim) + 4) δ41
      (P.mainRealDist κ n) (P.mainUnifDist κ n)) :
    let W := 2 * P.mainWidth κ n + 1
    let μReal : PMF (BitString W × Bool) := (P.exactSeedLaw κ n).map fun ⟨idx, σ, s, e⟩ =>
      (toFixedBitString (P.mainWidth κ n) (P.encMainWord κ n idx.matrix idx.bucketMap
        (idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i))
        (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ)), P.honestFlag κ n idx.bucketMap e)
    let Yu : PMF (BitString W) := (P.mainUnifDist κ n).map (toFixedBitString (P.mainWidth κ n))
    CircuitIndistinguishableAt (W + 1) s1
      (2 * (εSim + δ41) + P.probFlagFalse κ n)
      (μReal.map fun p => List.ofFn p.1 ++ [p.2])
      (Yu.map fun x => List.ofFn x ++ [true]) := by
  intro W μReal Yu
  obtain ⟨sim, -, hsim⟩ := exists_leakageSim_bit_of_indistinguishable hεSim μReal Yu
    (by simpa only [μReal, mainRealDist, Yu, PMF.map_comp, Function.comp_def] using
      circuitIndistinguishableAt_ofFn_toFixed h41)
  let J : PMF (BitString W × Bool) := Yu.bind fun x => sim.law.map fun C =>
    (x, C.eval interpretation x 0)
  have hSimWord : (Yu.bind fun x => sim.law.map fun C =>
      List.ofFn x ++ [C.eval interpretation x 0]) = J.map fun p => List.ofFn p.1 ++ [p.2] := by
    simp [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hOneWord : (Yu.map fun x => List.ofFn x ++ [true]) =
      J.map fun p => List.ofFn p.1 ++ [true] := by
    simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind Yu) (funext fun _ => (PMF.map_const sim.law _).symm)
  have hSimBound := prob_trailing_false_le μReal J (hSimWord ▸ hsim)
  rw [show ((μReal.map Prod.snd) false).toNNReal = P.probFlagFalse κ n by
    simpa only [μReal, PMF.map_comp, Function.comp_def, ENNReal.toNNReal_coe] using
      congrArg ENNReal.toNNReal (P.exactSeedLaw_honestFlag_false κ n)] at hSimBound
  have h4 : CircuitIndistinguishableAt (W + 1) s1 ((J.map Prod.snd) false).toNNReal
      (Yu.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0])
      (Yu.map fun x => List.ofFn x ++ [true]) :=
    SubExp.circuitIndistinguishableAt_of_closeTo hsim.2.1 (fun bs hbs => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      simp [W]) (by
        rw [hSimWord, hOneWord, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
          ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        exact CloseTo.map_of_bad J (Prod.snd ⁻¹' {false}) _ _ fun ⟨_, b⟩ _ hb => by
          cases b <;> simp_all)
  exact (hsim.trans h4).mono le_rfl (by
    rw [← NNReal.coe_le_coe]
    cast_linarith [hSimBound])

private theorem concrete_hop5_post (nSched : ℕ → ℕ) (κ s : ℕ)
    {pShift pPost : ℕ → ℕ} (hpShiftMono : Monotone pShift)
    (hShiftSynth : ∀ (aux : ShiftLPNAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pShift ((encShiftLPNAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn, D.eval interpretation x =
        BitString.ofList wOut (delimit (shiftLPNWord aux (undelimit (List.ofFn x)))))
    (Fpost : Circuit signature (2 * (2 * P.mainWidth κ (nSched κ) + 2) + 1)
      (2 * P.sprgOutputWidth κ (nSched κ) + 1))
    (hFpostLe : Fpost.size ≤ pPost (P.postOverheadArg κ (nSched κ)))
    (hFpostEv : ∀ bs : List Bool, bs.length ≤ 2 * P.mainWidth κ (nSched κ) + 2 →
      Fpost.eval interpretation (toFixedBitString (2 * P.mainWidth κ (nSched κ) + 2) bs) =
        toFixedBitString (P.sprgOutputWidth κ (nSched κ))
          (postMaskWord ⟨P.outLen κ (nSched κ), 2 * P.mainWidth κ (nSched κ) + 1⟩ bs))
    {δ : ℝ≥0}
    (hLPN : CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (s + pPost (P.postOverheadArg κ (nSched κ)) + 4 + pShift (P.shiftOverheadArg κ (nSched κ))) δ
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ)) :
    let n := nSched κ
    let auxP : PostMaskAux := ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩
    CircuitIndistinguishableAt (P.sprgOutputWidth κ n) s δ
      ((((P.mainUnifDist κ n).map fun bs => List.ofFn (toFixedBitString (P.mainWidth κ n) bs)).map
        fun bs => bs ++ [true]).map (postMaskWord auxP))
      ((((P.mainLPNUnifDist κ n).map fun bs =>
          List.ofFn (toFixedBitString (P.mainWidth κ n) bs)).map
        fun bs => bs ++ [true]).map (postMaskWord auxP)) := by
  intro n auxP
  have hlen (μ : PMF (List Bool)) : ∀ bs ∈ (μ.map fun bs =>
      List.ofFn (toFixedBitString (P.mainWidth κ n) bs)).support,
      bs.length = 2 * P.mainWidth κ n + 1 :=
    fun _ h => ((PMF.mem_support_map_iff _ _ _).mp h).elim fun _ ⟨_, e⟩ => e ▸ List.length_ofFn
  have hPair := circuitIndistinguishableAt_append_true (hlen _) (hlen _)
    (circuitIndistinguishableAt_ofFn_toFixed
      ((P.mainUnifDist_eq_shiftLPN nSched κ).symm ▸ (P.mainLPNUnifDist_eq_shiftLPN nSched κ).symm ▸
        (P.circuitIndistinguishableAt_shiftLPN nSched κ hpShiftMono hShiftSynth _ hLPN).symm))
  exact hPair.map_circuit Fpost hFpostLe
    (fun _ h => P.postMask_len_mainUnif κ n (by simpa [PMF.map_comp, Function.comp_def] using h))
    (fun _ h => by
      dsimp only [mainLPNUnifDist] at h
      supp_cases h
      rw [P.postMaskWord_eq]
      exact P.length_encIndexSeedOutput_le κ n _)
    (fun bs hbs => hFpostEv bs (hPair.1 bs hbs)) (fun bs hbs => hFpostEv bs (hPair.2.1 bs hbs))

private theorem concrete_hop6_ideal (κ n s : ℕ) :
    let auxP : PostMaskAux := ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩
    CircuitIndistinguishableAt (P.sprgOutputWidth κ n) s (P.probFlagFalse κ n)
      ((((P.mainLPNUnifDist κ n).map fun bs =>
          List.ofFn (toFixedBitString (P.mainWidth κ n) bs)).map
        fun bs => bs ++ [true]).map (postMaskWord auxP))
      (P.idealExactDist κ n) := by
  intro auxP
  let μ6 := (P.exactSeedLaw κ n).bind fun ⟨idx, σ, s, e⟩ =>
    (PMF.uniformOfFintype (BitString (P.outLen κ n))).map fun r =>
      (((idx, σ, s, e), r), P.honestFlag κ n idx.bucketMap e)
  let encOut (fl : Bool) (t : (P.Index κ n × BitString (P.sampleLen κ n) ×
      (Fin (P.secDim κ n) → ZMod (P.prime κ)) × (Fin (P.sampleLen κ n) → ZMod (P.prime κ))) ×
      BitString (P.outLen κ n)) : List Bool :=
    encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
      ⟨t.1.1, Fin.snoc (t.1.1.matrix *ᵥ t.1.2.2.1 + t.1.2.2.2 +
        fun i => boolToZMod (P.prime κ) (t.1.2.1 i)) (boolToZMod (P.prime κ) fl),
        fun j => boolToZMod (P.prime κ) (t.2 j)⟩
  have hL6 : ((((P.mainLPNUnifDist κ n).map fun bs =>
      List.ofFn (toFixedBitString (P.mainWidth κ n) bs)).map fun bs => bs ++ [true]).map
      (postMaskWord auxP)) = μ6.map fun p => encOut true p.1 := by
    simp only [mainLPNUnifDist, μ6, encOut, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind (P.exactSeedLaw κ n)) (funext fun ⟨⟨A, φ⟩, σ, s, e⟩ =>
      congrArg (PMF.map · _) (funext fun r => by
        simpa only [↓reduceIte] using P.postMaskWord_eq κ n A φ
          (A *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)) r true))
  rw [hL6, show P.idealExactDist κ n = μ6.map fun p => encOut p.2 p.1 by
      simp only [idealExactDist, μ6, encOut, PMF.map_bind, PMF.map_comp, Function.comp_def]]
  have hM6 : μ6.toOuterMeasure (Prod.snd ⁻¹' {false}) = (P.probFlagFalse κ n : ℝ≥0∞) := by
    rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
      show μ6.map Prod.snd =
          (P.exactSeedLaw κ n).map fun ⟨idx, _, _, e⟩ => P.honestFlag κ n idx.bucketMap e
        by simp only [μ6, PMF.map_bind, PMF.map_comp, Function.comp_def]
           exact congrArg (PMF.bind _) (funext fun _ => PMF.map_const _ _)]
    exact P.exactSeedLaw_honestFlag_false κ n
  have hlen (f : _ → Bool) : ∀ bs ∈ (μ6.map fun p => encOut (f p) p.1).support,
      bs.length ≤ P.sprgOutputWidth κ n := fun _ h => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact P.length_encIndexSeedOutput_le κ n _
  exact SubExp.circuitIndistinguishableAt_of_closeTo (hlen fun _ => true) (hlen Prod.snd)
    (hM6 ▸ CloseTo.map_of_bad μ6 (Prod.snd ⁻¹' {false}) _ _ fun ⟨_, b⟩ _ hb => by
      cases b <;> simp_all)

private theorem postMask_real_eq (κ n : ℕ) :
    let auxP : PostMaskAux := ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩
    (((P.exactSeedLaw κ n).map fun ⟨idx, σ, s, e⟩ =>
      (toFixedBitString (P.mainWidth κ n) (P.encMainWord κ n idx.matrix idx.bucketMap
        (idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i))
        (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ)),
        P.honestFlag κ n idx.bucketMap e)).map
        fun p => List.ofFn p.1 ++ [p.2]).map (postMaskWord auxP) = P.realExactDist κ n := by
  intro auxP
  simp only [realExactDist, PMF.map_comp, Function.comp_def]
  exact congrArg (PMF.map · _) (funext fun ⟨⟨A, φ⟩, σ, s, e⟩ =>
    P.postMaskWord_eq κ n A φ (A *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i))
      (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ) (P.honestFlag κ n φ e))

private theorem concrete_hop24_post (nSched : ℕ → ℕ) (κ s : ℕ)
    {pShift pPost : ℕ → ℕ} (hpShiftMono : Monotone pShift)
    (hShiftSynth : ∀ (aux : ShiftLPNAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pShift ((encShiftLPNAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn, D.eval interpretation x =
        BitString.ofList wOut (delimit (shiftLPNWord aux (undelimit (List.ofFn x)))))
    (Fpost : Circuit signature (2 * (2 * P.mainWidth κ (nSched κ) + 2) + 1)
      (2 * P.sprgOutputWidth κ (nSched κ) + 1))
    (hFpostLe : Fpost.size ≤ pPost (P.postOverheadArg κ (nSched κ)))
    (hFpostEv : ∀ bs : List Bool, bs.length ≤ 2 * P.mainWidth κ (nSched κ) + 2 →
      Fpost.eval interpretation (toFixedBitString (2 * P.mainWidth κ (nSched κ) + 2) bs) =
        toFixedBitString (P.sprgOutputWidth κ (nSched κ))
          (postMaskWord ⟨P.outLen κ (nSched κ), 2 * P.mainWidth κ (nSched κ) + 1⟩ bs))
    {εSim δ : ℝ≥0} (hεSim : 0 < εSim)
    (hle : P.outLen κ (nSched κ) ≤ P.prg.outLen (P.sampleLen κ (nSched κ)))
    (hLPN : CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (s + pPost (P.postOverheadArg κ (nSched κ)) +
        leakageSimSize 1 (s + pPost (P.postOverheadArg κ (nSched κ))) (leakageSimRounds 1 εSim) +
        4 + pShift (P.shiftOverheadArg κ (nSched κ))) δ
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime
        (fun k => bernoulliFieldNoise (P.prime k) (lpnRate (P.secDim k (nSched k)) P.delta)
          (lpnRate_le_one _ P.delta_pos.le)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ))
    (hPRG : CircuitIndistinguishableAt (P.prg.outLen (P.sampleLen κ (nSched κ)))
      (s + pPost (P.postOverheadArg κ (nSched κ)) +
        leakageSimSize 1 (s + pPost (P.postOverheadArg κ (nSched κ))) (leakageSimRounds 1 εSim) + 8)
      δ ((PRG.Generator.mk (P.prg.eval (P.sampleLen κ (nSched κ)))).outputDist.map List.ofFn)
      (BitString.uniformList (P.prg.outLen (P.sampleLen κ (nSched κ))))) :
    CircuitIndistinguishableAt (P.sprgOutputWidth κ (nSched κ)) s
      (2 * (εSim + (δ + δ)) + P.probFlagFalse κ (nSched κ)) (P.realExactDist κ (nSched κ))
      ((((P.mainUnifDist κ (nSched κ)).map fun bs =>
          List.ofFn (toFixedBitString (P.mainWidth κ (nSched κ)) bs)).map
        fun bs => bs ++ [true]).map
        (postMaskWord ⟨P.outLen κ (nSched κ), 2 * P.mainWidth κ (nSched κ) + 1⟩)) := by
  have hH24 := P.concrete_hybrid_leakage κ (nSched κ) (s + pPost (P.postOverheadArg κ (nSched κ)))
    hεSim (P.lemma41_indistinguishable_of_synth nSched κ hpShiftMono hShiftSynth hle hLPN
      (hPRG.mono (by omega) le_rfl))
  exact Eq.mp (congrArg₂ (CircuitIndistinguishableAt (P.sprgOutputWidth κ (nSched κ)) s _)
    (P.postMask_real_eq κ (nSched κ)) (by simp only [PMF.map_comp, Function.comp_def]))
    (hH24.map_circuit (f := postMaskWord _) Fpost hFpostLe (fun _ h => by
        supp_cases h
        rw [P.postMaskWord_eq]
        exact P.length_encIndexSeedOutput_le κ (nSched κ) _)
      (fun _ h => P.postMask_len_mainUnif κ (nSched κ) (by simpa [PMF.map_comp] using h))
      (fun bs h => hFpostEv bs (hH24.1 bs h)) (fun bs h => hFpostEv bs (hH24.2.1 bs h)))

private theorem concrete_security_step (nSched : ℕ → ℕ) (κ s : ℕ)
    {pShift pPost : ℕ → ℕ} (hpShiftMono : Monotone pShift) (hpPostMono : Monotone pPost)
    (hShiftSynth : ∀ (aux : ShiftLPNAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pShift ((encShiftLPNAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn, D.eval interpretation x =
        BitString.ofList wOut (delimit (shiftLPNWord aux (undelimit (List.ofFn x)))))
    (hPostSynth : ∀ (aux : PostMaskAux) (wIn wOut : ℕ), ∃ D : Circuit signature wIn wOut,
      D.size ≤ pPost ((encPostMaskAux aux).length + wIn + wOut) ∧
      ∀ x : BitString wIn, D.eval interpretation x =
        BitString.ofList wOut (delimit (postMaskWord aux (undelimit (List.ofFn x)))))
    {εSim δ : ℝ≥0} (hεSim : 0 < εSim)
    (hle : P.outLen κ (nSched κ) ≤ P.prg.outLen (P.sampleLen κ (nSched κ)))
    (hLPN : CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (s + pPost (P.postOverheadArg κ (nSched κ)) +
        leakageSimSize 1 (s + pPost (P.postOverheadArg κ (nSched κ))) (leakageSimRounds 1 εSim) +
        4 + pShift (P.shiftOverheadArg κ (nSched κ))) δ
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime
        (fun k => bernoulliFieldNoise (P.prime k) (lpnRate (P.secDim k (nSched k)) P.delta)
          (lpnRate_le_one _ P.delta_pos.le)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ))
    (hPRG : CircuitIndistinguishableAt (P.prg.outLen (P.sampleLen κ (nSched κ)))
      (s + pPost (P.postOverheadArg κ (nSched κ)) +
        leakageSimSize 1 (s + pPost (P.postOverheadArg κ (nSched κ))) (leakageSimRounds 1 εSim) + 8)
      δ ((PRG.Generator.mk (P.prg.eval (P.sampleLen κ (nSched κ)))).outputDist.map List.ofFn)
      (BitString.uniformList (P.prg.outLen (P.sampleLen κ (nSched κ))))) :
    P.toSPRGScheme.IsPseudorandom κ (nSched κ) (P.sprgOutputWidth κ (nSched κ)) s
      (2 * P.seedTVErr κ (nSched κ) + 2 * P.probFlagFalse κ (nSched κ) + 2 * εSim + 5 * δ) := by
  let n := nSched κ
  let auxP : PostMaskAux := ⟨P.outLen κ n, 2 * P.mainWidth κ n + 1⟩
  obtain ⟨Fpost, hFpostSz, hFpostEv⟩ :=
    hPostSynth auxP (2 * (2 * P.mainWidth κ n + 2) + 1) (2 * P.sprgOutputWidth κ n + 1)
  have hFpostLe : Fpost.size ≤ pPost (P.postOverheadArg κ n) :=
    hFpostSz.trans (hpPostMono (P.length_postMaskAux_le κ n))
  have hFpost_eq (bs : List Bool) (hbs : bs.length ≤ 2 * P.mainWidth κ n + 2) :
      Fpost.eval interpretation (toFixedBitString (2 * P.mainWidth κ n + 2) bs) =
        toFixedBitString (P.sprgOutputWidth κ n) (postMaskWord auxP bs) :=
    (hFpostEv _).trans (congrArg (BitString.ofList _)
      (congrArg delimit (congrArg (postMaskWord auxP) (undelimit_ofFn_toFixedBitString hbs))))
  have hHop24 := P.concrete_hop24_post nSched κ s hpShiftMono hShiftSynth Fpost hFpostLe
    hFpost_eq hεSim hle hLPN hPRG
  have hHop5 := P.concrete_hop5_post nSched κ s hpShiftMono hShiftSynth Fpost hFpostLe hFpost_eq
    (hLPN.mono (by omega) le_rfl)
  have hHop6 := P.concrete_hop6_ideal κ n s
  have hHop1 := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := s)
    (fun _ hbs => ((PMF.mem_support_map_iff _ _ _).mp hbs).elim fun x ⟨_, hx⟩ =>
      hx ▸ P.length_encIndexSeedOutput_le κ n x)
    hHop24.1 (P.closeTo_realDist_realExactDist κ n)
  have hHop7 := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := s) hHop6.2.1
    (fun bs hbs => by
      dsimp only [SPRGScheme.idealDist] at hbs
      supp_cases hbs
      exact P.length_encIndexSeedOutput_le κ n _)
    (P.closeTo_idealDist_idealExactDist κ n).symm
  exact ((((hHop1.trans hHop24).trans hHop5).trans hHop6).trans hHop7).mono le_rfl (by
    rw [← NNReal.coe_le_coe]
    cast_linarith)

/-! ### 4. Main Sub-Exponential `sPRG` Security Theorems (JLS21 Theorem 4.1) -/

private theorem overheadArgs_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.shiftOverheadArg κ (n κ)) ∧
      PolynomiallyBounded (fun κ => P.postOverheadArg κ (n κ)) := by
  have := P.primeSize_polyBound
  have := P.sampleLen_polyBound hn
  have := P.secDim_polyBound hn
  have := P.outLen_polyBound hn
  have := P.mainWidth_polyBound hn
  have := P.sprgOutputWidth_polyBound hn
  have := PrimeLWE.polynomiallyBounded_encMatrixMaxLen (P.sampleLen_polyBound hn)
    (show PolynomiallyBounded fun κ => P.secDim κ (n κ) + 1 by fun_prop) P.primeSize_polyBound
  have := PolynomiallyBounded.mono_of_le (P.numBuckets_polyBound hn) fun κ =>
    Nat.size_le.mpr Nat.lt_two_pow_self
  constructor
  · unfold shiftOverheadArg encFinNatVecMaxLen
    fun_prop
  · unfold postOverheadArg
    fun_prop

private theorem lpn_width_adapt (nSched : ℕ → ℕ) (κ w s : ℕ) (hs : 2 ≤ s) {err : ℝ≥0}
    (h : CircuitIndistinguishableAt w s err
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ)) :
    CircuitIndistinguishableAt
      (PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1) (P.prime κ))
      (s - 2) err
      (PrimeLWE.realEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime (fun k => P.lpnNoise k (nSched k)) κ)
      (PrimeLWE.uniformEnsemble (fun k => P.secDim k (nSched k))
        (fun k => P.sampleLen k (nSched k)) P.prime κ) := by
  have hsup (μ : PMF (Matrix (Fin (P.sampleLen κ (nSched κ)))
      (Fin (P.secDim κ (nSched κ) + 1)) (ZMod (P.prime κ)))) :
      ∀ bs ∈ (μ.map (PrimeLWE.encMatrix _ _ _)).support,
        bs.length ≤ PrimeLWE.encMatrixMaxLen (P.sampleLen κ (nSched κ)) (P.secDim κ (nSched κ) + 1)
          (P.prime κ) := fun bs hbs => by
    obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact PrimeLWE.length_encMatrix_le M
  exact (h.mono (by omega) le_rfl).switch_width (hsup _) (hsup _)

private theorem subexp_size_budget_le {m k r A Csim pPostV pShiftV : ℕ} {εSim : ℝ≥0}
    (hεSim : 0 < εSim) (hCsim : Real.log 2 / (εSim : ℝ) ^ 2 + 4 < (Csim : ℝ))
    (hA2 : 4 * (Csim + 3) ≤ 2 ^ A) (hmk : m ≤ k) (hkr : k + A ≤ r)
    (hOver : pPostV + pShiftV + 1500 ≤ 2 ^ k) :
    (2 ^ m + pPostV) + leakageSimSize 1 (2 ^ m + pPostV) (leakageSimRounds 1 εSim) + 4 +
      pShiftV + 4 ≤ 2 ^ r := by
  let s1 : ℕ := 2 ^ m + pPostV
  have hsimSz : leakageSimSize 1 s1 (leakageSimRounds 1 εSim) ≤ Csim * (s1 + 475) + 972 := by
    rw [← Nat.cast_le (α := ℝ)]
    cast_nlinarith [leakageSimSize_one_rounds_le s1 hεSim, show (0 : ℝ) ≤ s1 + 475 by positivity]
  have h2m : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hmk
  have hs1 : s1 + 475 ≤ 2 * 2 ^ k := by omega
  calc s1 + leakageSimSize 1 s1 (leakageSimRounds 1 εSim) + 4 + pShiftV + 4
      ≤ s1 + (Csim * (s1 + 475) + 972) + 4 + pShiftV + 4 := by omega
    _ ≤ 4 * (Csim + 3) * 2 ^ k := by nlinarith
    _ ≤ 2 ^ A * 2 ^ k := Nat.mul_le_mul_right _ hA2
    _ = 2 ^ (k + A) := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hkr

private theorem isSubExpPseudorandomAt_of_exp {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    {wLPN : ℕ → ℕ} {dLPN dPRG : ℕ} (hdLPN : 0 < dLPN)
    (hLPN_sec : ∀ᶠ κ in atTop, ∀ m, m ^ dLPN ≤ κ →
      CircuitIndistinguishableAt (wLPN κ) (2 ^ m) ((2 ^ m)⁻¹)
        (PrimeLWE.realEnsemble (fun k => P.secDim k (n k))
          (fun k => P.sampleLen k (n k)) P.prime (fun k => P.lpnNoise k (n k)) κ)
        (PrimeLWE.uniformEnsemble (fun k => P.secDim k (n k))
          (fun k => P.sampleLen k (n k)) P.prime κ))
    (hPRG_sec : ∀ᶠ x in atTop, ∀ m, m ^ dPRG ≤ x →
      CircuitIndistinguishableAt (P.prg.outLen x) (2 ^ m) ((2 ^ m)⁻¹)
        ((PRG.Generator.mk (P.prg.eval x)).outputDist.map List.ofFn)
        (BitString.uniformList (P.prg.outLen x)))
    {γ : ℝ≥0} (hγ : 0 < γ) :
    ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ (max dLPN dPRG + 1) ≤ κ →
      P.toSPRGScheme.IsPseudorandom κ (n κ) (P.sprgOutputWidth κ (n κ)) (2 ^ m) γ := by
  obtain ⟨pShift, hpShiftPoly, hpShiftMono, hShiftSynth⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux computableInPolyTime_shiftLPNFramed
  obtain ⟨pPost, hpPostPoly, hpPostMono, hPostSynth⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux computableInPolyTime_postMaskFramed
  let εSim : ℝ≥0 := γ / 8
  have hεSim : 0 < εSim := div_pos hγ (by norm_num)
  obtain ⟨Csim, hCsim⟩ := exists_nat_gt (Real.log 2 / (εSim : ℝ) ^ 2 + 4)
  set d0 : ℕ := max dLPN dPRG
  have hd0 : 0 < d0 := lt_of_lt_of_le hdLPN (le_max_left _ _)
  obtain ⟨A, hA⟩ := exists_nat_gt (4 * (Csim + 3))
  have hA2 : 4 * (Csim + 3) ≤ 2 ^ A :=
    (Nat.le_of_lt (by exact_mod_cast hA)).trans Nat.lt_two_pow_self.le
  have hPolyOver : PolynomiallyBounded (fun κ =>
      pPost (P.postOverheadArg κ (n κ)) + pShift (P.shiftOverheadArg κ (n κ)) + 1500) :=
    ((hpPostPoly.comp (P.overheadArgs_polyBound hn).2).add
      (hpShiftPoly.comp (P.overheadArgs_polyBound hn).1)).add (PolynomiallyBounded.const 1500)
  have htendSamp : Tendsto (fun κ => P.sampleLen κ (n κ)) atTop atTop :=
    tendsto_atTop_mono (fun κ => (Nat.le_add_right κ 2).trans (P.add_two_le_sampleLen κ (n κ)))
      tendsto_id
  obtain ⟨K, hK⟩ := exists_nat_gt (16 / (γ : ℝ))
  have hInv : ∀ᶠ κ in atTop, ((2 : ℝ≥0) ^ Nat.nthRoot d0 κ)⁻¹ ≤ γ / 16 :=
    (Nat.eventually_mul_pow_le_two_pow_nthRoot hd0 K 0).mono fun κ hκ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_ofNat, NNReal.coe_ofNat, inv_le_iff_one_le_mul₀ (by positivity)]
      have hK2 : K ≤ 2 ^ Nat.nthRoot d0 κ := by simpa using hκ
      cast_nlinarith [hK2, (div_lt_iff₀ (NNReal.coe_pos.mpr hγ)).mp hK, NNReal.coe_nonneg γ]
  obtain ⟨C_o, k_o, hOverCk⟩ := polynomiallyBounded_iff_le.mp hPolyOver
  filter_upwards [hLPN_sec, htendSamp.eventually hPRG_sec, P.eventually_outLen_le_prgOutLen,
    P.eventually_seedTVErr_le hn (ε := γ / 16) (div_pos hγ (by norm_num)),
    P.eventually_probFlagFalse_le hn (ε := γ / 16) (div_pos hγ (by norm_num)), hInv,
    Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d0) C_o k_o,
    Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d0 1 A, eventually_ge_atTop 1]
    with κ hLPNκ hPRGκ hOutLeκ hTVκ hFlagκ hInvκ hOverκ hShiftExpκ hκ1 m hm
  set k := Nat.nthRoot (d0 + 1) κ
  set r := Nat.nthRoot d0 κ
  have hr1 : 1 ≤ r := (Nat.le_nthRoot_iff hd0.ne').2 (by simpa only [one_pow] using hκ1)
  have hkr : k + A ≤ r := (Nat.le_nthRoot_iff hd0.ne').2
    (by simpa only [one_mul] using hShiftExpκ k (Nat.pow_nthRoot_le (Or.inl (Nat.succ_pos d0).ne')))
  have hLPN_w := P.lpn_width_adapt n κ (wLPN κ) (2 ^ r) (Nat.le_self_pow (by omega) 2)
    (hLPNκ r ((Nat.pow_le_pow_right hr1 (le_max_left _ _)).trans
      (Nat.pow_nthRoot_le (Or.inl hd0.ne'))))
  have hPRG_raw := hPRGκ r (((Nat.pow_le_pow_right hr1 (le_max_right _ _)).trans
    (Nat.pow_nthRoot_le (Or.inl hd0.ne'))).trans
      ((Nat.le_add_right κ 2).trans (P.add_two_le_sampleLen κ (n κ))))
  have hsz_big := subexp_size_budget_le hεSim hCsim hA2
    ((Nat.le_nthRoot_iff (Nat.succ_pos d0).ne').2 hm) hkr ((hOverCk κ).trans hOverκ)
  have hstep := P.concrete_security_step n κ (2 ^ m) hpShiftMono hpPostMono hShiftSynth hPostSynth
    hεSim (hOutLeκ (n κ)) (hLPN_w.mono (by omega) le_rfl) (hPRG_raw.mono (by omega) le_rfl)
  refine hstep.mono le_rfl ?_
  have hsum : 2 * P.seedTVErr κ (n κ) + 2 * P.probFlagFalse κ (n κ) + 2 * εSim +
      5 * ((2 : ℝ≥0) ^ r)⁻¹ ≤ 2 * (γ / 16) + 2 * (γ / 16) + 2 * (γ / 8) + 5 * (γ / 16) := by
    gcongr
  refine hsum.trans ?_
  rw [← NNReal.coe_le_coe]
  cast_linarith [NNReal.coe_pos.mpr hγ]

/-- **JLS21 Section 4 per-schedule Theorem 4.1 from registered `SubExpFieldLPN` + `SubExpNC0PRG`**:
for any polynomially bounded schedule `n` (including constant `n = 0` or `n = 1`) and every
constant `γ > 0`, `P.toSPRGScheme` achieves sub-exponential pseudorandomness along `n`. -/
theorem isSubExpPseudorandomAt_of_subExpFieldLPN {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hLPN : SubExpFieldLPN P.prime (fun κ => P.secDim κ (n κ)) (fun κ => P.sampleLen κ (n κ))
      P.delta)
    (hPRG : PRG.SubExpNC0PRG P.prg) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
      P.toSPRGScheme.IsPseudorandom κ (n κ) (P.sprgOutputWidth κ (n κ)) (2 ^ m) γ := by
  obtain ⟨-, -, wLPN, -, dLPN, hdLPN, -, -, hLPN_sec⟩ := hLPN.toWithRate
  obtain ⟨dPRG, -, -, -, hPRG_sec⟩ := hPRG.subExpCircuitIndistinguishable_eval
  exact ⟨max dLPN dPRG + 1, Nat.succ_pos _,
    P.isSubExpPseudorandomAt_of_exp hn hdLPN hLPN_sec hPRG_sec hγ⟩

/-- **JLS21 Section 4 uniform Theorem 4.1 (`SPRGScheme.IsSubExpPseudorandomWithError`)**:
assuming uniform-exponent sub-exponential sparse LPN over `ZMod (P.prime κ)` across all
polynomially bounded seed-length schedules `n` and `PRG.SubExpNC0PRG P.prg`, there exists a single
exponent `d` such that for every constant `γ > 0`, `P.toSPRGScheme` satisfies
`SPRGScheme.IsSubExpPseudorandomWithError d (fun _ => γ)`. -/
theorem isSubExpPseudorandomWithError_const
    {dLPN : ℕ}
    (hLPN : ∀ n : ℕ → ℕ, PolynomiallyBounded n →
      ∃ wLPN : ℕ → ℕ,
        SubExpCircuitIndistinguishableWithExp dLPN wLPN
          (PrimeLWE.realEnsemble (fun κ => P.secDim κ (n κ))
            (fun κ => P.sampleLen κ (n κ)) P.prime
            (fun κ => bernoulliFieldNoise (P.prime κ) (lpnRate (P.secDim κ (n κ)) P.delta)
              (lpnRate_le_one _ P.delta_pos.le)))
          (PrimeLWE.uniformEnsemble (fun κ => P.secDim κ (n κ))
            (fun κ => P.sampleLen κ (n κ)) P.prime))
    (hPRG : PRG.SubExpNC0PRG P.prg) :
    ∃ d : ℕ, ∀ {γ : ℝ≥0}, 0 < γ →
      P.toSPRGScheme.IsSubExpPseudorandomWithError d (fun _ => γ) := by
  obtain ⟨_, hdLPN, -, -, -⟩ := hLPN (fun _ => 0) (PolynomiallyBounded.const 0)
  obtain ⟨dPRG, -, -, -, hPRG_sec⟩ := hPRG.subExpCircuitIndistinguishable_eval
  refine ⟨max dLPN dPRG + 1, fun {γ} hγ => ⟨Nat.succ_pos _, fun n hn => ?_⟩⟩
  obtain ⟨wLPN, -, -, -, hLPN_sec⟩ := hLPN n hn
  exact ⟨fun κ => P.sprgOutputWidth κ (n κ), P.sprgOutputWidth_polyBound hn,
    P.isSubExpPseudorandomAt_of_exp hn hdLPN hLPN_sec hPRG_sec hγ⟩

end JLS21SPRGParams

/-! ### 5. Concrete small-parameter boundary witnesses -/

/-- Concrete boundary witness: dyadic LPN noise numerator `⌊4 ^ (-1/2) * 2 ^ 4⌋₊ = 8`. -/
example : lpnNoiseNum 1 2 4 4 = 8 := by decide

/-- Concrete boundary witness: `jlsBucketParams 3 4 8 1` satisfies all Claim 4.4 capacity bounds. -/
example :
    4 * (jlsBucketParams 3 4 8 1).outLen ≤
      (jlsBucketParams 3 4 8 1).numBuckets * (jlsBucketParams 3 4 8 1).capacity ∧
    2 * (jlsBucketParams 3 4 8 1).rankCap ≤ (jlsBucketParams 3 4 8 1).capacity :=
  ⟨jlsBucketParams_four_mul_outLen_le 3 4 8 1 le_rfl,
   jlsBucketParams_two_mul_rankCap_le 3 4 8 1⟩

/-- Concrete rank-1 bucket factorization witness over `ZMod 5` at `m = 2, B = 2, s = 2, t = 1`. -/
example :
    let φ : Fin 2 → Fin 2 := id
    let act : Fin 2 → Bool := fun j => decide (j = 0)
    let corr : Fin 2 → ZMod 5 := fun j => if j = 0 then 3 else 0
    (factorU (R := ZMod 5) 1 φ (canonicalSlot (s := 2) φ) act (φ 0) *
      factorV 1 φ (canonicalSlot (s := 2) φ) act corr (φ 0))
      (canonicalSlot (s := 2) φ 0).1 (canonicalSlot (s := 2) φ 0).2 = 3 := by
  intro φ act corr
  simpa [corr] using factorU_mul_factorV_entry_eq (R := ZMod 5) (t := 1) (s := 2) φ act corr 0
    (fun i => by
      revert i
      decide)
    (fun k _ hk => by
      fin_cases k <;> simp_all [act, corr]) (by decide)

/-- Concrete `O(log m)`-depth `bucketFlagCircuit` witness on `m = 2, B = 2, s = 2, t = 1, T = 1`. -/
example :
    let bp : BucketParams := ⟨2, 2, 2, 1, 1⟩
    let φ : Fin 2 → Fin 2 := id
    let act : BitString 2 := fun j => decide (j = 0)
    (bucketFlagCircuit bp φ).eval interpretation act 0 = true := by
  intro bp φ act
  rw [eval_bucketFlagCircuit]
  decide

/-- Concrete `evalG3Terms` / `evalG3_honest_eq` witness over `ZMod 5` at `n = 2, ℓ = 1`,
`bp = ⟨2, 2, 2, 1, 1⟩`, zero matrix `A = 0`, `φ = id`, zero secret/noise `s = 0, e = 0`. -/
example (G : PRG.NC0PRGFamily) (σ : BitString 2) :
    let bp : BucketParams := ⟨2, 2, 2, 1, 1⟩
    let A : Matrix (Fin 2) (Fin 1) (ZMod 5) := 0
    let φ : Fin 2 → Fin 2 := id
    let b : Fin 2 → ZMod 5 := fun i => boolToZMod 5 (σ i)
    (evalG3Terms G 5 2 1 bp (matrixToNatRows A) (finVecToNatList φ)).length = 2 ∧
      evalG3 G bp A φ (Fin.snoc b 1)
        (privPack (tensorPow (halfDeg G.zDegree) (sBar (0 : Fin 1 → ZMod 5)))
          (fun _ => 0) (fun _ => 0)) 0 =
        boolToZMod 5 (truncEval G 2 2 σ 0) := by
  intro bp A φ b
  have hbad : badOutputs (fun k : Fin bp.outLen => depVars G 2 k.val) (0 : Fin 2 → ZMod 5) = ∅ := by
    ext k
    simp [mem_badOutputs]
  have hflag : bucketFlag bp φ ∅ = true := by decide
  refine ⟨by simp [bp], ?_⟩
  have h := evalG3_honest_eq G (p := 5) bp A φ σ 0 0 0
  have hU : factorU (R := ZMod 5) bp.rankCap φ (canonicalSlot (s := bp.matDim) φ)
      (fun _ => false) = fun _ => 0 := by
    ext i k a
    simp [factorU]
  have hV : ∀ corr : Fin bp.outLen → ZMod 5,
      factorV (R := ZMod 5) bp.rankCap φ (canonicalSlot (s := bp.matDim) φ)
        (fun _ => false) corr = fun _ => 0 := fun corr => by
    ext i a l
    simp [factorV]
  simpa [hbad, hflag, hU, hV, b, bp] using h

end Cslib.Crypto.Obfuscation.SPRG
