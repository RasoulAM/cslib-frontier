/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Universal
public import CslibFrontier.Crypto.Computational.GGM.UniformCircuit
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Slowdown
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Append
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Per-level circuits and fixed-point schedule for the `CompactPKFE` evaluation tree

Instantiates the fixed-point schedule of `FEToIO.Slowdown` with `GGM.doublingCirc`'s
polynomial gate bound and constructs the per-level multi-output De Morgan circuits (`leafCircuit`,
`nodeCircuit`) used in the depth-`n` binary `CompactPKFE` evaluation tree (`FEToIO.Tree`).

This is an intermediate construction module toward indistinguishability obfuscation from
sublinear-encryption-time `CompactPKFE` and an `NC⁰` PRG family (following Ananth-Jain,
Bitansky-Vaikuntanathan, and Jain-Lin-Sahai); tree assembly, correctness, and PPT efficiency live
in `FEToIO.Tree`, and security is proved in downstream hybrid modules.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.treeSizeMax`, `treeEncTimeMax`, `treeCtLen`: level-independent
  fixed-point tree schedule instantiated for `(hEnc, G)`.
* `Cslib.Crypto.Obfuscation.FEToIO.NodePlaintext`, `packNodePlaintext`, `encodeNodePlaintext`,
  `normalPlaintext`, `trapdoorPlaintext`: structured FE node plaintext layout.
* `Cslib.Crypto.Obfuscation.FEToIO.leafCircuit`, `leafMultiCircuit`, `prfNumQueries`, `prfDepth`,
  `otpDepth`, `prfExpandBits`, `prfChildSeed`, `prfChildCoins`, `otpMaskBits`, `childPlaintext`,
  `normalNodeOut`, `trapdoorNodeOut`, `nodeCircuit`, `nodeMultiCircuit`, `NodeCircInput`,
  `encNodeCircInput`: leaf and internal-node multi-output De Morgan circuits.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.feEncRunCoins_mem_support_tree`,
  `eval_feEncRunCoins_eq_enc_tree`, `length_enc_le_treeEncTimeMax`,
  `computableInPolyTime_treeSizeMax`, `computableInPolyTime_treeEncTimeMax`: instantiated tree
  schedule and uniform-coin encryption law.
* `Cslib.Crypto.Obfuscation.FEToIO.eval_leafCircuit`, `size_leafCircuit_le`,
  `computableInPolyTime_code_leafCircuit`, `eval_nodeCircuit_normal`, `eval_nodeCircuit_trapdoor`,
  `eval_nodeCircuit_normal_eq_trapdoor`, `size_nodeCircuit_le`,
  `computableInPolyTime_code_nodeCircuit`: exact evaluation, uniform fixed-point size bounds,
  trapdoor agreement, and uniform polynomial-time code generation.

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
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean`
  (Samuel Schlesinger, Karn Seth).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.GGM
open Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ### Fixed-point schedule instantiated for `G` -/

private structure PRGSizeParam (G : PRG.NC0PRGFamily) where
  cG : ℕ
  dG : ℕ
  hG : ∀ κ₂, (doublingCirc G κ₂).size ≤ cG * (κ₂ + 1) ^ dG

private theorem exists_prgSizeParam (G : PRG.NC0PRGFamily) : Nonempty (PRGSizeParam G) := by
  obtain ⟨pG, hpG, _, hszG⟩ := exists_poly_size_doublingCirc G
  obtain ⟨cG, dG, hcdG⟩ := polynomiallyBounded_iff_le.mp hpG
  exact ⟨⟨cG, dG, fun κ₂ => (hszG κ₂).trans (hcdG κ₂)⟩⟩

/-- Uniform level-independent fixed-point circuit gate-count bound for the evaluation tree. -/
noncomputable def treeSizeMax {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) : ℕ :=
  let g := Classical.choice (exists_prgSizeParam G)
  treeSizeMaxFor hEnc g.cG g.dG κ₂ n S_C

/-- Uniform level-independent encryption step bound `T` matching `HasSublinearEncTime`. -/
noncomputable def treeEncTimeMax {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) : ℕ :=
  let g := Classical.choice (exists_prgSizeParam G)
  treeEncTimeMaxFor hEnc g.cG g.dG κ₂ n S_C

/-- Uniform framed ciphertext bit length `2 * treeEncTimeMax + 1` per child ciphertext. -/
@[expose] noncomputable def treeCtLen {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) : ℕ :=
  2 * treeEncTimeMax hEnc G κ₂ n S_C + 1

/-- Any `treeEncTimeMax`-bit coin string yields a supported ciphertext of `E.enc` at `treeSizeMax`.
-/
theorem feEncRunCoins_mem_support_tree {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (msg : List Bool)
    (hmsg : msg.length = nodeMsgLen κ₂ n S_C) {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support)
    (coins : BitString (treeEncTimeMax hEnc G κ₂ n S_C)) :
    feEncRunCoins hEnc (List.ofFn coins) (encFEEncInput ⟨κ₂, kp.mpk, msg⟩) ∈
      (ProbComp.eval (E.enc κ₂ kp.mpk msg)).support :=
  feEncRunCoins_mem_support hEnc _ _ κ₂ n S_C msg hmsg hkp coins

/-- **Uniform-coin distributional law at `(treeSizeMax, treeEncTimeMax)`**: pushing uniform
`treeEncTimeMax`-bit coins through `feEncRunCoins` reproduces `ProbComp.eval (E.enc κ₂ kp.mpk msg)`
identically. -/
theorem eval_feEncRunCoins_eq_enc_tree {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (msg : List Bool)
    (hmsg : msg.length = nodeMsgLen κ₂ n S_C) {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support) :
    (BitString.uniformList (treeEncTimeMax hEnc G κ₂ n S_C)).map
        (fun coins => feEncRunCoins hEnc coins (encFEEncInput ⟨κ₂, kp.mpk, msg⟩)) =
      ProbComp.eval (E.enc κ₂ kp.mpk msg) :=
  eval_feEncRunCoins_eq_enc hEnc _ _ κ₂ n S_C msg hmsg hkp

/-- Every honest `E.enc` ciphertext at `treeSizeMax` has bit length at most `treeEncTimeMax`. -/
theorem length_enc_le_treeEncTimeMax {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (msg : List Bool)
    (hmsg : msg.length = nodeMsgLen κ₂ n S_C) {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (E.enc κ₂ kp.mpk msg)).support) :
    ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C :=
  length_enc_le_treeEncTimeMaxFor hEnc _ _ κ₂ n S_C msg hmsg hkp hct

/-- Uniform polynomial-time computation of `treeSizeMax` into `encUnary`. -/
theorem computableInPolyTime_treeSizeMax {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => treeSizeMax hEnc G p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary :=
  computableInPolyTime_treeSizeMaxFor hEnc _ _

/-- Uniform polynomial-time computation of `treeEncTimeMax` into `encUnary`. -/
theorem computableInPolyTime_treeEncTimeMax {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => treeEncTimeMax hEnc G p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary :=
  computableInPolyTime_treeEncTimeMaxFor hEnc _ _

/-! ### Plaintext layout and `leafCircuit` -/

/-- Structured plaintext encrypted at each level of the depth-`n` `CompactPKFE` evaluation tree. -/
structure NodePlaintext (κ₂ n S_C : ℕ) where
  /-- Mode bit: `false` selects normal child encryption; `true` selects the trapdoor branch. -/
  trapdoor : Bool
  /-- Input prefix bits (positions `0..i-1` active at level `i`). -/
  prefixBits : BitString n
  /-- Fixed-width padded encoding of the obfuscated circuit `C`. -/
  circCode : BitString (codeLen n S_C)
  /-- GGM PRF seed used to expand child seeds and child encryption coins in normal mode. -/
  prfSeed : BitString κ₂
  /-- GGM OTP seed used to unmask hardwired trapdoor ciphertexts in trapdoor mode. -/
  otpSeed : BitString κ₂

/-- Bit-vector encoding of `NodePlaintext` of exact width `nodeMsgLen κ₂ n S_C`. -/
@[expose] def packNodePlaintext {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) :
    BitString (nodeMsgLen κ₂ n S_C) := fun i =>
  if h0 : i.val = 0 then pt.trapdoor
  else if h1 : i.val < 1 + n then pt.prefixBits ⟨i.val - 1, by omega⟩
  else if h2 : i.val < 1 + n + codeLen n S_C then
    pt.circCode ⟨i.val - (1 + n), by omega⟩
  else if h3 : i.val < 1 + n + codeLen n S_C + κ₂ then
    pt.prfSeed ⟨i.val - (1 + n + codeLen n S_C), by omega⟩
  else
    pt.otpSeed ⟨i.val - (1 + n + codeLen n S_C + κ₂), by
      have := i.isLt
      unfold nodeMsgLen at this
      omega⟩

/-- Bit-list encoding of `NodePlaintext` of exact length `nodeMsgLen κ₂ n S_C`. -/
@[expose] def encodeNodePlaintext {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) : List Bool :=
  List.ofFn (packNodePlaintext pt)

/-- Exact length of `encodeNodePlaintext`. -/
@[simp, scoped grind =]
theorem length_encodeNodePlaintext {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) :
    (encodeNodePlaintext pt).length = nodeMsgLen κ₂ n S_C := by simp [encodeNodePlaintext]

/-- Reading `encodeNodePlaintext` back via `BitString.ofList` recovers `packNodePlaintext`. -/
@[simp, scoped grind =]
theorem ofList_encodeNodePlaintext {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) :
    BitString.ofList (nodeMsgLen κ₂ n S_C) (encodeNodePlaintext pt) = packNodePlaintext pt := by
  simp [encodeNodePlaintext]

/-- `encodeNodePlaintext pt` is the concatenation of its five fixed-width fields. -/
theorem encodeNodePlaintext_eq_append {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) :
    encodeNodePlaintext pt =
      [pt.trapdoor] ++ List.ofFn pt.prefixBits ++ List.ofFn pt.circCode ++
        List.ofFn pt.prfSeed ++ List.ofFn pt.otpSeed := by
  refine List.ext_getElem (by
    simp only [length_encodeNodePlaintext, nodeMsgLen, List.length_append, List.length_singleton,
      List.length_ofFn]) fun j hj _ => ?_
  simp only [encodeNodePlaintext, List.getElem_ofFn, packNodePlaintext, List.getElem_append,
    List.length_append, List.length_singleton, List.length_ofFn, List.getElem_singleton]
  split_ifs
  all_goals first | rfl | omega

@[local simp]
private theorem packNodePlaintext_zero {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C)
    (h : 0 < nodeMsgLen κ₂ n S_C) : packNodePlaintext pt ⟨0, h⟩ = pt.trapdoor := by
  simp [packNodePlaintext]

@[local simp]
private theorem packNodePlaintext_prf {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) (j : Fin κ₂)
    (h : 1 + n + codeLen n S_C + j.val < nodeMsgLen κ₂ n S_C) :
    packNodePlaintext pt ⟨1 + n + codeLen n S_C + j.val, h⟩ = pt.prfSeed j := by
  simp only [packNodePlaintext, show 1 + n + codeLen n S_C + j.val ≠ 0 by omega, ↓reduceDIte,
    show ¬ (1 + n + codeLen n S_C + j.val < 1 + n) by omega,
    show ¬ (1 + n + codeLen n S_C + j.val < 1 + n + codeLen n S_C) by omega,
    show 1 + n + codeLen n S_C + j.val < 1 + n + codeLen n S_C + κ₂ by omega,
    Nat.add_sub_cancel_left]

@[local simp]
private theorem packNodePlaintext_otp {κ₂ n S_C : ℕ} (pt : NodePlaintext κ₂ n S_C) (j : Fin κ₂)
    (h : 1 + n + codeLen n S_C + κ₂ + j.val < nodeMsgLen κ₂ n S_C) :
    packNodePlaintext pt ⟨1 + n + codeLen n S_C + κ₂ + j.val, h⟩ = pt.otpSeed j := by
  simp only [packNodePlaintext, show 1 + n + codeLen n S_C + κ₂ + j.val ≠ 0 by omega, ↓reduceDIte,
    show ¬ (1 + n + codeLen n S_C + κ₂ + j.val < 1 + n) by omega,
    show ¬ (1 + n + codeLen n S_C + κ₂ + j.val < 1 + n + codeLen n S_C) by omega,
    show ¬ (1 + n + codeLen n S_C + κ₂ + j.val < 1 + n + codeLen n S_C + κ₂) by omega,
    Nat.add_sub_cancel_left]

/-- Normal-mode plaintext (`trapdoor = false`, `otpSeed = 0`). -/
@[expose] def normalPlaintext {κ₂ n S_C : ℕ} (pref : BitString n)
    (code : BitString (codeLen n S_C)) (prfSeed : BitString κ₂) : NodePlaintext κ₂ n S_C :=
  ⟨false, pref, code, prfSeed, fun _ => false⟩

/-- Trapdoor-mode plaintext (`trapdoor = true`, `prfSeed = 0`). -/
@[expose] def trapdoorPlaintext {κ₂ n S_C : ℕ} (pref : BitString n)
    (code : BitString (codeLen n S_C)) (otpSeed : BitString κ₂) : NodePlaintext κ₂ n S_C :=
  ⟨true, pref, code, fun _ => false, otpSeed⟩

private def leafBranchSub (n S_C κ₂ : ℕ) (b : Bool) :
    Fin (universalInputWidth n S_C) → Fin (nodeMsgLen κ₂ n S_C) ⊕ Bool := fun i =>
  if h1 : i.val < codeLen n S_C then
    .inl ⟨1 + n + i.val, by
      unfold nodeMsgLen
      omega⟩
  else
    let j := i.val - codeLen n S_C
    if j = n - 1 then .inr b
    else .inl ⟨1 + j, by
      have := i.isLt
      dsimp only [j]
      unfold universalInputWidth codeLen nodeMsgLen at *
      omega⟩

/-- Leaf-level 2-output De Morgan circuit evaluating `C` with the final bit set to `0` and `1`. -/
noncomputable def leafCircuit (n S_C κ₂ : ℕ) : Circuit signature (nodeMsgLen κ₂ n S_C) 2 :=
  Circuit.pi fun b : Fin 2 =>
    (universalCircuit n S_C).comp (substituteCircuit (leafBranchSub n S_C κ₂ (b.val == 1)))

/-- Bundled `MultiBoolCircuit` for `leafCircuit`. -/
@[expose] noncomputable def leafMultiCircuit (n S_C κ₂ : ℕ) : MultiBoolCircuit :=
  ⟨nodeMsgLen κ₂ n S_C, 2, leafCircuit n S_C κ₂⟩

/-- Exact evaluation of `leafCircuit` on a `NodePlaintext` carrying a padded circuit `c`. -/
theorem eval_leafCircuit {n S_C κ₂ : ℕ} (hn : 1 ≤ n) (c : Circuit signature n 1) (hS : c.size ≤ S_C)
    (pt : NodePlaintext κ₂ n S_C)
    (hcode : pt.circCode = toFixedBitString (encCircuitBound n S_C) (encCircuit 1 ⟨n, c⟩))
    (b : Fin 2) :
    (leafCircuit n S_C κ₂).eval interpretation (packNodePlaintext pt) b =
      c.eval interpretation (Function.update pt.prefixBits ⟨n - 1, by omega⟩ (b.val == 1)) 0 := by
  have hwire : (substituteCircuit (leafBranchSub n S_C κ₂ (b.val == 1))).eval interpretation
      (packNodePlaintext pt) = Fin.append
        (toFixedBitString (encCircuitBound n S_C) (encCircuit 1 ⟨n, c⟩))
        (Function.update pt.prefixBits ⟨n - 1, by omega⟩ (b.val == 1)) := funext fun i => by
    rw [eval_substituteCircuit]
    simp only [substitute, leafBranchSub]
    by_cases h1 : i.val < codeLen n S_C
    · have h1' : i.val < 2 * encCircuitBound n S_C + 1 := h1
      rw [dite_eq_left h1, Sum.elim_inl, BitString.append_apply_lt _ _ _ h1']
      simp only [packNodePlaintext, show 1 + n + i.val ≠ 0 by omega, ↓reduceDIte,
        show ¬ (1 + n + i.val < 1 + n) by omega,
        show 1 + n + i.val < 1 + n + codeLen n S_C by omega, Nat.add_sub_cancel_left, hcode]
      rfl
    · have hj : i.val - codeLen n S_C < n := by
        have := i.isLt
        unfold universalInputWidth codeLen at *
        omega
      rw [dite_eq_right h1, BitString.append_apply_ge _ _ _ h1]
      by_cases hlast : i.val - codeLen n S_C = n - 1
      · rw [ite_eq_left hlast, Sum.elim_inr, id_eq,
          show (⟨i.val - (2 * encCircuitBound n S_C + 1), hj⟩ : Fin n) =
            ⟨n - 1, by omega⟩ from Fin.ext hlast, Function.update_self]
      · rw [ite_eq_right hlast, Sum.elim_inl,
          Function.update_of_ne (fun heq => hlast (congrArg Fin.val heq))]
        simp only [packNodePlaintext, show 1 + (i.val - codeLen n S_C) ≠ 0 by omega, ↓reduceDIte,
          show 1 + (i.val - codeLen n S_C) < 1 + n by omega, Nat.add_sub_cancel_left]
        rfl
  simp only [leafCircuit, Circuit.eval_pi, Circuit.eval_comp, hwire, toFixedBitString,
    eval_universalCircuit c hS]

/-- Gate-count bound for `leafCircuit`: at most `treeSizeMax`. -/
theorem size_leafCircuit_le {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) :
    (leafCircuit n S_C κ₂).size ≤ treeSizeMax hEnc G κ₂ n S_C := by
  have hleaf : (leafCircuit n S_C κ₂).size ≤ treeBaseSize hEnc n S_C := by
    simpa [leafCircuit, Circuit.size_pi, Circuit.size_comp, size_substituteCircuit] using
      (Nat.le_succ _).trans (universalCircuit_size_le_treeBaseSize hEnc n S_C)
  exact hleaf.trans ((Nat.le_add_left _ _).trans (treeSizeMaxFor_contraction hEnc _ _ κ₂ n S_C))

open Circuit ComputableInPolyTime in
/-- Uniform polynomial-time code generation for `leafCircuit` in `(1^κ₂, 1^n, 1^S_C)`. -/
theorem computableInPolyTime_code_leafCircuit :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (leafCircuit p.1.2 p.2 p.1.1).code)
      encUnaryTriple encCode := by
  let encP := encProd (encProd encUnary encUnary) encUnary
  let encPb := encWithFinUnary encP (fun _ => 2)
  have hq0 := computableInPolyTime_withFinUnary_fst (id' (encIn := encPb))
  have hb0 := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encPb))
  have hMsgP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nodeMsgLen p.1.1 p.1.2 p.2)
      encP encUnary := by
    unfold nodeMsgLen codeLen encCircuitBound
    polytime
  have hUnivW : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => universalInputWidth p.1.2 p.2)
      encP encUnary := by
    unfold universalInputWidth encCircuitBound
    polytime
  have hWire : ComputableCircuitCode (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin 2 =>
      substituteCircuit (leafBranchSub q.1.1.2 q.1.2 q.1.1.1 (q.2.val == 1))) encPb encOp := by
    refine computableCircuitCode_of_computableInPolyTime
      (computableInPolyTime_substituteCircuit (hUnivW.comp hq0) ?_)
    simp only [toNat_outputs_substituteCircuit, leafBranchSub,
      apply_dite (Sum.elim Fin.val _), apply_ite (Sum.elim Fin.val _),
      Sum.elim_inl, Sum.elim_inr, beq_iff_eq]
    let encI := encWithFinUnary encPb (fun q => universalInputWidth q.1.1.2 q.1.2)
    have hq1 := computableInPolyTime_withFinUnary_fst (id' (encIn := encI))
    have hi1 := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encI))
    have hnb := unary_to_binary.comp
      (((snd encUnary encUnary).comp (fst _ encUnary)).comp (hq0.comp hq1))
    have hCodeP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => codeLen p.1.2 p.2)
        encP encUnary := by
      unfold codeLen encCircuitBound
      polytime
    have hcb := unary_to_binary.comp (hCodeP.comp (hq0.comp hq1))
    have hmb := unary_to_binary.comp ((hMsgP.comp hq0).comp hq1)
    have hbb := hb0.comp hq1
    polytime
  have hUniv := computableCircuitCode_universalCircuit
    (((snd encUnary encUnary).comp (fst _ encUnary)).comp hq0) ((snd _ encUnary).comp hq0)
  exact (computableCircuitCode_pi (unary_to_binary.comp hMsgP) (const 2)
    (computableCircuitCode_comp (unary_to_binary.comp (hMsgP.comp hq0)) hUniv hWire)
    ).computableInPolyTime

/-! ### Internal-level `nodeCircuit` -/

/-- Number of GGM queries `2 + 2 * T` expanded from `prfSeed` in normal mode. -/
@[expose] def prfNumQueries (T : ℕ) : ℕ := 2 + 2 * T

/-- GGM tree depth `Nat.clog 2 (prfNumQueries T + 1)` for normal-mode expansion. -/
@[expose] def prfDepth (T : ℕ) : ℕ := Nat.clog 2 (prfNumQueries T + 1)

/-- GGM tree depth `Nat.clog 2 (2 * (2 * T + 1) + 1)` for trapdoor-mode OTP masking. -/
@[expose] def otpDepth (T : ℕ) : ℕ := Nat.clog 2 (2 * (2 * T + 1) + 1)

/-- Full `(prfNumQueries T * κ₂)`-bit GGM expansion of `prfSeed`. -/
@[expose] def prfExpandBits (G : PRG.NC0PRGFamily) (κ₂ T : ℕ) (prfSeed : BitString κ₂) :
    BitString (prfNumQueries T * κ₂) :=
  (BitString.blocksEquiv (m := prfNumQueries T) (k := κ₂)).symm fun j =>
    GGM.evalBits (G.doublingGen κ₂) prfSeed (queryBits (prfDepth T) j.val)

/-- Child `b`'s next-level PRF seed projected from `prfExpandBits`. -/
@[expose] def prfChildSeed (G : PRG.NC0PRGFamily) (κ₂ T : ℕ)
    (prfSeed : BitString κ₂) (b : Bool) : BitString κ₂ := fun j =>
  prfExpandBits G κ₂ T prfSeed ⟨(if b then κ₂ else 0) + j.val, by
    have hj := j.isLt
    unfold prfNumQueries
    cases b <;> dsimp <;> nlinarith⟩

/-- Child `b`'s `T`-bit encryption coins projected from `prfExpandBits` (for `1 ≤ κ₂`). -/
@[expose] def prfChildCoins (G : PRG.NC0PRGFamily) (κ₂ T : ℕ) (hκ : 1 ≤ κ₂)
    (prfSeed : BitString κ₂) (b : Bool) : BitString T := fun j =>
  prfExpandBits G κ₂ T prfSeed ⟨2 * κ₂ + (if b then T else 0) + j.val, by
    have hj := j.isLt
    unfold prfNumQueries
    cases b <;> dsimp <;> nlinarith⟩

/-- `2 * (2 * T + 1)`-bit trapdoor OTP mask evaluated from `otpSeed` via `GGM.evalBits`. -/
@[expose] def otpMaskBits (G : PRG.NC0PRGFamily) (κ₂ T : ℕ) (hκ : 1 ≤ κ₂)
    (otpSeed : BitString κ₂) : BitString (2 * (2 * T + 1)) := fun j =>
  GGM.evalBits (G.doublingGen κ₂) otpSeed (queryBits (otpDepth T) j.val) ⟨0, hκ⟩

/-- Child `b`'s plaintext produced in normal mode at `level`. -/
@[expose] def childPlaintext {κ₂ n S_C : ℕ} (G : PRG.NC0PRGFamily) (T level : ℕ)
    (pt : NodePlaintext κ₂ n S_C) (b : Bool) : NodePlaintext κ₂ n S_C :=
  normalPlaintext (fun j : Fin n => if j.val = level then b else pt.prefixBits j) pt.circCode
    (prfChildSeed G κ₂ T pt.prfSeed b)

/-- Normal-mode output vector `Fin.append ct₀ ct₁` of width `2 * (2 * T + 1)` for `nodeCircuit`. -/
@[expose] noncomputable def normalNodeOut {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (pt : NodePlaintext κ₂ n S_C) : BitString (2 * (2 * T + 1)) :=
  let ct (b : Bool) : BitString (2 * T + 1) :=
    toFixedBitString T (feEncRunCoins hEnc
      (List.ofFn (prfChildCoins G κ₂ T hκ pt.prfSeed b))
      (encFEEncInput ⟨κ₂, mpk, encodeNodePlaintext (childPlaintext G T level pt b)⟩))
  Fin.append (ct false) (ct true) ∘ Fin.cast (by omega)

/-- Trapdoor-mode output vector `fun j => xor (otpMaskBits ... j) (maskedTrap j)`. -/
@[expose] def trapdoorNodeOut (G : PRG.NC0PRGFamily) (κ₂ T : ℕ) (hκ : 1 ≤ κ₂)
    (maskedTrap : BitString (2 * (2 * T + 1))) (otpSeed : BitString κ₂) :
    BitString (2 * (2 * T + 1)) := fun j =>
  xor (otpMaskBits G κ₂ T hκ otpSeed j) (maskedTrap j)

private def encPrefixBits (κ₂ : ℕ) (mpk : List Bool) : List Bool :=
  delimit (encUnary κ₂) ++ delimit mpk

private theorem encFEEncInput_eq_prefix_append (κ₂ : ℕ) (mpk msg : List Bool) :
    encFEEncInput ⟨κ₂, mpk, msg⟩ = encPrefixBits κ₂ mpk ++ msg := by
  simp [encFEEncInput_apply, encFEEncInputFields, Turing.MultiTapeTM.encProd_apply, encPrefixBits,
    List.append_assoc]

private def encChildBody (κ₂ n S_C level T : ℕ) (b : Bool) (m : ℕ) :
    Fin (nodeMsgLen κ₂ n S_C + prfNumQueries T * κ₂) ⊕ Bool :=
  let M := nodeMsgLen κ₂ n S_C
  let W := M + prfNumQueries T * κ₂
  if m = 0 then .inr false
  else if h1 : m < 1 + n then
    if m - 1 = level then .inr b
    else .inl ⟨m, by
      unfold nodeMsgLen
      omega⟩
  else if h2 : m < 1 + n + codeLen n S_C then
    .inl ⟨m, by
      unfold nodeMsgLen
      omega⟩
  else if m < 1 + n + codeLen n S_C + κ₂ then
    let idx := M + (if b then κ₂ else 0) + (m - (1 + n + codeLen n S_C))
    if hidx : idx < W then .inl ⟨idx, hidx⟩ else .inr false
  else .inr false

private def encChildSub (κ₂ n S_C level T : ℕ) (mpk : List Bool) (b : Bool) :
    Fin (T + ((encPrefixBits κ₂ mpk).length + nodeMsgLen κ₂ n S_C)) →
      Fin (nodeMsgLen κ₂ n S_C + prfNumQueries T * κ₂) ⊕ Bool := fun i =>
  let pre := encPrefixBits κ₂ mpk
  let W := nodeMsgLen κ₂ n S_C + prfNumQueries T * κ₂
  if i.val < T then
    let idx := nodeMsgLen κ₂ n S_C + 2 * κ₂ + (if b then T else 0) + i.val
    if hidx : idx < W then .inl ⟨idx, hidx⟩ else .inr false
  else if i.val < T + pre.length then .inr (pre.getD (i.val - T) false)
  else encChildBody κ₂ n S_C level T b (i.val - (T + pre.length))

private def muxXorFalse : Circuit signature 3 1 :=
  let notT := Circuit.oneGate Op.not fun _ : Fin 1 => (0 : Fin 3)
  let tAndO := Circuit.oneGate Op.and fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2
  let ntAndN := (Circuit.oneGate Op.and fun j : Fin 2 =>
    if j.val = 0 then (3 : Fin 4) else 1).comp ((Circuit.id signature 3).append notT)
  (Circuit.oneGate Op.or fun j : Fin 2 => if j.val = 0 then (0 : Fin 2) else 1).comp
    (tAndO.append ntAndN)

private def muxXorTrue : Circuit signature 3 1 :=
  let notO := Circuit.oneGate Op.not fun _ : Fin 1 => (2 : Fin 3)
  muxXorFalse.comp ((Circuit.wiring signature fun j : Fin 2 =>
    if j.val = 0 then (0 : Fin 3) else 1).append notO)

private def muxXor1 (mBit : Bool) : Circuit signature 3 1 :=
  if mBit then muxXorTrue else muxXorFalse

private theorem eval_muxXor1 (mBit trap norm otp : Bool) :
    (muxXor1 mBit).eval interpretation
      (fun j : Fin 3 => if j.val = 0 then trap else if j.val = 1 then norm else otp) 0 =
      if trap then xor otp mBit else norm := by
  cases mBit <;> cases trap <;> cases norm <;> cases otp <;> decide

private theorem size_muxXor1_le (mBit : Bool) : (muxXor1 mBit).size ≤ 5 := by
  cases mBit <;> decide

private def nodeCombineIdx (ctLen κ₂ j r : ℕ) : ℕ :=
  if r = 0 then 0
  else if r = 1 then if 1 + j < 1 + (2 * ctLen + 2 * ctLen * κ₂) then 1 + j else 0
  else if 1 + 2 * ctLen + j * κ₂ < 1 + (2 * ctLen + 2 * ctLen * κ₂) then
    1 + 2 * ctLen + j * κ₂
  else 0

private def nodeCombineWire (ctLen κ₂ j : ℕ) :
    Fin 3 → Fin (1 + (2 * ctLen + 2 * ctLen * κ₂)) := fun r =>
  ⟨nodeCombineIdx ctLen κ₂ j r.val, by
    unfold nodeCombineIdx
    split_ifs <;> omega⟩

private noncomputable def normalBranchCirc {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C level T : ℕ) (mpk : List Bool) :
    Circuit signature (nodeMsgLen κ₂ n S_C) (2 * (2 * T + 1)) :=
  let effLen := (encPrefixBits κ₂ mpk).length + nodeMsgLen κ₂ n S_C
  let prfSel : Circuit signature (nodeMsgLen κ₂ n S_C) κ₂ :=
    Circuit.wiring signature fun j : Fin κ₂ =>
      ⟨1 + n + codeLen n S_C + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (Nat.le_add_right _ _)⟩
  let prfExp := (ggmExpandCircuit G κ₂ (prfDepth T) (prfNumQueries T)).comp prfSel
  let child (b : Bool) :=
    (feEncCircuit hEnc T effLen).comp (substituteCircuit (encChildSub κ₂ n S_C level T mpk b))
  let castOut := Circuit.wiring signature (Fin.cast (by omega :
    2 * (2 * T + 1) = (2 * T + 1) + (2 * T + 1)))
  castOut.comp (((child false).append (child true)).comp
    ((Circuit.id signature (nodeMsgLen κ₂ n S_C)).append prfExp))

/-- Internal-level multi-output De Morgan circuit `nodeCircuit`: evaluates normal child encryption
when `trapdoor = false` and unmasks hardwired `maskedTrap` via `otpSeed` when `trapdoor = true`. -/
noncomputable def nodeCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C level T : ℕ) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * T + 1))) :
    Circuit signature (nodeMsgLen κ₂ n S_C) (2 * (2 * T + 1)) :=
  let ctLen := 2 * T + 1
  let trapSel : Circuit signature (nodeMsgLen κ₂ n S_C) 1 :=
    Circuit.wiring signature fun _ => ⟨0, by
      unfold nodeMsgLen
      omega⟩
  let otpSel : Circuit signature (nodeMsgLen κ₂ n S_C) κ₂ :=
    Circuit.wiring signature fun j : Fin κ₂ =>
      ⟨1 + n + codeLen n S_C + κ₂ + j.val, Nat.add_lt_add_left j.isLt _⟩
  let otpExp := (ggmExpandCircuit G κ₂ (otpDepth T) (2 * ctLen)).comp otpSel
  let body := trapSel.append ((normalBranchCirc hEnc G κ₂ n S_C level T mpk).append otpExp)
  let combine := Circuit.pi fun j : Fin (2 * ctLen) =>
    (muxXor1 (maskedTrap j)).comp (Circuit.wiring signature (nodeCombineWire ctLen κ₂ j.val))
  combine.comp body

/-- Bundled `MultiBoolCircuit` for `nodeCircuit`. -/
@[expose] noncomputable def nodeMultiCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C level T : ℕ) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * T + 1))) : MultiBoolCircuit :=
  ⟨nodeMsgLen κ₂ n S_C, 2 * (2 * T + 1), nodeCircuit hEnc G κ₂ n S_C level T mpk maskedTrap⟩

private theorem eval_encChildBody {κ₂ n S_C : ℕ} (G : PRG.NC0PRGFamily) (level T : ℕ)
    (pt : NodePlaintext κ₂ n S_C) (b : Bool) (m : ℕ) (hm : m < nodeMsgLen κ₂ n S_C) :
    (encChildBody κ₂ n S_C level T b m).elim
        (Fin.append (packNodePlaintext pt) (prfExpandBits G κ₂ T pt.prfSeed)) id =
      packNodePlaintext (childPlaintext G T level pt b) ⟨m, hm⟩ := by
  simp only [encChildBody, packNodePlaintext, childPlaintext, normalPlaintext]
  by_cases hm0 : m = 0
  · simp [hm0]
  · by_cases hm1 : m < 1 + n
    · by_cases hlv : m - 1 = level
      · simp [hm0, hm1, hlv]
      · simp only [hm0, hm1, hlv, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
        rw [BitString.append_apply_lt _ _ _ hm]
        simp [packNodePlaintext, hm0, hm1]
    · by_cases hm2 : m < 1 + n + codeLen n S_C
      · simp only [hm0, hm1, hm2, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
        rw [BitString.append_apply_lt _ _ _ hm]
        simp [packNodePlaintext, hm0, hm1, hm2]
      · by_cases hm3 : m < 1 + n + codeLen n S_C + κ₂
        · have hdiff : m - (1 + n + codeLen n S_C) < κ₂ := by omega
          have hlt : nodeMsgLen κ₂ n S_C + (if b then κ₂ else 0) +
              (m - (1 + n + codeLen n S_C)) < nodeMsgLen κ₂ n S_C + prfNumQueries T * κ₂ := by
            unfold prfNumQueries
            cases b <;> dsimp <;> nlinarith
          simp only [hm0, hm1, hm2, hm3, hlt, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
          rw [BitString.append_apply_ge _ _ _ (not_lt.mpr (by
            dsimp only
            omega))]
          exact congrArg (prfExpandBits G κ₂ T pt.prfSeed) (Fin.ext (by
            dsimp only
            omega))
        · simp [hm0, hm1, hm2, hm3]

private theorem eval_encChildWire {κ₂ n S_C : ℕ} (G : PRG.NC0PRGFamily) (level T : ℕ)
    (hκ : 1 ≤ κ₂) (mpk : List Bool) (pt : NodePlaintext κ₂ n S_C) (b : Bool) :
    (substituteCircuit (encChildSub κ₂ n S_C level T mpk b)).eval interpretation
      (Fin.append (packNodePlaintext pt) (prfExpandBits G κ₂ T pt.prfSeed)) =
      Fin.append (prfChildCoins G κ₂ T hκ pt.prfSeed b)
        (BitString.ofList ((encPrefixBits κ₂ mpk).length + nodeMsgLen κ₂ n S_C)
          (encFEEncInput ⟨κ₂, mpk, encodeNodePlaintext (childPlaintext G T level pt b)⟩)) := by
  funext i
  rw [eval_substituteCircuit]
  simp only [substitute, encChildSub]
  by_cases h1 : i.val < T
  · have hlt : nodeMsgLen κ₂ n S_C + 2 * κ₂ + (if b then T else 0) + i.val <
        nodeMsgLen κ₂ n S_C + prfNumQueries T * κ₂ := by
      unfold prfNumQueries
      cases b <;> dsimp <;> nlinarith
    simp only [h1, hlt, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
    rw [BitString.append_apply_lt _ _ _ h1,
      BitString.append_apply_ge _ _ _ (not_lt.mpr (by
        dsimp only
        omega))]
    exact congrArg (prfExpandBits G κ₂ T pt.prfSeed) (Fin.ext (by
      dsimp only
      omega))
  · simp only [h1, ↓reduceIte]
    rw [BitString.append_apply_ge _ _ _ h1]
    simp only [BitString.ofList, encFEEncInput_eq_prefix_append, List.getD_eq_getElem?_getD]
    by_cases h2 : i.val < T + (encPrefixBits κ₂ mpk).length
    · simp only [h2, ↓reduceIte, Sum.elim_inr, id_eq]
      rw [List.getElem?_append_left (by omega)]
    · simp only [h2, ↓reduceIte]
      have hm : i.val - (T + (encPrefixBits κ₂ mpk).length) < nodeMsgLen κ₂ n S_C := by
        have hi := i.isLt
        omega
      rw [List.getElem?_append_right (by omega), encodeNodePlaintext, List.getElem?_ofFn,
        show i.val - T - (encPrefixBits κ₂ mpk).length =
          i.val - (T + (encPrefixBits κ₂ mpk).length) by omega, dite_eq_left hm, Option.getD_some]
      exact eval_encChildBody G level T pt b _ hm

private theorem eval_normalBranchCirc {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (pt : NodePlaintext κ₂ n S_C) :
    (normalBranchCirc hEnc G κ₂ n S_C level T mpk).eval interpretation (packNodePlaintext pt) =
      normalNodeOut hEnc G T level hκ mpk pt := by
  have hlen (b : Bool) : (encFEEncInput ⟨κ₂, mpk, encodeNodePlaintext
      (childPlaintext G T level pt b)⟩).length = (encPrefixBits κ₂ mpk).length +
      nodeMsgLen κ₂ n S_C := by
    rw [encFEEncInput_eq_prefix_append, List.length_append, length_encodeNodePlaintext]
  have hprf : (ggmExpandCircuit G κ₂ (prfDepth T) (prfNumQueries T)).eval interpretation
      pt.prfSeed = prfExpandBits G κ₂ T pt.prfSeed := eval_ggmExpandCircuit _ _ _ _ _
  funext i
  simp only [normalBranchCirc, Circuit.eval_comp, Circuit.id, Circuit.eval_wiring, id_eq,
    Circuit.eval_append, Function.comp_def, packNodePlaintext_prf, hprf,
    eval_encChildWire G level T hκ mpk pt, eval_feEncCircuit,
    BitString.ofFn_ofList (hlen _), normalNodeOut]

private theorem eval_nodeCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * T + 1))) (pt : NodePlaintext κ₂ n S_C) :
    (nodeCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).eval interpretation
      (packNodePlaintext pt) =
      if pt.trapdoor then trapdoorNodeOut G κ₂ T hκ maskedTrap pt.otpSeed
      else normalNodeOut hEnc G T level hκ mpk pt := by
  have hotpSel : (fun j : Fin κ₂ => packNodePlaintext pt
      ⟨1 + n + codeLen n S_C + κ₂ + j.val, by
        unfold nodeMsgLen
        omega⟩) = pt.otpSeed :=
    funext fun j => packNodePlaintext_otp pt j _
  funext j
  simp only [nodeCircuit, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_append,
    Circuit.eval_wiring, eval_normalBranchCirc hEnc G T level hκ, Function.comp_def, hotpSel,
    eval_ggmExpandCircuit]
  let ctLen := 2 * T + 1
  have harg : (fun r : Fin 3 => Fin.append (fun _ : Fin 1 => packNodePlaintext pt
      ⟨0, by
        unfold nodeMsgLen
        omega⟩) (Fin.append (normalNodeOut hEnc G T level hκ mpk pt)
        ((BitString.blocksEquiv (m := 2 * ctLen) (k := κ₂)).symm fun idx =>
          GGM.evalBits (G.doublingGen κ₂) pt.otpSeed (queryBits (otpDepth T) idx.val)))
      (nodeCombineWire ctLen κ₂ j.val r)) = fun r : Fin 3 =>
        if r.val = 0 then pt.trapdoor
        else if r.val = 1 then normalNodeOut hEnc G T level hκ mpk pt j
        else otpMaskBits G κ₂ T hκ pt.otpSeed j := funext fun r => by
    simp only [nodeCombineWire, nodeCombineIdx]
    fin_cases r
    · rw [show (⟨if (0 : ℕ) = 0 then 0 else _, _⟩ : Fin _) = ⟨0, by omega⟩ from Fin.ext rfl,
        BitString.append_apply_lt _ _ _ (by omega : 0 < 1)]
      exact packNodePlaintext_zero pt _
    · simp only [one_ne_zero, ↓reduceIte,
        show 1 + j.val < 1 + (2 * ctLen + 2 * ctLen * κ₂) by
          have := j.isLt
          omega]
      rw [BitString.append_apply_ge _ _ _ (not_lt.mpr (by
          dsimp only
          omega)),
        BitString.append_apply_lt _ _ _ (by
          have := j.isLt
          dsimp only
          omega)]
      exact congrArg (normalNodeOut hEnc G T level hκ mpk pt) (Fin.ext (by
        dsimp only
        omega))
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        show 1 + 2 * ctLen + j.val * κ₂ < 1 + (2 * ctLen + 2 * ctLen * κ₂) by
          have := j.isLt
          dsimp only [ctLen] at *
          nlinarith]
      rw [BitString.append_apply_ge _ _ _ (not_lt.mpr (by
          dsimp only
          omega)),
        BitString.append_apply_ge _ _ _ (not_lt.mpr (by
          dsimp only
          omega)),
        show (⟨_, _⟩ : Fin (2 * ctLen * κ₂)) = finProdFinEquiv (j, ⟨0, hκ⟩) from
          Fin.ext (by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Nat.mul_comm, ctLen]
            omega)]
      exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) ⟨0, hκ⟩
  rw [harg, eval_muxXor1]
  cases pt.trapdoor <;> rfl

/-- Exact evaluation of `nodeCircuit` in normal mode (`trapdoor = false`). -/
@[simp, scoped grind =]
theorem eval_nodeCircuit_normal {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * T + 1))) (pref : BitString n)
    (code : BitString (codeLen n S_C)) (prfSeed : BitString κ₂) :
    (nodeCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).eval interpretation
      (packNodePlaintext (normalPlaintext pref code prfSeed)) =
      normalNodeOut hEnc G T level hκ mpk (normalPlaintext pref code prfSeed) := by
  simpa [normalPlaintext] using
    eval_nodeCircuit hEnc G T level hκ mpk maskedTrap (normalPlaintext pref code prfSeed)

/-- Exact evaluation of `nodeCircuit` in trapdoor mode (`trapdoor = true`). -/
@[simp, scoped grind =]
theorem eval_nodeCircuit_trapdoor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * T + 1))) (pref : BitString n)
    (code : BitString (codeLen n S_C)) (otpSeed : BitString κ₂) :
    (nodeCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).eval interpretation
      (packNodePlaintext (trapdoorPlaintext pref code otpSeed)) =
      trapdoorNodeOut G κ₂ T hκ maskedTrap otpSeed := by
  simpa [trapdoorPlaintext] using
    eval_nodeCircuit hEnc G T level hκ mpk maskedTrap (trapdoorPlaintext pref code otpSeed)

/-- Trapdoor switching agreement: masking with `normalOut ⊕ otpMaskBits` equates normal and
trapdoor `nodeMultiCircuit.evalList` outputs. -/
theorem eval_nodeCircuit_normal_eq_trapdoor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (pref₀ pref₁ : BitString n) (code₀ code₁ : BitString (codeLen n S_C))
    (prfSeed otpSeed : BitString κ₂) :
    let normPt := normalPlaintext pref₀ code₀ prfSeed
    let trapPt := trapdoorPlaintext pref₁ code₁ otpSeed
    let maskedTrap : BitString (2 * (2 * T + 1)) := fun j =>
      xor (normalNodeOut hEnc G T level hκ mpk normPt j) (otpMaskBits G κ₂ T hκ otpSeed j)
    (nodeMultiCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).evalList
        (encodeNodePlaintext normPt) =
      (nodeMultiCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).evalList
        (encodeNodePlaintext trapPt) := by
  dsimp only [MultiBoolCircuit.evalList, nodeMultiCircuit]
  rw [ofList_encodeNodePlaintext, ofList_encodeNodePlaintext,
    eval_nodeCircuit_normal hEnc G T level hκ, eval_nodeCircuit_trapdoor hEnc G T level hκ]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [trapdoorNodeOut]
  cases normalNodeOut hEnc G T level hκ mpk (normalPlaintext pref₀ code₀ prfSeed) j <;>
    cases otpMaskBits G κ₂ T hκ otpSeed j <;> rfl

/-- Uniform gate-count bound for `nodeCircuit` at `T = treeEncTimeMax`: at most `treeSizeMax`. -/
theorem size_nodeCircuit_le {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C level : ℕ) (mpk : List Bool)
    (maskedTrap : BitString (2 * (2 * treeEncTimeMax hEnc G κ₂ n S_C + 1))) :
    (nodeCircuit hEnc G κ₂ n S_C level (treeEncTimeMax hEnc G κ₂ n S_C) mpk maskedTrap).size ≤
      treeSizeMax hEnc G κ₂ n S_C := by
  let g := Classical.choice (exists_prgSizeParam G)
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  let L := Nat.log 2 (T + 2) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hlogT : T + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (T + 2)
  have hdp : prfDepth T ≤ 2 * L := (Nat.clog_le_iff_le_pow (by omega)).mpr <| by
    have h2L : 2 ^ (L + 1) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold prfNumQueries
    rw [pow_succ'] at h2L
    omega
  have hdo : otpDepth T ≤ 3 * L := (Nat.clog_le_iff_le_pow (by omega)).mpr <| by
    have h3L : 2 ^ (L + 2) ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_add] at h3L
    norm_num at h3L
    omega
  have hcomb : (Circuit.pi fun j : Fin (2 * (2 * T + 1)) =>
      (muxXor1 (maskedTrap j)).comp (Circuit.wiring signature (nodeCombineWire (2 * T + 1) κ₂
        j.val))).size ≤ 20 * (T + 2) := by
    simp only [Circuit.size_pi, Circuit.size_comp, Circuit.size_wiring, zero_add]
    exact (Finset.sum_le_sum fun _ _ => size_muxXor1_le _).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega)
  have hptm : (feEncCircuit hEnc T ((encPrefixBits κ₂ mpk).length + nodeMsgLen κ₂ n S_C)).size ≤
      treePtmCoeff hEnc * (T + 2) * L ^ 2 :=
    size_feEncCircuit_le hEnc T ((encPrefixBits κ₂ mpk).length + nodeMsgLen κ₂ n S_C)
  have hdg := g.hG κ₂
  have hprfSz : prfNumQueries T * κ₂ * (prfDepth T * (doublingCirc G κ₂).size) ≤
      4 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L ^ 2 :=
    calc prfNumQueries T * κ₂ * (prfDepth T * (doublingCirc G κ₂).size)
        ≤ (2 * (T + 2)) * κ₂ * ((2 * L) * (g.cG * (κ₂ + 1) ^ g.dG)) := by
          have : prfNumQueries T ≤ 2 * (T + 2) := by
            unfold prfNumQueries
            omega
          gcongr
      _ = 4 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L := by ring
      _ ≤ _ := by gcongr
  have hotpSz : 2 * (2 * T + 1) * κ₂ * (otpDepth T * (doublingCirc G κ₂).size) ≤
      12 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L ^ 2 :=
    calc 2 * (2 * T + 1) * κ₂ * (otpDepth T * (doublingCirc G κ₂).size)
        ≤ (4 * (T + 2)) * κ₂ * ((3 * L) * (g.cG * (κ₂ + 1) ^ g.dG)) := by
          have : 2 * (2 * T + 1) ≤ 4 * (T + 2) := by omega
          gcongr
      _ = 12 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L := by ring
      _ ≤ _ := by gcongr
  have hsz : (nodeCircuit hEnc G κ₂ n S_C level T mpk maskedTrap).size ≤
      treeNodeCoeff hEnc g.cG g.dG κ₂ * (T + 2) * L ^ 2 := by
    simp only [nodeCircuit, normalBranchCirc, Circuit.size_comp, Circuit.size_append, Circuit.id,
      Circuit.size_wiring, size_substituteCircuit, size_ggmExpandCircuit, zero_add, add_zero]
    have h40 : 20 * (T + 2) + 4 ≤ 40 * (T + 2) * L ^ 2 := by nlinarith
    have hcoeff : treeNodeCoeff hEnc g.cG g.dG κ₂ * (T + 2) * L ^ 2 =
        2 * (treePtmCoeff hEnc * (T + 2) * L ^ 2) +
        4 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L ^ 2 +
        12 * κ₂ * (g.cG * (κ₂ + 1) ^ g.dG) * (T + 2) * L ^ 2 + 40 * (T + 2) * L ^ 2 := by
      unfold treeNodeCoeff
      ring
    linarith
  exact hsz.trans ((Nat.le_add_right _ _).trans
    (treeSizeMaxFor_contraction hEnc g.cG g.dG κ₂ n S_C))

/-- Input record for uniform polynomial-time generation of `nodeCircuit`. -/
structure NodeCircInput where
  /-- Inner security parameter `κ₂` (unary). -/
  secParam : ℕ
  /-- Circuit input arity `n` (unary). -/
  arity : ℕ
  /-- Circuit size bound `S_C` (unary). -/
  circSize : ℕ
  /-- Tree level `i < n - 1` (unary). -/
  level : ℕ
  /-- Child encryption step budget `T` (unary). -/
  encTime : ℕ
  /-- Next-level master public key `mpk_{i+1}`. -/
  mpk : List Bool
  /-- Hardwired `(4 * T + 2)`-bit trapdoor mask. -/
  maskedTrap : List Bool

/-- Framed binary encoding of `NodeCircInput`. -/
enc_structure encNodeCircInput : NodeCircInput where
  secParam : encUnary, arity : encUnary, circSize : encUnary, level : encUnary,
  encTime : encUnary, mpk : encBits, maskedTrap : encBits

open ComputableInPolyTime in
private theorem computableInPolyTime_nodeCircParams :
    ComputableInPolyTime (fun q : NodeCircInput => q.secParam) encNodeCircInput encUnary ∧
    ComputableInPolyTime (fun q : NodeCircInput => q.arity) encNodeCircInput encUnary ∧
    ComputableInPolyTime (fun q : NodeCircInput => q.circSize) encNodeCircInput encUnary ∧
    ComputableInPolyTime (fun q : NodeCircInput => q.encTime) encNodeCircInput encUnary ∧
    ComputableInPolyTime (fun q : NodeCircInput => codeLen q.arity q.circSize)
      encNodeCircInput encUnary ∧
    ComputableInPolyTime (fun q : NodeCircInput => nodeMsgLen q.secParam q.arity q.circSize)
      encNodeCircInput encUnary := by
  have hk2 := encNodeCircInput_secParam_polyTime id'
  have hn := encNodeCircInput_arity_polyTime id'
  have hS := encNodeCircInput_circSize_polyTime id'
  have hT := encNodeCircInput_encTime_polyTime id'
  have hCode : ComputableInPolyTime (fun q : NodeCircInput => codeLen q.arity q.circSize)
      encNodeCircInput encUnary := by
    unfold codeLen encCircuitBound
    polytime
  have hMsg : ComputableInPolyTime (fun q : NodeCircInput =>
      nodeMsgLen q.secParam q.arity q.circSize) encNodeCircInput encUnary := by
    unfold nodeMsgLen
    polytime
  exact ⟨hk2, hn, hS, hT, hCode, hMsg⟩

open Circuit ComputableInPolyTime in
private theorem computableCircuitCode_encChildWire (b : Bool) :
    ComputableCircuitCode (fun q : NodeCircInput =>
      substituteCircuit (encChildSub q.secParam q.arity q.circSize q.level q.encTime q.mpk b))
      encNodeCircInput encOp := by
  obtain ⟨hk2, hn, _, hT, hCode, hMsg⟩ := computableInPolyTime_nodeCircParams
  have hpre : ComputableInPolyTime (fun q : NodeCircInput => encPrefixBits q.secParam q.mpk)
      encNodeCircInput encBits :=
    bitsAppend (delimit.comp (hk2.of_enc_eq fun _ => rfl))
      (delimit.comp (encNodeCircInput_mpk_polyTime id'))
  have hpreL := length_bits.comp hpre
  have hW : ComputableInPolyTime (fun q : NodeCircInput =>
      nodeMsgLen q.secParam q.arity q.circSize + prfNumQueries q.encTime * q.secParam)
      encNodeCircInput encUnary := by
    unfold prfNumQueries
    polytime
  refine computableCircuitCode_of_computableInPolyTime
    (computableInPolyTime_substituteCircuit (by polytime) ?_)
  simp only [toNat_outputs_substituteCircuit, encChildSub, encChildBody,
    apply_dite (Sum.elim Fin.val _), apply_ite (Sum.elim Fin.val _),
    Sum.elim_inl, Sum.elim_inr]
  let encI := encWithFinUnary encNodeCircInput (fun q : NodeCircInput =>
    q.encTime +
      ((encPrefixBits q.secParam q.mpk).length + nodeMsgLen q.secParam q.arity q.circSize))
  have hq := computableInPolyTime_withFinUnary_fst (id' (encIn := encI))
  have hiU := computableInPolyTime_withFinUnary_val (id' (encIn := encI))
  have hpreBit := (bitsGetD false).comp ((hpre.comp hq).prod (unary_sub' hiU (hT.comp hq)))
  have hi := unary_to_binary.comp hiU
  have hTb := unary_to_binary.comp (hT.comp hq)
  have hpreLb := unary_to_binary.comp (hpreL.comp hq)
  have hMb := unary_to_binary.comp (hMsg.comp hq)
  have hWb := unary_to_binary.comp (hW.comp hq)
  have hk2b := unary_to_binary.comp (hk2.comp hq)
  have hnb := unary_to_binary.comp (hn.comp hq)
  have hlvb := unary_to_binary.comp ((encNodeCircInput_level_polyTime id').comp hq)
  have hcb := unary_to_binary.comp (hCode.comp hq)
  polytime

open Circuit ComputableInPolyTime in
private theorem computableCircuitCode_ggmProj (G : PRG.NC0PRGFamily)
    {depthF qF offF : NodeCircInput → ℕ}
    (hDepth : ComputableInPolyTime depthF encNodeCircInput encUnary)
    (hQ : ComputableInPolyTime qF encNodeCircInput encUnary)
    (hOff : ComputableInPolyTime offF encNodeCircInput encUnary)
    (hLt : ∀ (q : NodeCircInput) (j : Fin q.secParam),
      offF q + j.val < nodeMsgLen q.secParam q.arity q.circSize) :
    ComputableCircuitCode (fun q : NodeCircInput =>
        (ggmExpandCircuit G q.secParam (depthF q) (qF q)).comp
          (wiring signature fun j : Fin q.secParam => ⟨offF q + j.val, hLt q j⟩))
      encNodeCircInput encOp := by
  obtain ⟨hk2, _, _, _, _, hMsg⟩ := computableInPolyTime_nodeCircParams
  refine computableCircuitCode_comp (unary_to_binary.comp hMsg)
    (computableCircuitCode_of_computableInPolyTime
      ((computableInPolyTime_code_ggmExpandCircuit G).comp ((hk2.prod hDepth).prod hQ))) ?_
  refine computableCircuitCode_wiring hk2 ?_
  let encJ := encWithFinUnary encNodeCircInput (fun q : NodeCircInput => q.secParam)
  have hq := computableInPolyTime_withFinUnary_fst (id' (encIn := encJ))
  have hj := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encJ))
  have hoff := unary_to_binary.comp (hOff.comp hq)
  polytime

open Circuit ComputableInPolyTime in
private theorem computableCircuitCode_normalBranchCirc {E : CompactPKFE}
    (hEnc : E.HasSublinearEncTime) (G : PRG.NC0PRGFamily) :
    ComputableCircuitCode (fun q : NodeCircInput =>
      normalBranchCirc hEnc G q.secParam q.arity q.circSize q.level q.encTime q.mpk)
      encNodeCircInput encOp := by
  obtain ⟨hk2, hn, _, hT, hCode, hMsg⟩ := computableInPolyTime_nodeCircParams
  have hMsgB := unary_to_binary.comp hMsg
  have hpreL : ComputableInPolyTime (fun q : NodeCircInput =>
      (encPrefixBits q.secParam q.mpk).length) encNodeCircInput encUnary :=
    length_bits.comp (bitsAppend (delimit.comp (hk2.of_enc_eq fun _ => rfl))
      (delimit.comp (encNodeCircInput_mpk_polyTime id')))
  have hPtm := computableCircuitCode_of_computableInPolyTime (σ := signature) (encOp := encOp)
    (c := fun q : NodeCircInput => feEncCircuit hEnc q.encTime
      ((encPrefixBits q.secParam q.mpk).length + nodeMsgLen q.secParam q.arity q.circSize))
    ((computableInPolyTime_code_feEncCircuit hEnc).comp (hT.prod (unary_add' hpreL hMsg)))
  have hPrfQ : ComputableInPolyTime (fun q : NodeCircInput => prfNumQueries q.encTime)
      encNodeCircInput encUnary := by
    unfold prfNumQueries
    polytime
  have hWInB := unary_to_binary.comp (by polytime : ComputableInPolyTime (fun q : NodeCircInput =>
      nodeMsgLen q.secParam q.arity q.circSize + prfNumQueries q.encTime * q.secParam)
      encNodeCircInput encUnary)
  have hPrfExp := computableCircuitCode_ggmProj G (depthF := fun q => prfDepth q.encTime)
    (qF := fun q => prfNumQueries q.encTime)
    (offF := fun q => 1 + q.arity + codeLen q.arity q.circSize)
    ((unary_clog_const 2).comp (by polytime)) hPrfQ (by polytime)
    (fun _ j => Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (Nat.le_add_right _ _))
  exact computableCircuitCode_comp hMsgB (computableCircuitCode_wiring (by polytime)
    (computableInPolyTime_withFinUnary_val_binary (id' (encIn :=
      encWithFinUnary encNodeCircInput (fun q => 2 * (2 * q.encTime + 1))))))
    (computableCircuitCode_comp hMsgB (computableCircuitCode_append hWInB
        (computableCircuitCode_comp hWInB hPtm (computableCircuitCode_encChildWire false))
        (computableCircuitCode_comp hWInB hPtm (computableCircuitCode_encChildWire true)))
      (computableCircuitCode_append hMsgB (computableCircuitCode_id hMsg) hPrfExp))

open Circuit ComputableInPolyTime in
/-- Uniform polynomial-time code generation for `nodeCircuit`. -/
theorem computableInPolyTime_code_nodeCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime
      (fun q : NodeCircInput =>
        (nodeCircuit hEnc G q.secParam q.arity q.circSize q.level q.encTime q.mpk
          (BitString.ofList (2 * (2 * q.encTime + 1)) q.maskedTrap)).code)
      encNodeCircInput encCode := by
  obtain ⟨hk2, hn, _, hT, hCode, hMsg⟩ := computableInPolyTime_nodeCircParams
  have hMsgB := unary_to_binary.comp hMsg
  have hOtpExp := computableCircuitCode_ggmProj G (depthF := fun q => otpDepth q.encTime)
    (qF := fun q => 2 * (2 * q.encTime + 1))
    (offF := fun q => 1 + q.arity + codeLen q.arity q.circSize + q.secParam)
    ((unary_clog_const 2).comp (by polytime)) (by polytime) (by polytime)
    (fun _ j => Nat.add_lt_add_left j.isLt _)
  have hBody := computableCircuitCode_append hMsgB
    (computableCircuitCode_wiring (sel := fun q : NodeCircInput =>
      fun _ : Fin 1 => (⟨0, by
        unfold nodeMsgLen
        omega⟩ : Fin (nodeMsgLen q.secParam q.arity q.circSize))) (.const 1) (.const 0))
    (computableCircuitCode_append hMsgB (computableCircuitCode_normalBranchCirc hEnc G) hOtpExp)
  let encJ := encWithFinUnary encNodeCircInput (fun q => 2 * (2 * q.encTime + 1))
  have hqJ := computableInPolyTime_withFinUnary_fst (id' (encIn := encJ))
  have hjU := computableInPolyTime_withFinUnary_val (id' (encIn := encJ))
  have hMux : ComputableCircuitCode (fun p : Σ q : NodeCircInput, Fin (2 * (2 * q.encTime + 1)) =>
      muxXor1 (BitString.ofList (2 * (2 * p.1.encTime + 1)) p.1.maskedTrap p.2)) encJ encOp :=
    computableCircuitCode_of_computableInPolyTime <|
      ((((bitsGetD false).comp (((encNodeCircInput_maskedTrap_polyTime id').comp hqJ).prod hjU)).ite
        (const (encOut := encCode) muxXorTrue.code)
        (const (encOut := encCode) muxXorFalse.code))).of_enc_eq fun p => by
        simp only [BitString.ofList, Function.comp_apply, muxXor1]
        split_ifs with h <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hWire : ComputableCircuitCode
      (fun p : Σ q : NodeCircInput, Fin (2 * (2 * q.encTime + 1)) =>
        wiring signature (nodeCombineWire (2 * p.1.encTime + 1) p.1.secParam p.2.val))
      encJ encOp := by
    refine computableCircuitCode_wiring (.const 3) ?_
    unfold nodeCombineWire nodeCombineIdx
    let encR := encWithFinUnary encJ (fun _ => 3)
    have hqR := computableInPolyTime_withFinUnary_fst (id' (encIn := encR))
    have hrR := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encR))
    have hTb := unary_to_binary.comp (hT.comp (hqJ.comp hqR))
    have hk2b := unary_to_binary.comp (hk2.comp (hqJ.comp hqR))
    have hjb := unary_to_binary.comp (hjU.comp hqR)
    polytime
  have hBodyW : ComputableInPolyTime (fun q : NodeCircInput =>
      1 + (2 * (2 * q.encTime + 1) + 2 * (2 * q.encTime + 1) * q.secParam))
      encNodeCircInput encUnary := by polytime
  exact (computableCircuitCode_comp hMsgB
    (computableCircuitCode_pi (unary_to_binary.comp hBodyW) (by polytime)
      (computableCircuitCode_comp (unary_to_binary.comp (hBodyW.comp hqJ)) hMux hWire))
    hBody).computableInPolyTime

end Cslib.Crypto.Obfuscation.FEToIO
