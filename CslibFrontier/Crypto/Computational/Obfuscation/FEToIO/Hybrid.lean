/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Wrappers
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.Subexponential
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Recursive 8-hop hybrid proof and complexity leveraging for `FEToIO`

Proves concrete and asymptotic sub-exponential indistinguishability obfuscation security for the
depth-`n` binary `CompactPKFE` evaluation-tree obfuscator `feToIOObf` from any uniform strict-PPT
sublinear-encryption-time sub-exponentially IND-secure `CompactPKFE` together with an explicit
sub-exponentially secure `NC⁰` PRG family (`PRG.SubExpNC0PRG`), following Ananth-Jain (CRYPTO 2015),
Bitansky-Vaikuntanathan (FOCS 2015 / JACM 2018), and Jain-Lin-Sahai (STOC 2021, Theorem 5.4).
Requiring an explicit `PRG.SubExpNC0PRG` strengthens the PKFE-only hypothesis of JLS21 Theorem 5.4
(`arXiv:2008.09317v1`, pp. 21-22) / AJ15 / BV15 (leaving the PKFE-only variant open), while
matching the combined hypothesis budget of JLS21 Theorem 5.5.

At height `0` (leaf level `n - 1`), `subTreeViewDist` transitions from `C₀` to `C₁` in a single
`CompactPKFE` hop via `leafChallenge_admissible`. At each internal height `r + 1`
(`level = n - 2 - r < n - 1`), four reusable symmetric hop lemmas (`subTreeViewDist ↔ hybOtpDist ↔
hybTrapPrfDist ↔ hybChildrenDist`, plus `liftStepProg` recursion on the left and right child
branches) compose into an 8-hop step satisfying the exact concrete error recurrence
`((7 * 2 ^ (r + 1) - 6 : ℕ) : ℝ≥0) * hopErr`. Contrapositive worst-case challenge extraction then
reduces asymptotic `SubExpCircuitIndistinguishableWithExp 1` at leveraged inner security parameter
`κ₂ = (n + κ + 1) ^ κExp` (`max d_FE d_PRG < κExp`) to a single admissible sequence for
`CompactPKFE.IsSubExpIND`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.TreeChallenge`: predicate characterizing every leaf and
  internal-node `FEChallenge` arising during the recursive evaluation-tree hybrid proof.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.TreeChallenge.admissible`,
  `TreeChallenge.encLength_le`: admissibility and single-challenge encoding-length bounds for
  `TreeChallenge` instances.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIOObf_ind_of_challenges`: concrete `2^n`-step root
  `CircuitIndistinguishableAt` hybrid bound for `feToIOObf`.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIOObf_subExp_of_exp`: asymptotic
  `SubExpCircuitIndistinguishableWithExp 1` security of `feToIOObf` for any `κExp` exceeding both
  the `CompactPKFE` and `NC⁰` PRG reciprocal exponents.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986], Sec. 3.2.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.4, pp. 21-22.
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `4a767d601e1a5536a8e0456407d8f54421cd1764`), including
  `CslibFrontier/Foundations/Data/Nat/Clog.lean` (Samuel Schlesinger, Mayank Rathee,
  Christian Reitwiessner), `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean`
  (Samuel Schlesinger, Olivia Daniels), `CslibFrontier/Foundations/Data/Nat/Subexponential.lean`
  (Samuel Schlesinger, Christian Reitwiessner), `CslibFrontier/Probability/PMF/Bind.lean`
  (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Samuel Schlesinger), and
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.GGM
open Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability
open Turing Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Tree challenge family and admissibility -/

/-- Predicate characterizing every leaf and internal-node `FEChallenge` arising in the recursive
hybrid proof for `(C₀, C₁)` at inner security parameter `κ₂`. -/
@[expose] def TreeChallenge {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ : ℕ) (C₀ C₁ : BoolCircuit) (ch : FEChallenge) : Prop :=
  let n := C₀.1
  let S_C := C₀.2.size
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  (∃ (pref : BitString n) (seed : BitString κ₂),
    ch = ⟨leafMultiCircuit n S_C κ₂,
      encodeNodePlaintext (normalPlaintext pref
        (toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₀)) seed),
      encodeNodePlaintext (normalPlaintext pref
        (toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₁)) seed)⟩) ∨
  (∃ (level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool) (pref : BitString n)
      (code : BitString (codeLen n S_C)) (prfSeed otpSeed : BitString κ₂) (dir : Bool),
    level < n ∧
    let normPt := normalPlaintext pref code prfSeed
    let trapPt := trapdoorPlaintext (S_C := S_C) pref (fun _ => false) otpSeed
    let maskedTrap : BitString (2 * (2 * T + 1)) := fun j =>
      xor (normalNodeOut hEnc G T level hκ mpk normPt j) (otpMaskBits G κ₂ T hκ otpSeed j)
    let circ := nodeMultiCircuit hEnc G κ₂ n S_C level T mpk maskedTrap
    ch = if dir then ⟨circ, encodeNodePlaintext trapPt, encodeNodePlaintext normPt⟩
         else ⟨circ, encodeNodePlaintext normPt, encodeNodePlaintext trapPt⟩)

/-- Every `TreeChallenge` for same-shape functionally equivalent circuits `(C₀, C₁)` with `1 ≤ C₀.1`
is `FEChallenge.Admissible` at `treeSizeMax`. -/
theorem TreeChallenge.admissible {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {κ₂ : ℕ} {C₀ C₁ : BoolCircuit} {ch : FEChallenge}
    (hn : 1 ≤ C₀.1) (hshape : C₀.SameShape C₁) (heq : C₀.FuncEquiv C₁)
    (hch : TreeChallenge hEnc G κ₂ C₀ C₁ ch) :
    ch.Admissible (treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size) := by
  rcases hch with ⟨pref, seed, rfl⟩ |
    ⟨level, hκ, mpk, pref, code, prfSeed, otpSeed, dir, -, rfl⟩
  · have hC1 : (⟨C₀.1, hshape.1.symm ▸ C₁.2⟩ : BoolCircuit) = C₁ := by
      rcases C₁ with ⟨n₁, c₁⟩
      cases hshape.1
      rfl
    exact leafChallenge_admissible hEnc G hn hshape heq _ _ (fun _ _ => rfl) rfl (by
      rw [hC1]
      rfl)
  · have hadm := nodeChallenge_admissible hEnc G level hκ mpk pref pref code (fun _ => false)
      prfSeed otpSeed
    cases dir
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hadm
    · simpa only [↓reduceIte] using hadm.symm

-- Boundary witness: dropping `FuncEquiv` yields a concrete leaf `TreeChallenge` (comparing
-- constant `false` against constant `true`) that is not `FEChallenge.Admissible`.
private example {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ S : ℕ) :
    let C₀ : BoolCircuit := ⟨1, Circuit.oneGate (.const false) Fin.elim0⟩
    let C₁ : BoolCircuit := ⟨1, Circuit.oneGate (.const true) Fin.elim0⟩
    ∃ ch : FEChallenge, TreeChallenge hEnc G κ₂ C₀ C₁ ch ∧ ¬ ch.Admissible S := by
  intro C₀ C₁
  let pt₀ : NodePlaintext κ₂ 1 1 := normalPlaintext (fun _ => false)
    (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 C₀)) (fun _ => false)
  let pt₁ : NodePlaintext κ₂ 1 1 := normalPlaintext (fun _ => false)
    (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 C₁)) (fun _ => false)
  refine ⟨⟨leafMultiCircuit 1 1 κ₂, encodeNodePlaintext pt₀, encodeNodePlaintext pt₁⟩,
    Or.inl ⟨fun _ => false, fun _ => false, rfl⟩, fun hAdm => ?_⟩
  have hev := congrArg (fun l => l.getD 0 false) hAdm.eval_eq
  simp only [MultiBoolCircuit.evalList, leafMultiCircuit, ofList_encodeNodePlaintext,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 2 by omega, ↓reduceDIte,
    Option.getD_some] at hev
  rw [eval_leafCircuit (by simp [C₀]) C₀.2 (by decide) pt₀ rfl ⟨0, by omega⟩,
    eval_leafCircuit (by simp [C₁]) C₁.2 (by decide) pt₁ rfl ⟨0, by omega⟩] at hev
  simp [C₀, C₁, interpretation] at hev

private theorem TreeChallenge.shape {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {κ₂ : ℕ} {C₀ C₁ : BoolCircuit} {ch : FEChallenge}
    (hch : TreeChallenge hEnc G κ₂ C₀ C₁ ch) :
    ch.circuit.numInputs = nodeMsgLen κ₂ C₀.1 C₀.2.size ∧
    ch.circuit.numOutputs ≤ 2 * treeCtLen hEnc G κ₂ C₀.1 C₀.2.size + 2 ∧
    ch.circuit.circuit.size ≤ treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size ∧
    ch.msg₀.length = nodeMsgLen κ₂ C₀.1 C₀.2.size ∧
    ch.msg₁.length = nodeMsgLen κ₂ C₀.1 C₀.2.size := by
  rcases hch with ⟨pref, seed, rfl⟩ |
    ⟨level, hκ, mpk, pref, code, prfSeed, otpSeed, dir, -, rfl⟩
  · exact ⟨rfl, by simp [leafMultiCircuit], size_leafCircuit_le hEnc G κ₂ _ _,
      length_encodeNodePlaintext _, length_encodeNodePlaintext _⟩
  · cases dir <;> exact ⟨rfl, by simp [nodeMultiCircuit, treeCtLen],
      size_nodeCircuit_le hEnc G κ₂ _ _ level mpk _,
      length_encodeNodePlaintext _, length_encodeNodePlaintext _⟩

/-- Single-challenge encoding-length bound for any `TreeChallenge` in terms of `TreeWidthData.poly`
at any upper bound `u ≥ κ₂ + C₀.1 + C₀.2.size`. -/
theorem TreeChallenge.encLength_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ u : ℕ} {C₀ C₁ : BoolCircuit}
    {ch : FEChallenge} (hch : TreeChallenge hEnc G κ₂ C₀ C₁ ch)
    (hu : κ₂ + C₀.1 + C₀.2.size ≤ u) :
    let msgB := nodeMsgLen u u u
    let outB := 4 * B.poly u + 4
    treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size + (encMultiBoolCircuit ch.circuit).length ≤
      B.poly u + (2 * outB + 1 + (2 * msgB + 1 +
        (2 * B.poly u * (23 + 8 * (msgB + B.poly u)) + 1 +
          outB * (2 * (msgB + B.poly u) + 1)))) := by
  intro msgB outB
  have hsh := hch.shape
  have hszP : treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size ≤ B.poly u :=
    (B.sizeMax_le κ₂ C₀.1 C₀.2.size).trans (B.poly_mono hu)
  have hCszP : ch.circuit.circuit.size ≤ B.poly u := hsh.2.2.1.trans hszP
  have hOutP : ch.circuit.numOutputs ≤ outB := by
    have hT := (B.encTime_le κ₂ C₀.1 C₀.2.size).trans (B.poly_mono hu)
    have hO := hsh.2.1
    unfold treeCtLen at hO
    dsimp only [outB]
    omega
  have hInP : ch.circuit.numInputs ≤ msgB := by
    rw [hsh.1]
    unfold msgB nodeMsgLen codeLen encCircuitBound
    have : 2 * C₀.2.size * (23 + 8 * (C₀.1 + C₀.2.size)) ≤
        2 * u * (23 + 8 * (u + u)) := by gcongr <;> omega
    omega
  exact Nat.add_le_add hszP ((length_encMultiBoolCircuit_le ch.circuit).trans (by gcongr))

/-! ### Helper hybrid distributions and small list / PMF lemmas -/

private noncomputable def hybOtpDist {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (hκ : 1 ≤ κ₂) (r : ℕ) (pref : BitString n)
    (code : BitString (codeLen n S_C)) : PMF (List Bool) :=
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).bind fun ⟨kpNext, nextSks, leafSk⟩ =>
    (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind fun kp =>
      (BitString.uniformList κ₂).bind fun seed =>
        (BitString.uniformList κ₂).bind fun otpSeed =>
          let normPt := normalPlaintext pref code (BitString.ofList κ₂ seed)
          let maskedTrap : BitString (2 * (2 * T + 1)) := fun j =>
            xor (normalNodeOut hEnc G T (n - 2 - r) hκ kpNext.mpk normPt j)
              (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed) j)
          (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext normPt))).bind fun ct =>
            (ProbComp.eval (E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r) T
              kpNext.mpk maskedTrap))).map fun sk =>
                encSubTreeView ⟨kp.mpk, ct, sk :: nextSks, leafSk⟩

private noncomputable def hybTrapPrfDist {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (hκ : 1 ≤ κ₂) (r : ℕ) (pref : BitString n)
    (code : BitString (codeLen n S_C)) : PMF (List Bool) :=
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).bind fun ⟨kpNext, nextSks, leafSk⟩ =>
    (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind fun kp =>
      (BitString.uniformList κ₂).bind fun seed =>
        (BitString.uniformList κ₂).bind fun otpSeed =>
          let normPt := normalPlaintext pref code (BitString.ofList κ₂ seed)
          let trapPt := trapdoorPlaintext (S_C := S_C) pref (fun _ => false)
            (BitString.ofList κ₂ otpSeed)
          let maskedTrap : BitString (2 * (2 * T + 1)) := fun j =>
            xor (normalNodeOut hEnc G T (n - 2 - r) hκ kpNext.mpk normPt j)
              (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed) j)
          (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext trapPt))).bind fun ct =>
            (ProbComp.eval (E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r) T
              kpNext.mpk maskedTrap))).map fun sk =>
                encSubTreeView ⟨kp.mpk, ct, sk :: nextSks, leafSk⟩

private noncomputable def hybChildrenDist {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (hκ : 1 ≤ κ₂) (r : ℕ) (pref : BitString n)
    (codeL codeR : BitString (codeLen n S_C)) : PMF (List Bool) :=
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  let ctLen := treeCtLen hEnc G κ₂ n S_C
  (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).bind fun ⟨kpNext, nextSks, leafSk⟩ =>
    (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind fun kp =>
      (BitString.uniformList κ₂).bind fun otpSeed =>
        let trapPt := trapdoorPlaintext (S_C := S_C) pref (fun _ => false)
          (BitString.ofList κ₂ otpSeed)
        (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext trapPt))).bind fun ct =>
          (BitString.uniformList κ₂).bind fun s0 =>
            (BitString.uniformList κ₂).bind fun s1 =>
              let pt0 := normalPlaintext (fun j => if j.val = n - 2 - r then false else pref j)
                codeL (BitString.ofList κ₂ s0)
              let pt1 := normalPlaintext (fun j => if j.val = n - 2 - r then true else pref j)
                codeR (BitString.ofList κ₂ s1)
              (ProbComp.eval (E.enc κ₂ kpNext.mpk (encodeNodePlaintext pt0))).bind fun ct0 =>
                (ProbComp.eval (E.enc κ₂ kpNext.mpk (encodeNodePlaintext pt1))).bind fun ct1 =>
                  let frame0 := List.ofFn (toFixedBitString T ct0)
                  let frame1 := List.ofFn (toFixedBitString T ct1)
                  let otpMask := List.ofFn (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed))
                  let maskedTrap := xorList (2 * ctLen) (frame0 ++ frame1) otpMask
                  (ProbComp.eval (E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r) T
                    kpNext.mpk (BitString.ofList (2 * ctLen) maskedTrap)))).map fun sk =>
                      encSubTreeView ⟨kp.mpk, ct, sk :: nextSks, leafSk⟩

private theorem queryBits_fin_injective (Q : ℕ) :
    Function.Injective (fun j : Fin Q => queryBits (Nat.clog 2 (Q + 1)) j.val) := fun j₁ j₂ h =>
  Fin.ext <| queryBits_injective
    (lt_of_lt_of_le (Nat.lt_succ_of_lt j₁.isLt) (Nat.le_pow_clog Nat.one_lt_two (Q + 1)))
    (lt_of_lt_of_le (Nat.lt_succ_of_lt j₂.isLt) (Nat.le_pow_clog Nat.one_lt_two (Q + 1))) h

private theorem ofList_xorList_ofFn {m : ℕ} (a b : BitString m) :
    BitString.ofList m (xorList m (List.ofFn a) (List.ofFn b)) = fun j => xor (a j) (b j) := by
  rw [ofList_xorList]
  funext j
  rw [BitString.ofList_ofFn, BitString.ofList_ofFn]

private theorem ofFn_normalNodeOut_eq_append {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {κ₂ n S_C : ℕ} (T level : ℕ) (hκ : 1 ≤ κ₂) (mpk : List Bool)
    (pt : NodePlaintext κ₂ n S_C) :
    List.ofFn (normalNodeOut hEnc G T level hκ mpk pt) =
      List.ofFn (toFixedBitString T (feEncRunCoins hEnc
        (List.ofFn (prfChildCoins G κ₂ T hκ pt.prfSeed false))
        (encFEEncInput ⟨κ₂, mpk, encodeNodePlaintext (childPlaintext G T level pt false)⟩))) ++
      List.ofFn (toFixedBitString T (feEncRunCoins hEnc
        (List.ofFn (prfChildCoins G κ₂ T hκ pt.prfSeed true))
        (encFEEncInput ⟨κ₂, mpk, encodeNodePlaintext (childPlaintext G T level pt true)⟩))) :=
  (List.ofFn_congr (Nat.two_mul (2 * T + 1)).symm (Fin.append _ _)).symm.trans
    (List.ofFn_fin_append _ _)

private theorem length_subTreeOfPKFEView_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ}
    (isLeaf : Bool) (nextSks : List (List Bool)) (leafSk : List Bool)
    (C : MultiBoolCircuit) (msg : List Bool)
    (hIn : C.numInputs = nodeMsgLen κ₂ n S_C)
    (hOut : C.numOutputs ≤ 2 * treeCtLen hEnc G κ₂ n S_C + 2)
    (hCsz : C.circuit.size ≤ treeSizeMax hEnc G κ₂ n S_C)
    (hmsg : msg.length = nodeMsgLen κ₂ n S_C)
    (hnextL : if isLeaf then True else nextSks.length + 1 ≤ n)
    (hnext : ∀ s ∈ nextSks, s.length ≤ B.skMax κ₂ n S_C)
    (hleaf : if isLeaf then True else leafSk.length ≤ B.skMax κ₂ n S_C)
    {w : List Bool} (hw : w ∈ (E.viewDist κ₂ (treeSizeMax hEnc G κ₂ n S_C) C msg).support) :
    (subTreeOfPKFEView isLeaf nextSks leafSk w).length ≤ B.viewMax κ₂ n S_C := by
  simp only [CompactPKFE.viewDist, PMF.mem_support_map_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  supp_cases hv with ⟨kp, hkp, sk, hsk, ct, hct, rfl⟩
  rw [hIn] at hkp
  have hkpB := B.setup_le κ₂ n S_C kp hkp
  have hskB := B.keyGen_le κ₂ n S_C kp.msk C sk hkpB.2 hIn hOut hCsz hsk
  have hctB := length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C msg hmsg hkp hct
  cases isLeaf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hnextL hleaf
    simp only [subTreeOfPKFEView, decPKFEView_encPKFEView, Bool.false_eq_true, ↓reduceIte]
    refine B.encSubTreeView_le κ₂ n S_C _ hkpB.1 hctB (by
      simp
      omega) (fun s hs => ?_) hleaf
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hskB
    · exact hnext s hs'
  · simp only [subTreeOfPKFEView, decPKFEView_encPKFEView, ↓reduceIte]
    exact B.encSubTreeView_le κ₂ n S_C _ hkpB.1 hctB (by simp) (by simp) hskB

private theorem length_nodeKeyGen_view_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C level : ℕ}
    {mpk msk ct mpkNext leafSk sk : List Bool} {nextSks : List (List Bool)}
    {mask : BitString (2 * (2 * treeEncTimeMax hEnc G κ₂ n S_C + 1))}
    (hmpk : mpk.length ≤ B.mpkMax κ₂ n S_C) (hmsk : msk.length ≤ B.mpkMax κ₂ n S_C)
    (hct : ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C)
    (hlen : nextSks.length + 1 ≤ n) (hsks : ∀ s ∈ nextSks, s.length ≤ B.skMax κ₂ n S_C)
    (hleaf : leafSk.length ≤ B.skMax κ₂ n S_C)
    (hsk : sk ∈ (ProbComp.eval (E.keyGen κ₂ msk (nodeMultiCircuit hEnc G κ₂ n S_C level
      (treeEncTimeMax hEnc G κ₂ n S_C) mpkNext mask))).support) :
    (encSubTreeView ⟨mpk, ct, sk :: nextSks, leafSk⟩).length ≤ B.viewMax κ₂ n S_C := by
  have hskB := B.keyGen_le κ₂ n S_C msk _ sk hmsk rfl
    (by simp [nodeMultiCircuit, treeCtLen]) (size_nodeCircuit_le hEnc G κ₂ n S_C _ _ _) hsk
  refine B.encSubTreeView_le κ₂ n S_C _ hmpk hct (by
    simp
    omega) (fun s hs => ?_) hleaf
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact hskB
  · exact hsks s hs'

/-! ### The four reusable internal-level hop lemmas and the leaf base lemma -/

private noncomputable def otpHopOuter {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (pref : BitString n)
    (code : BitString (codeLen n S_C)) :
    PMF ((MasterKeyPair × List (List Bool) × List Bool) × MasterKeyPair × List Bool × List Bool) :=
  (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).bind fun p =>
    (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind fun kp =>
      (BitString.uniformList κ₂).bind fun seed =>
        (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext
          (normalPlaintext pref code (BitString.ofList κ₂ seed))))).map fun ct => (p, kp, seed, ct)

private noncomputable def mkOtpHopAux {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂) (pref : BitString n)
    (code : BitString (codeLen n S_C))
    (q : (MasterKeyPair × List (List Bool) × List Bool) × MasterKeyPair × List Bool × List Bool) :
    OtpHopAux :=
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  let normPt := normalPlaintext pref code (BitString.ofList κ₂ q.2.2.1)
  ⟨κ₂, n, S_C, n - 2 - r, T, q.2.1.mpk, q.2.1.msk, q.2.2.2, q.1.1.mpk,
    List.ofFn (normalNodeOut hEnc G T (n - 2 - r) hκ q.1.1.mpk normPt), q.1.2.1, q.1.2.2⟩

private theorem hybOtpDist_eq_bind_otp {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂) (pref : BitString n)
    (code : BitString (codeLen n S_C)) :
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let ggmDist : PMF (List Bool) := (BitString.uniformList κ₂).map fun otpSeed =>
      List.ofFn ((BitString.blocksEquiv (m := 2 * (2 * T + 1)) (k := κ₂)).symm fun j =>
        GGM.evalBits (G.doublingGen κ₂) (BitString.ofList κ₂ otpSeed)
          (queryBits (otpDepth T) j.val))
    hybOtpDist hEnc G κ₂ n S_C hκ r pref code =
      (otpHopOuter hEnc G κ₂ n S_C r pref code).bind fun q =>
        ggmDist.bind fun w => ProbComp.eval (otpKeyGenProg hEnc G
          (mkOtpHopAux hEnc G κ₂ n S_C r hκ pref code q) w) := by
  intro T ggmDist
  simp only [hybOtpDist, otpHopOuter, ggmDist, otpKeyGenProg, mkOtpHopAux, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun kp _ =>
      PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  rw [PMF.bind_comm (BitString.uniformList κ₂)]
  refine PMF.bind_congr_on_support _ _ _ fun ct _ =>
    PMF.bind_congr_on_support _ _ _ fun otpSeed _ => ?_
  rw [extractOtpMask_ofFn_otp (G := G) (T := T) hκ (BitString.ofList κ₂ otpSeed),
    ofList_xorList_ofFn]
  rfl

private theorem subTreeViewDist_eq_bind_otp {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂) (pref : BitString n)
    (code : BitString (codeLen n S_C)) :
    subTreeViewDist hEnc G κ₂ n S_C (r + 1) pref code =
      (otpHopOuter hEnc G κ₂ n S_C r pref code).bind fun q =>
        (BitString.uniformList (2 * (2 * treeEncTimeMax hEnc G κ₂ n S_C + 1) * κ₂)).bind fun w =>
          ProbComp.eval
            (otpKeyGenProg hEnc G (mkOtpHopAux hEnc G κ₂ n S_C r hκ pref code q) w) := by
  set T := treeEncTimeMax hEnc G κ₂ n S_C
  simp only [subTreeViewDist, subTreeView, subTreeKeys, otpHopOuter, BitString.eval_sampleList,
    otpKeyGenProg, mkOtpHopAux, treeCtLen, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  dsimp only
  refine (PMF.bind_congr_on_support _ _ _ fun trap _ =>
    (PMF.bind_comm _ _ _).trans (PMF.bind_congr_on_support _ _ _ fun seed _ =>
      PMF.bind_comm _ _ _)).trans ?_
  rw [PMF.bind_comm (BitString.uniformList (2 * (2 * T + 1)))]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  rw [PMF.bind_comm (BitString.uniformList (2 * (2 * T + 1)))]
  refine PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  rw [← uniformList_map_otpMask_xor hκ (len := 2 * (2 * T + 1))
    (List.ofFn (normalNodeOut hEnc G T (n - 2 - r) hκ kpNext.mpk
      (normalPlaintext pref code (BitString.ofList κ₂ seed)))), PMF.bind_map]
  rfl

/-- **OTP GGM hop** (used forward for `code₀` and backward for `code₁`): switches uniform random
trapdoor masks in `subTreeViewDist (r + 1)` to `normalNodeOut ⊕ otpMaskBits(otpSeed)`. -/
private theorem subTreeViewDist_ind_hybOtpDist {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ n S_C r S : ℕ} (hκ : 1 ≤ κ₂) (hr : r + 1 < n) {ε : ℝ≥0}
    (pref : BitString n) (code : BitString (codeLen n S_C))
    (hG : (G.doublingGen κ₂).Secure (PRG.IsCircuitTest
      (S + O.ov (κ₂ + n + S_C) + 2 + 2 * treeCtLen hEnc G κ₂ n S_C * κ₂ *
        (otpDepth (treeEncTimeMax hEnc G κ₂ n S_C) *
          complexity interpretation ⇑(G.doublingGen κ₂) + 1))) ε) :
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) S
      ((otpDepth (treeEncTimeMax hEnc G κ₂ n S_C) : ℝ≥0) *
        ((2 * treeCtLen hEnc G κ₂ n S_C : ℕ) : ℝ≥0) * ε)
      (hybOtpDist hEnc G κ₂ n S_C hκ r pref code)
      (subTreeViewDist hEnc G κ₂ n S_C (r + 1) pref code) := by
  rw [hybOtpDist_eq_bind_otp hEnc G κ₂ n S_C r hκ pref code,
    subTreeViewDist_eq_bind_otp hEnc G κ₂ n S_C r hκ pref code]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun q hq => ?_
  simp only [otpHopOuter, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
  obtain ⟨⟨kpNext, nextSks, leafSk⟩, hkeys, kp, hkp, seed, -, ct, hct, rfl⟩ := hq
  obtain ⟨hmpkN, -, hlenS, hsks, hleaf, -⟩ := mem_support_subTreeKeys_bounds B κ₂ n S_C r hkeys
  have hkpB := B.setup_le κ₂ n S_C kp hkp
  have hctB := length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkp hct
  have hOutLen : ∀ w y, y ∈ (ProbComp.eval (otpKeyGenProg hEnc G
      (mkOtpHopAux hEnc G κ₂ n S_C r hκ pref code
        ((kpNext, nextSks, leafSk), kp, seed, ct)) w)).support → y.length ≤ B.viewMax κ₂ n S_C := by
    intro w y hy
    simp only [otpKeyGenProg, mkOtpHopAux] at hy
    supp_cases hy with ⟨sk, hsk, rfl⟩
    exact length_nodeKeyGen_view_le B hkpB.1 hkpB.2 hctB (by omega) hsks hleaf hsk
  exact O.otp_transfer κ₂ n S_C _ S _ _ _ rfl rfl rfl (by
      dsimp [mkOtpHopAux]
      omega) rfl
    hkpB.1 hkpB.2 hctB hmpkN (by
      simp only [mkOtpHopAux, List.length_ofFn, treeCtLen]
      omega)
    (by
      dsimp [mkOtpHopAux]
      omega) hsks hleaf (fun w _ y hy => hOutLen w y hy)
    (fun w _ y hy => hOutLen w y hy)
    (circuitIndistinguishableAt_ggmMultiQuery_uniform (G.doublingGen κ₂)
      (fun j : Fin (2 * (2 * treeEncTimeMax hEnc G κ₂ n S_C + 1)) =>
        queryBits (otpDepth (treeEncTimeMax hEnc G κ₂ n S_C)) j.val)
      (queryBits_fin_injective _) hG)

/-- **Internal-node `CompactPKFE` hop** (used forward for `code₀` and backward for `code₁`):
switches `ct_level` between `normalPlaintext` and `trapdoorPlaintext`. -/
private theorem hybOtpDist_ind_hybTrapPrfDist {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ n S_C r S : ℕ} (hκ : 1 ≤ κ₂) (hr : r + 1 < n) {ε : ℝ≥0}
    (C₀ C₁ : BoolCircuit) (hnEq : C₀.1 = n) (hSEq : C₀.2.size = S_C)
    (pref : BitString n) (code : BitString (codeLen n S_C)) (dir : Bool)
    (hFE : ∀ ch, TreeChallenge hEnc G κ₂ C₀ C₁ ch →
      E.IsINDAt κ₂ (treeSizeMax hEnc G κ₂ n S_C) (B.pkfeMax κ₂ n S_C)
        (S + O.ov (κ₂ + n + S_C)) ε ch) :
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) S ε
      (if dir then hybTrapPrfDist hEnc G κ₂ n S_C hκ r pref code
       else hybOtpDist hEnc G κ₂ n S_C hκ r pref code)
      (if dir then hybOtpDist hEnc G κ₂ n S_C hκ r pref code
       else hybTrapPrfDist hEnc G κ₂ n S_C hκ r pref code) := by
  subst hnEq hSEq
  let T := treeEncTimeMax hEnc G κ₂ C₀.1 C₀.2.size
  let μ := (ProbComp.eval (subTreeKeys hEnc G κ₂ C₀.1 C₀.2.size r)).bind fun p =>
    (BitString.uniformList κ₂).bind fun seed =>
      (BitString.uniformList κ₂).map fun otpSeed => (p, seed, otpSeed)
  have hRew (useTrap : Bool) :
      (if useTrap then hybTrapPrfDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code
       else hybOtpDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code) =
      μ.bind fun q =>
        let normPt := normalPlaintext pref code (BitString.ofList κ₂ q.2.1)
        let trapPt := trapdoorPlaintext (S_C := C₀.2.size) pref (fun _ => false)
          (BitString.ofList κ₂ q.2.2)
        (E.viewDist κ₂ (treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size)
          (nodeMultiCircuit hEnc G κ₂ C₀.1 C₀.2.size (C₀.1 - 2 - r) T q.1.1.mpk fun j =>
            xor (normalNodeOut hEnc G T (C₀.1 - 2 - r) hκ q.1.1.mpk normPt j)
              (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ q.2.2) j))
          (encodeNodePlaintext (if useTrap then trapPt else normPt))).map
            (subTreeOfPKFEView false q.1.2.1 q.1.2.2) := by
    cases useTrap <;>
    · simp only [hybOtpDist, hybTrapPrfDist, μ, CompactPKFE.viewDist, subTreeOfPKFEView,
        decPKFEView_encPKFEView, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ => ?_
      rw [PMF.bind_comm (ProbComp.eval (E.setup ..))]
      refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
      rw [PMF.bind_comm (ProbComp.eval (E.setup ..))]
      refine PMF.bind_congr_on_support _ _ _ fun otpSeed _ =>
        PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
      simp only [PMF.map, Function.comp_def]
      exact PMF.bind_comm (ProbComp.eval (E.enc ..)) _ _
  rw [show (if dir then hybOtpDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code
        else hybTrapPrfDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code) =
      (if !dir then hybTrapPrfDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code
        else hybOtpDist hEnc G κ₂ C₀.1 C₀.2.size hκ r pref code) by cases dir <;> rfl,
    hRew dir, hRew (!dir)]
  refine CircuitIndistinguishableAt.bind_of_support μ _ _ fun q hq => ?_
  obtain ⟨⟨kpNext, nextSks, leafSk⟩, hkeys, seed, -, otpSeed, -, rfl⟩ := by
    simpa only [μ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] using hq
  obtain ⟨-, -, hlenS, hsks, hleaf, -⟩ :=
    mem_support_subTreeKeys_bounds B κ₂ C₀.1 C₀.2.size r hkeys
  have hTree : TreeChallenge hEnc G κ₂ C₀ C₁
      (let normPt := normalPlaintext pref code (BitString.ofList κ₂ seed)
       let trapPt := trapdoorPlaintext (S_C := C₀.2.size) pref (fun _ => false)
         (BitString.ofList κ₂ otpSeed)
       let circ := nodeMultiCircuit hEnc G κ₂ C₀.1 C₀.2.size (C₀.1 - 2 - r) T kpNext.mpk fun j =>
         xor (normalNodeOut hEnc G T (C₀.1 - 2 - r) hκ kpNext.mpk normPt j)
           (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed) j)
       if dir then ⟨circ, encodeNodePlaintext trapPt, encodeNodePlaintext normPt⟩
       else ⟨circ, encodeNodePlaintext normPt, encodeNodePlaintext trapPt⟩) :=
    Or.inr ⟨C₀.1 - 2 - r, hκ, kpNext.mpk, pref, code, BitString.ofList κ₂ seed,
      BitString.ofList κ₂ otpSeed, dir, by omega, rfl⟩
  have hShape := hTree.shape
  have hInd := hFE _ hTree
  cases dir <;>
  · refine O.fe_transfer κ₂ C₀.1 C₀.2.size false nextSks leafSk S ε _ _ (by omega) hsks hleaf
      (fun w hw => length_subTreeOfPKFEView_le B false nextSks leafSk _ _ hShape.1 hShape.2.1
        hShape.2.2.1 hShape.2.2.2.1 (by omega : nextSks.length + 1 ≤ C₀.1) hsks hleaf hw)
      (fun w hw => length_subTreeOfPKFEView_le B false nextSks leafSk _ _ hShape.1 hShape.2.1
        hShape.2.2.1 hShape.2.2.2.2 (by omega : nextSks.length + 1 ≤ C₀.1) hsks hleaf hw)
      hInd

private noncomputable def prfHopOuter {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (pref : BitString n) :
    PMF ((MasterKeyPair × List (List Bool) × List Bool) × MasterKeyPair × List Bool × List Bool) :=
  (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).bind fun p =>
    (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind fun kp =>
      (BitString.uniformList κ₂).bind fun otpSeed =>
        (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext
          (trapdoorPlaintext (S_C := S_C) pref (fun _ => false)
            (BitString.ofList κ₂ otpSeed))))).map fun ct => (p, kp, otpSeed, ct)

private noncomputable def mkPrfHopAux {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂) (pref : BitString n)
    (code : BitString (codeLen n S_C))
    (q : (MasterKeyPair × List (List Bool) × List Bool) × MasterKeyPair × List Bool × List Bool) :
    PrfHopAux :=
  let T := treeEncTimeMax hEnc G κ₂ n S_C
  ⟨κ₂, n, S_C, n - 2 - r, T, q.2.1.mpk, q.2.1.msk, q.2.2.2, q.1.1.mpk, List.ofFn pref,
    List.ofFn code, List.ofFn (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ q.2.2.1)),
    q.1.2.1, q.1.2.2⟩

private theorem hybTrapPrfDist_eq_bind_prf {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂) (pref : BitString n)
    (code : BitString (codeLen n S_C)) :
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let ggmDist : PMF (List Bool) := (BitString.uniformList κ₂).map fun seed =>
      List.ofFn (prfExpandBits G κ₂ T (BitString.ofList κ₂ seed))
    hybTrapPrfDist hEnc G κ₂ n S_C hκ r pref code =
      (prfHopOuter hEnc G κ₂ n S_C r pref).bind fun q =>
        ggmDist.bind fun w => ProbComp.eval (prfKeyGenProg hEnc G
          (mkPrfHopAux hEnc G κ₂ n S_C r hκ pref code q) w) := by
  intro T ggmDist
  simp only [hybTrapPrfDist, prfHopOuter, ggmDist, prfKeyGenProg, mkPrfHopAux, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  dsimp only
  rw [PMF.bind_comm (BitString.uniformList κ₂)]
  refine PMF.bind_congr_on_support _ _ _ fun otpSeed _ => ?_
  rw [PMF.bind_comm (BitString.uniformList κ₂)]
  refine PMF.bind_congr_on_support _ _ _ fun ct _ =>
    PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  obtain ⟨hs0, hs1, hc0, hc1⟩ :=
    prfSlices_ofFn_prfExpandBits G (T := T) hκ (BitString.ofList κ₂ seed)
  have hp0 := childPtWord_eq_encodeNodePlaintext (κ₂ := κ₂) (n - 2 - r) false pref code
    (List.ofFn (prfChildSeed G κ₂ T (BitString.ofList κ₂ seed) false))
  have hp1 := childPtWord_eq_encodeNodePlaintext (κ₂ := κ₂) (n - 2 - r) true pref code
    (List.ofFn (prfChildSeed G κ₂ T (BitString.ofList κ₂ seed) true))
  have hnorm := ofFn_normalNodeOut_eq_append hEnc G T (n - 2 - r) hκ kpNext.mpk
    (normalPlaintext pref code (BitString.ofList κ₂ seed))
  simp only [BitString.ofList_ofFn, normalPlaintext, childPlaintext] at hnorm hp0 hp1 ⊢
  dsimp only [T] at hs0 hs1 hc0 hc1 hp0 hp1 hnorm ⊢
  rw [hs0, hs1, hc0, hc1, hp0, hp1,
    feEncChildWord_eq_ofFn_feEncRunCoins hEnc κ₂ _ kpNext.mpk _ _ (List.length_ofFn),
    feEncChildWord_eq_ofFn_feEncRunCoins hEnc κ₂ _ kpNext.mpk _ _ (List.length_ofFn),
    ← hnorm, ofList_xorList_ofFn]
  simp only [PMF.map, Function.comp_def]

private theorem hybChildrenDist_eq_bind_prf {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (κ₂ n S_C r : ℕ) (hκ : 1 ≤ κ₂)
    (pref : BitString n) (code : BitString (codeLen n S_C)) :
    hybChildrenDist hEnc G κ₂ n S_C hκ r pref code code =
      (prfHopOuter hEnc G κ₂ n S_C r pref).bind fun q =>
        (BitString.uniformList (prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) * κ₂)).bind fun w =>
          ProbComp.eval
            (prfKeyGenProg hEnc G (mkPrfHopAux hEnc G κ₂ n S_C r hκ pref code q) w) := by
  set T := treeEncTimeMax hEnc G κ₂ n S_C
  simp only [hybChildrenDist, prfHopOuter, prfKeyGenProg, mkPrfHopAux, treeCtLen, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun kp _ =>
      PMF.bind_congr_on_support _ _ _ fun otpSeed _ =>
        PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  dsimp only
  obtain ⟨-, -, -, -, -, hkpNext⟩ := mem_support_subTreeKeys_bounds B κ₂ n S_C r hkeys
  rw [uniformList_bind_prfSlices (T := T) hκ fun s0 s1 c0 c1 =>
    (ProbComp.eval (E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r) T
      kpNext.mpk (BitString.ofList (2 * (2 * T + 1)) (xorList (2 * (2 * T + 1))
        (feEncChildWord hEnc κ₂ T kpNext.mpk
            (childPtWord κ₂ n (n - 2 - r) false (List.ofFn pref) (List.ofFn code) s0) c0 ++
          feEncChildWord hEnc κ₂ T kpNext.mpk
            (childPtWord κ₂ n (n - 2 - r) true (List.ofFn pref) (List.ofFn code) s1) c1)
        (List.ofFn (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed)))))))).bind fun a =>
      PMF.pure (encSubTreeView ⟨kp.mpk, ct, a :: nextSks, leafSk⟩)]
  refine PMF.bind_congr_on_support _ _ _ fun s0 _ =>
    PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
  have hp0 := childPtWord_eq_encodeNodePlaintext (κ₂ := κ₂) (n - 2 - r) false pref code s0
  have hp1 := childPtWord_eq_encodeNodePlaintext (κ₂ := κ₂) (n - 2 - r) true pref code s1
  rw [← eval_feEncRunCoins_eq_enc_tree hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkpNext,
    ← eval_feEncRunCoins_eq_enc_tree hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkpNext]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun c0 hc0 =>
    PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
  rw [hp0, hp1,
    feEncChildWord_eq_ofFn_feEncRunCoins hEnc κ₂ T kpNext.mpk _ c0
      (BitString.length_of_mem_support_uniformList hc0),
    feEncChildWord_eq_ofFn_feEncRunCoins hEnc κ₂ T kpNext.mpk _ c1
      (BitString.length_of_mem_support_uniformList hc1)]
  simp only [PMF.map, Function.comp_def, T]

/-- **PRF GGM hop** (used forward for `code₀` and backward for `code₁`): switches `prfExpandBits`
in `hybTrapPrfDist` to independent uniform child seeds and honest `E.enc` child ciphertexts in
`hybChildrenDist`. -/
private theorem hybTrapPrfDist_ind_hybChildrenDist {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ n S_C r S : ℕ} (hκ : 1 ≤ κ₂) (hr : r + 1 < n) {ε : ℝ≥0}
    (pref : BitString n) (code : BitString (codeLen n S_C))
    (hG : (G.doublingGen κ₂).Secure (PRG.IsCircuitTest
      (S + O.ov (κ₂ + n + S_C) + 2 + prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) * κ₂ *
        (prfDepth (treeEncTimeMax hEnc G κ₂ n S_C) *
          complexity interpretation ⇑(G.doublingGen κ₂) + 1))) ε) :
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) S
      ((prfDepth (treeEncTimeMax hEnc G κ₂ n S_C) : ℝ≥0) *
        ((prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) : ℕ) : ℝ≥0) * ε)
      (hybTrapPrfDist hEnc G κ₂ n S_C hκ r pref code)
      (hybChildrenDist hEnc G κ₂ n S_C hκ r pref code code) := by
  rw [hybTrapPrfDist_eq_bind_prf hEnc G κ₂ n S_C r hκ pref code,
    hybChildrenDist_eq_bind_prf B κ₂ n S_C r hκ pref code]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun q hq => ?_
  simp only [prfHopOuter, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
  obtain ⟨⟨kpNext, nextSks, leafSk⟩, hkeys, kp, hkp, otpSeed, -, ct, hct, rfl⟩ := hq
  obtain ⟨hmpkN, -, hlenS, hsks, hleaf, -⟩ := mem_support_subTreeKeys_bounds B κ₂ n S_C r hkeys
  have hkpB := B.setup_le κ₂ n S_C kp hkp
  have hctB := length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkp hct
  have hOutLen : ∀ w y, y ∈ (ProbComp.eval (prfKeyGenProg hEnc G
      (mkPrfHopAux hEnc G κ₂ n S_C r hκ pref code
        ((kpNext, nextSks, leafSk), kp, otpSeed, ct)) w)).support →
      y.length ≤ B.viewMax κ₂ n S_C := by
    intro w y hy
    simp only [prfKeyGenProg, mkPrfHopAux] at hy
    supp_cases hy with ⟨sk, hsk, rfl⟩
    exact length_nodeKeyGen_view_le B hkpB.1 hkpB.2 hctB (by omega) hsks hleaf hsk
  exact O.prf_transfer κ₂ n S_C _ S _ _ _ rfl rfl rfl (by
      dsimp [mkPrfHopAux]
      omega) rfl
    hkpB.1 hkpB.2 hctB hmpkN (by simp [mkPrfHopAux]) (by simp [mkPrfHopAux])
    (by
      simp only [mkPrfHopAux, List.length_ofFn, treeCtLen]
      omega)
    (by
      dsimp [mkPrfHopAux]
      omega) hsks hleaf
    (fun w _ y hy => hOutLen w y hy) (fun w _ y hy => hOutLen w y hy)
    (circuitIndistinguishableAt_ggmMultiQuery_uniform (G.doublingGen κ₂)
      (fun j : Fin (prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C)) =>
        queryBits (prfDepth (treeEncTimeMax hEnc G κ₂ n S_C)) j.val)
      (queryBits_fin_injective _) hG)

private theorem hybChildrenDist_eq_bind_liftStep {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (hκ : 1 ≤ κ₂) (r : ℕ) (pref : BitString n)
    (codeL codeR : BitString (codeLen n S_C)) (side : Bool) :
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let pref0 : BitString n := fun j => if j.val = n - 2 - r then false else pref j
    let pref1 : BitString n := fun j => if j.val = n - 2 - r then true else pref j
    let μ := (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).bind
      fun kp => (BitString.uniformList κ₂).bind fun otpSeed =>
        (ProbComp.eval (E.enc κ₂ kp.mpk (encodeNodePlaintext
          (trapdoorPlaintext (S_C := S_C) pref (fun _ => false)
            (BitString.ofList κ₂ otpSeed))))).map fun ct => (kp, otpSeed, ct)
    hybChildrenDist hEnc G κ₂ n S_C hκ r pref codeL codeR =
      μ.bind fun ⟨kp, otpSeed, ct⟩ =>
        let aux : LiftHopAux := ⟨κ₂, n, S_C, n - 2 - r, T, side, kp.mpk, kp.msk, ct,
          List.ofFn (if side then pref0 else pref1), List.ofFn (if side then codeL else codeR),
          List.ofFn (otpMaskBits G κ₂ T hκ (BitString.ofList κ₂ otpSeed))⟩
        (subTreeViewDist hEnc G κ₂ n S_C r (if side then pref1 else pref0)
          (if side then codeR else codeL)).bind fun w =>
            ProbComp.eval (liftStepProg hEnc G aux w) := by
  intro T pref0 pref1 μ
  have hpt (p : BitString n) (c : BitString (codeLen n S_C)) (s : List Bool) :
      [false] ++ List.ofFn p ++ List.ofFn c ++
        (s ++ List.replicate κ₂ false).take κ₂ ++ List.replicate κ₂ false =
      encodeNodePlaintext (normalPlaintext p c (BitString.ofList κ₂ s)) := by
    rw [encodeNodePlaintext_eq_append]
    simp [normalPlaintext, BitString.ofFn_ofList_eq_take, List.ofFn_const]
  cases side
  · simp only [hybChildrenDist, μ, subTreeViewDist, subTreeView, liftStepProg, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, decSubTreeView_encSubTreeView, Bool.false_eq_true, ↓reduceIte, hpt,
      treeCtLen, toFixedBitString, PMF.map]
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun otpSeed _ => ?_
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun ct _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun s0 _ => ?_
    exact PMF.bind_comm (BitString.uniformList κ₂) _ _
  · simp only [hybChildrenDist, μ, subTreeViewDist, subTreeView, liftStepProg, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, decSubTreeView_encSubTreeView, ↓reduceIte, hpt, treeCtLen,
      toFixedBitString, PMF.map]
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun otpSeed _ => ?_
    rw [PMF.bind_comm (ProbComp.eval (subTreeKeys ..))]
    refine PMF.bind_congr_on_support _ _ _ fun ct _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨kpNext, nextSks, leafSk⟩ _ => ?_
    dsimp only
    rw [PMF.bind_comm (BitString.uniformList κ₂)]
    refine PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
    exact (PMF.bind_congr_on_support _ _ _ fun s0 _ => PMF.bind_comm _ _ _).trans
      (PMF.bind_comm (BitString.uniformList κ₂) _ _)

/-- **Recursive child-branch lifting hop** (used for both `side = false` and `side = true`): lifts
height-`r` indistinguishability on one child branch into `hybChildrenDist` at height `r + 1`. -/
private theorem hybChildrenDist_lift_hop {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ n S_C r S : ℕ} (hκ : 1 ≤ κ₂) (hr : r + 1 < n) {err : ℝ≥0}
    (pref : BitString n) (code₀ code₁ codeOther : BitString (codeLen n S_C)) (side : Bool)
    (hchild : CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) (S + O.ov (κ₂ + n + S_C)) err
      (subTreeViewDist hEnc G κ₂ n S_C r
        (fun j => if j.val = n - 2 - r then side else pref j) code₀)
      (subTreeViewDist hEnc G κ₂ n S_C r
        (fun j => if j.val = n - 2 - r then side else pref j) code₁)) :
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) S err
      (hybChildrenDist hEnc G κ₂ n S_C hκ r pref
        (if side then codeOther else code₀) (if side then code₀ else codeOther))
      (hybChildrenDist hEnc G κ₂ n S_C hκ r pref
        (if side then codeOther else code₁) (if side then code₁ else codeOther)) := by
  rw [hybChildrenDist_eq_bind_liftStep hEnc G κ₂ n S_C hκ r pref _ _ side,
    hybChildrenDist_eq_bind_liftStep hEnc G κ₂ n S_C hκ r pref _ _ side]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun ⟨kp, otpSeed, ct⟩ hq => ?_
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
  obtain ⟨kp', hkp, otp', -, ct', hct, hEq⟩ := hq
  cases hEq
  have hkpB := B.setup_le κ₂ n S_C kp hkp
  have hctB := length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkp hct
  have hOutLen (code : BitString (codeLen n S_C)) (aux : LiftHopAux)
      (hk : aux.secParam = κ₂) (hn : aux.arity = n) (hs : aux.circSize = S_C)
      (ht : aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C)
      (hmpk : aux.mpk.length ≤ B.mpkMax κ₂ n S_C) (hmsk : aux.msk.length ≤ B.mpkMax κ₂ n S_C)
      (hctA : aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C)
      {w y : List Bool} (hw : w ∈ (subTreeViewDist hEnc G κ₂ n S_C r
        (fun j => if j.val = n - 2 - r then side else pref j) code).support)
      (hy : y ∈ (ProbComp.eval (liftStepProg hEnc G aux w)).support) :
      y.length ≤ B.viewMax κ₂ n S_C := by
    simp only [subTreeViewDist, subTreeView, PMF.mem_support_map_iff] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    supp_cases hv with ⟨⟨kpN, nSks, lSk⟩, hkeys, _, -, _, -, rfl⟩
    obtain ⟨-, -, hlenS, hsks, hleaf, -⟩ := mem_support_subTreeKeys_bounds B κ₂ n S_C r hkeys
    simp only [liftStepProg, decSubTreeView_encSubTreeView] at hy
    supp_cases hy with ⟨_, -, _, -, sk, hsk, rfl⟩
    rw [hk, hn, hs, ht] at hsk
    exact length_nodeKeyGen_view_le B hmpk hmsk hctA (by omega) hsks hleaf hsk
  cases side <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact O.lift_transfer κ₂ n S_C _ S err _ _ rfl rfl rfl (by
        dsimp only
        omega) rfl hkpB.1 hkpB.2
      hctB (by simp) (by simp) (by
        simp only [List.length_ofFn, treeCtLen]
        omega)
      (fun w hw y hy => hOutLen code₀ _ rfl rfl rfl rfl hkpB.1 hkpB.2 hctB hw hy)
      (fun w hw y hy => hOutLen code₁ _ rfl rfl rfl rfl hkpB.1 hkpB.2 hctB hw hy) hchild

/-- **Leaf base case** (`r = 0`): switches `subTreeViewDist` at height `0` from `C₀` to `C₁` in a
single `CompactPKFE` hop via `leafChallenge_admissible`. -/
private theorem subTreeViewDist_zero_ind {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ S : ℕ} {ε : ℝ≥0} {C₀ C₁ : BoolCircuit} (pref : BitString C₀.1)
    (hFE : ∀ ch, TreeChallenge hEnc G κ₂ C₀ C₁ ch →
      E.IsINDAt κ₂ (treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size) (B.pkfeMax κ₂ C₀.1 C₀.2.size)
        (S + O.ov (κ₂ + C₀.1 + C₀.2.size)) ε ch) :
    let n := C₀.1
    let S_C := C₀.2.size
    let code₀ := toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₀)
    let code₁ := toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₁)
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) S ε
      (subTreeViewDist hEnc G κ₂ n S_C 0 pref code₀)
      (subTreeViewDist hEnc G κ₂ n S_C 0 pref code₁) := by
  intro n S_C code₀ code₁
  have hSwap (code : BitString (codeLen n S_C)) :
      subTreeViewDist hEnc G κ₂ n S_C 0 pref code =
      (BitString.uniformList κ₂).bind fun seed =>
        (E.viewDist κ₂ (treeSizeMax hEnc G κ₂ n S_C) (leafMultiCircuit n S_C κ₂)
          (encodeNodePlaintext (normalPlaintext pref code (BitString.ofList κ₂ seed)))).map
            (subTreeOfPKFEView true [] []) := by
    simp only [subTreeViewDist, subTreeView, subTreeKeys, CompactPKFE.viewDist,
      BitString.eval_sampleList, subTreeOfPKFEView, decPKFEView_encPKFEView, ↓reduceIte,
      leafMultiCircuit, pmf_norm]
    exact (PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _).trans
      (PMF.bind_comm _ _ _)
  rw [hSwap code₀, hSwap code₁]
  refine CircuitIndistinguishableAt.bind_of_support (BitString.uniformList κ₂) _ _ fun seed _ => ?_
  have hTree : TreeChallenge hEnc G κ₂ C₀ C₁
      ⟨leafMultiCircuit n S_C κ₂,
        encodeNodePlaintext (normalPlaintext pref code₀ (BitString.ofList κ₂ seed)),
        encodeNodePlaintext (normalPlaintext pref code₁ (BitString.ofList κ₂ seed))⟩ :=
    Or.inl ⟨pref, BitString.ofList κ₂ seed, rfl⟩
  have hShape := hTree.shape
  exact O.fe_transfer κ₂ n S_C true [] [] S ε _ _ (Nat.zero_le n) (by simp) (Nat.zero_le _)
    (fun w hw => length_subTreeOfPKFEView_le B true [] [] _ _ hShape.1 hShape.2.1 hShape.2.2.1
      hShape.2.2.2.1 trivial (by simp) trivial hw)
    (fun w hw => length_subTreeOfPKFEView_le B true [] [] _ _ hShape.1 hShape.2.1 hShape.2.2.1
      hShape.2.2.2.2 trivial (by simp) trivial hw)
    (hFE _ hTree)

/-! ### Inductive height-`r` and root concrete theorems -/

private theorem tree_err_step (r : ℕ) (e : ℝ≥0) :
    e + e + e + ((7 * 2 ^ r - 6 : ℕ) : ℝ≥0) * e + ((7 * 2 ^ r - 6 : ℕ) : ℝ≥0) * e + e + e + e =
      ((7 * 2 ^ (r + 1) - 6 : ℕ) : ℝ≥0) * e := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hnat : 6 + (7 * 2 ^ r - 6) + (7 * 2 ^ r - 6) = 7 * 2 ^ (r + 1) - 6 := by
    rw [pow_succ]
    omega
  rw [← hnat]
  push_cast
  ring

/-- **Inductive concrete height-`r` hybrid theorem**: under concrete `CompactPKFE` security on
`TreeChallenge` and concrete `G.doublingGen κ₂` security, `subTreeViewDist` at height `r < C₀.1`
is `(S_base + (C₀.1 - 1 - r) * ov, (7 * 2 ^ r - 6) * (ε_fe + maxQ * maxDepth * ε_ggm))`-secure. -/
private theorem subTreeViewDist_ind {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κ₂ S_base : ℕ} {ε_fe ε_ggm : ℝ≥0} {C₀ C₁ : BoolCircuit}
    (hκ : 1 ≤ κ₂)
    (hFE : ∀ ch, TreeChallenge hEnc G κ₂ C₀ C₁ ch →
      E.IsINDAt κ₂ (treeSizeMax hEnc G κ₂ C₀.1 C₀.2.size) (B.pkfeMax κ₂ C₀.1 C₀.2.size)
        (S_base + C₀.1 * O.ov (κ₂ + C₀.1 + C₀.2.size)) ε_fe ch)
    (hG : let T := treeEncTimeMax hEnc G κ₂ C₀.1 C₀.2.size
      let maxQ := max (2 * treeCtLen hEnc G κ₂ C₀.1 C₀.2.size) (prfNumQueries T)
      let maxD := max (otpDepth T) (prfDepth T)
      (G.doublingGen κ₂).Secure (PRG.IsCircuitTest
        (S_base + C₀.1 * O.ov (κ₂ + C₀.1 + C₀.2.size) + 2 +
          maxQ * κ₂ * (maxD * complexity interpretation ⇑(G.doublingGen κ₂) + 1))) ε_ggm) :
    ∀ r, r < C₀.1 → ∀ pref : BitString C₀.1,
      let n := C₀.1
      let S_C := C₀.2.size
      let T := treeEncTimeMax hEnc G κ₂ n S_C
      let maxQ := max (2 * treeCtLen hEnc G κ₂ n S_C) (prfNumQueries T)
      let maxD := max (otpDepth T) (prfDepth T)
      let code₀ := toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₀)
      let code₁ := toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C₁)
      CircuitIndistinguishableAt (B.viewMax κ₂ n S_C)
        (S_base + (n - 1 - r) * O.ov (κ₂ + n + S_C))
        (((7 * 2 ^ r - 6 : ℕ) : ℝ≥0) * (ε_fe + ((maxD * maxQ : ℕ) : ℝ≥0) * ε_ggm))
        (subTreeViewDist hEnc G κ₂ n S_C r pref code₀)
        (subTreeViewDist hEnc G κ₂ n S_C r pref code₁) := by
  intro r
  induction r with
  | zero =>
    intro hr pref
    have hS : S_base + (C₀.1 - 1 - 0) * O.ov (κ₂ + C₀.1 + C₀.2.size) +
        O.ov (κ₂ + C₀.1 + C₀.2.size) ≤ S_base + C₀.1 * O.ov (κ₂ + C₀.1 + C₀.2.size) := by
      rw [Nat.sub_zero, Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hr]
    exact (subTreeViewDist_zero_ind O pref fun ch hch => (hFE ch hch).mono hS le_rfl).mono
      le_rfl (by simp)
  | succ r ih =>
    intro hr pref n S_C T maxQ maxD code₀ code₁
    let ov := O.ov (κ₂ + n + S_C)
    let S := S_base + (n - 1 - (r + 1)) * ov
    let hopErr : ℝ≥0 := ε_fe + ((maxD * maxQ : ℕ) : ℝ≥0) * ε_ggm
    have hSov : S + ov = S_base + (n - 1 - r) * ov := by
      dsimp only [S]
      rw [Nat.add_assoc, ← Nat.add_one_mul, show n - 1 - (r + 1) + 1 = n - 1 - r by omega]
    have hSfe : S + ov ≤ S_base + n * ov :=
      hSov.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right ov (by omega)) S_base)
    have hGsub {q d : ℕ} (hq : q ≤ maxQ) (hd : d ≤ maxD) : (G.doublingGen κ₂).Secure
        (PRG.IsCircuitTest (S + ov + 2 + q * κ₂ *
          (d * complexity interpretation ⇑(G.doublingGen κ₂) + 1))) ε_ggm :=
      hG.of_admissible fun _ ⟨f, hf, hA⟩ => ⟨f, hf.trans (by gcongr), hA⟩
    have hEsub {q d : ℕ} (hq : q ≤ maxQ) (hd : d ≤ maxD) :
        (d : ℝ≥0) * (q : ℝ≥0) * ε_ggm ≤ hopErr :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hd hq) zero_le)
        (le_add_of_nonneg_left zero_le)
    have hOG := hGsub (le_max_left _ _) (le_max_left _ _)
    have hPG := hGsub (le_max_right _ _) (le_max_right _ _)
    have hOE := hEsub (le_max_left _ _) (le_max_left _ _)
    have hPE := hEsub (le_max_right _ _) (le_max_right _ _)
    have hFeErr : ε_fe ≤ hopErr := le_add_of_nonneg_right zero_le
    have hFEs ch hch := (hFE ch hch).mono hSfe le_rfl
    have hCh (b : Bool) := (ih (by omega)
      (fun j => if j.val = n - 2 - r then b else pref j)).mono hSov.le le_rfl
    have h1 := (subTreeViewDist_ind_hybOtpDist O hκ hr pref code₀ hOG).symm.mono le_rfl hOE
    have h2 := (hybOtpDist_ind_hybTrapPrfDist O hκ hr C₀ C₁ rfl rfl pref code₀ false hFEs).mono
      le_rfl hFeErr
    have h3 := (hybTrapPrfDist_ind_hybChildrenDist O hκ hr pref code₀ hPG).mono le_rfl hPE
    have h4 := hybChildrenDist_lift_hop O hκ hr pref code₀ code₁ code₀ false (hCh false)
    have h5 := hybChildrenDist_lift_hop O hκ hr pref code₀ code₁ code₁ true (hCh true)
    have h6 := (hybTrapPrfDist_ind_hybChildrenDist O hκ hr pref code₁ hPG).symm.mono le_rfl hPE
    have h7 := (hybOtpDist_ind_hybTrapPrfDist O hκ hr C₀ C₁ rfl rfl pref code₁ true hFEs).mono
      le_rfl hFeErr
    have h8 := (subTreeViewDist_ind_hybOtpDist O hκ hr pref code₁ hOG).mono le_rfl hOE
    simp only [Bool.false_eq_true, ↓reduceIte] at h2 h4 h5 h7
    exact (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).mono
      le_rfl (tree_err_step r hopErr).le

/-- **Concrete `2^n`-step root hybrid theorem for `feToIOObf`**: transfers concrete `CompactPKFE`
indistinguishability on `TreeChallenge` and concrete `G.doublingGen` security at inner parameter
`innerSecParam κExp κ C₀.1` to `feToIOObf` on same-shape non-zero-arity circuits `(C₀, C₁)`. -/
theorem feToIOObf_ind_of_challenges {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {κExp κ S_top : ℕ} {ε_fe ε_ggm : ℝ≥0} {C₀ C₁ : BoolCircuit}
    (h0 : C₀.1 ≠ 0) (hshape : C₀.SameShape C₁)
    (hFE : ∀ ch, TreeChallenge hEnc G (innerSecParam κExp κ C₀.1) C₀ C₁ ch →
      E.IsINDAt (innerSecParam κExp κ C₀.1)
        (treeSizeMax hEnc G (innerSecParam κExp κ C₀.1) C₀.1 C₀.2.size)
        (B.pkfeMax (innerSecParam κExp κ C₀.1) C₀.1 C₀.2.size)
        (S_top + (C₀.1 + 1) * O.ov (innerSecParam κExp κ C₀.1 + C₀.1 + C₀.2.size)) ε_fe ch)
    (hG : let κ₂ := innerSecParam κExp κ C₀.1
      let T := treeEncTimeMax hEnc G κ₂ C₀.1 C₀.2.size
      let maxQ := max (2 * treeCtLen hEnc G κ₂ C₀.1 C₀.2.size) (prfNumQueries T)
      let maxD := max (otpDepth T) (prfDepth T)
      (G.doublingGen κ₂).Secure (PRG.IsCircuitTest
        (S_top + (C₀.1 + 1) * O.ov (κ₂ + C₀.1 + C₀.2.size) + 2 +
          maxQ * κ₂ * (maxD * complexity interpretation ⇑(G.doublingGen κ₂) + 1))) ε_ggm) :
    let n := C₀.1
    let S_C := C₀.2.size
    let κ₂ := innerSecParam κExp κ n
    let T := treeEncTimeMax hEnc G κ₂ n S_C
    let maxQ := max (2 * treeCtLen hEnc G κ₂ n S_C) (prfNumQueries T)
    let maxD := max (otpDepth T) (prfDepth T)
    CircuitIndistinguishableAt (obfWidthFor B κ₂ n S_C) S_top
      (((7 * 2 ^ n : ℕ) : ℝ≥0) * (ε_fe + ((maxD * maxQ : ℕ) : ℝ≥0) * ε_ggm))
      (ProbComp.eval (feToIOObf hEnc G κExp κ C₀))
      (ProbComp.eval (feToIOObf hEnc G κExp κ C₁)) := by
  rcases C₀, C₁, hshape with ⟨⟨n, c₀⟩, ⟨_, c₁⟩, rfl, hs⟩
  dsimp only at h0 hs hFE hG ⊢
  set κ₂ := innerSecParam κExp κ n
  rw [eval_feToIOObf_eq_map_subTreeView hEnc G κExp κ (C := ⟨n, c₀⟩) h0,
    eval_feToIOObf_eq_map_subTreeView hEnc G κExp κ (C := ⟨n, c₁⟩) h0]
  have hC1 := congrArg (fun s => (subTreeViewDist hEnc G κ₂ n s (n - 1) (fun _ => false)
    (toFixedBitString (encCircuitBound n s) (encCircuit 1 ⟨n, c₁⟩))).map
      (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n s))) hs
  rw [← hC1]
  have hS : S_top + O.ov (κ₂ + n + c₀.size) + n * O.ov (κ₂ + n + c₀.size) =
      S_top + (n + 1) * O.ov (κ₂ + n + c₀.size) := by ring
  have hroot := subTreeViewDist_ind O (S_base := S_top + O.ov (κ₂ + n + c₀.size))
    (one_le_innerSecParam κExp κ n) (hS.symm ▸ hFE) (hS.symm ▸ hG) (n - 1)
    (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) (fun _ => false)
  simp only [Nat.sub_self, zero_mul, add_zero] at hroot
  have hlen (code : BitString (codeLen n c₀.size)) w
      (hw : w ∈ (subTreeViewDist hEnc G κ₂ n c₀.size (n - 1) (fun _ => false) code).support) :
      (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n c₀.size) w).length ≤
        obfWidthFor B κ₂ n c₀.size :=
    have hwB := length_mem_support_subTreeViewDist B (Nat.sub_le n 1) (fun _ => false) code hw
    let ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    hv ▸ length_treeProgOfSubTreeView_le B v (hv.symm ▸ hwB)
  refine (O.top_transfer κ₂ n c₀.size S_top _ _ _ (hlen _) (hlen _) hroot).mono le_rfl ?_
  have hle : 7 * 2 ^ (n - 1) - 6 ≤ 7 * 2 ^ n :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (by omega)))
  gcongr

/-! ### Asymptotic complexity leveraging and contrapositive extraction -/

private theorem length_feToIOObf_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (κExp κ : ℕ) (C : BoolCircuit)
    {P : List Bool} (hP : P ∈ (ProbComp.eval (feToIOObf hEnc G κExp κ C)).support) :
    P.length ≤ obfWidthFor B (innerSecParam κExp κ C.1) C.1 C.2.size := by
  by_cases h0 : C.1 = 0
  · simp only [feToIOObf, h0, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    subst hP
    enc_len [encTreeProgram_apply, encTreeProgramFields, obfWidthFor]
  · rw [eval_feToIOObf_eq_map_subTreeView hEnc G κExp κ h0, PMF.mem_support_map_iff] at hP
    obtain ⟨w, hw, rfl⟩ := hP
    have hwB := length_mem_support_subTreeViewDist B (by omega) _ _ hw
    simp only [subTreeViewDist, PMF.mem_support_map_iff] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact length_treeProgOfSubTreeView_le B v hwB

private theorem leveraging_size_le {u m extra : ℕ} (hu : 2 ≤ u) (hm : m ≤ u)
    (hex : extra ≤ 2 ^ u) : 2 ^ m + extra + 2 ≤ 2 ^ (5 * u) := by
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
  have h2u := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ u)
  exact (by omega : 2 ^ m + extra + 2 ≤ 2 ^ 2 * 2 ^ u).trans
    (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega))

private theorem leveraging_adv_le {u m n loss : ℕ} (hu : 2 ≤ u) (hm : m ≤ u) (hn : n ≤ u)
    (hlo : loss ≤ 2 ^ u) :
    ((7 * 2 ^ n : ℕ) : ℝ≥0) * ((loss : ℝ≥0) * ((2 : ℝ≥0) ^ (5 * u))⁻¹) ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
  have hprod : 7 * 2 ^ n * loss ≤ 2 ^ (5 * u - m) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 7 ≤ 2 ^ 3)
      (Nat.pow_le_pow_right (by omega) hn)) hlo).trans
      (by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (show ((7 * 2 ^ n : ℕ) : ℝ≥0) * loss ≤ (2 : ℝ≥0) ^ (5 * u - m) by exact_mod_cast hprod)
    (by positivity)).trans_eq (by
      rw [show (2 : ℝ≥0) ^ (5 * u) = (2 : ℝ≥0) ^ (5 * u - m) * (2 : ℝ≥0) ^ m by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul])

private def treeEnvBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime} {G : PRG.NC0PRGFamily}
    {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B) (κExp cS dS v : ℕ) : ℕ :=
  let argU := v ^ κExp + v + cS * (v + 1) ^ dS
  let maxQU := 4 * B.poly argU + 4
  (v + 1) * O.ov argU + 2 +
    maxQU * v ^ κExp * (maxQU * (2 * v ^ κExp * (5 * 2 ^ G.locality)) + 1) +
    (1 + maxQU * maxQU)

private def treeChallengeEncBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (u : ℕ) : ℕ :=
  let msgB := nodeMsgLen u u u
  let outB := 4 * B.poly u + 4
  B.poly u + (2 * outB + 1 + (2 * msgB + 1 +
    (2 * B.poly u * (23 + 8 * (msgB + B.poly u)) + 1 + outB * (2 * (msgB + B.poly u) + 1))))

private def dummyFEChallenge : FEChallenge :=
  ⟨⟨0, 0, Circuit.wiring signature Fin.elim0⟩, [], []⟩

private theorem TreeChallenge.polynomiallyBounded_enc {E : CompactPKFE}
    {hEnc : E.HasSublinearEncTime} {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G)
    {κExp cS dS : ℕ} (hκExp : 1 ≤ κExp) {C₀ C₁ : ℕ → BoolCircuit}
    (hS : ∀ κ, (C₀ κ).2.size ≤ cS * (κ + 1) ^ dS) (sizeB : ℕ → ℕ) (ch : ℕ → FEChallenge)
    (hspec : ∀ k, (∃ κ, innerSecParam κExp κ (C₀ κ).1 = k ∧
        sizeB k = treeSizeMax hEnc G k (C₀ κ).1 (C₀ κ).2.size ∧
        TreeChallenge hEnc G k (C₀ κ) (C₁ κ) (ch k)) ∨
      (sizeB k = 0 ∧ ch k = dummyFEChallenge)) :
    PolynomiallyBounded (fun k => sizeB k + (encMultiBoolCircuit (ch k).circuit).length) := by
  refine PolynomiallyBounded.mono_of_le
    (g := fun k => treeChallengeEncBound B (k + k + cS * (k + 1) ^ dS) + 10) (by
      have := B.poly_pb
      dsimp only [treeChallengeEncBound, nodeMsgLen, codeLen, encCircuitBound]
      fun_prop) fun k => ?_
  rcases hspec k with ⟨κ, hkEq, hszEq, hch⟩ | ⟨hszEq, hchEq⟩
  · have hle : max κ (C₀ κ).1 ≤ k :=
      hkEq ▸ (by omega : max κ (C₀ κ).1 ≤ (C₀ κ).1 + κ + 1).trans (Nat.le_self_pow (by omega) _)
    have hSle : (C₀ κ).2.size ≤ cS * (k + 1) ^ dS :=
      (hS κ).trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS))
    exact hszEq ▸ (hch.encLength_le B (by omega)).trans (Nat.le_add_right _ 10)
  · have h0 := length_encMultiBoolCircuit_le dummyFEChallenge.circuit
    simp only [hszEq, hchEq, dummyFEChallenge, Circuit.size_wiring] at h0 ⊢
    omega

private def GoodEnv {E : CompactPKFE} {hEnc : E.HasSublinearEncTime} {G : PRG.NC0PRGFamily}
    {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    (dFE κExp cS dS κ : ℕ) (C₀ : BoolCircuit) : Prop :=
  let u := C₀.1 + κ + 1
  let κ₂ := innerSecParam κExp κ C₀.1
  1 ≤ κ ∧ (5 * u) ^ dFE ≤ κ₂ ∧ treeEnvBound O κExp cS dS u ≤ 2 ^ u ∧
    (G.doublingGen κ₂).Secure (PRG.IsCircuitTest (2 ^ (5 * u))) (((2 : ℝ≥0) ^ (5 * u))⁻¹)

private theorem exists_bad_challenge_of_env {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {dFE κExp cS dS κ m : ℕ} {C₀ C₁ : BoolCircuit} (hshape : C₀.SameShape C₁)
    (heq : C₀.FuncEquiv C₁) (hS : C₀.2.size ≤ cS * (κ + 1) ^ dS) (hm : m ≤ κ)
    (hGenv : GoodEnv O dFE κExp cS dS κ C₀)
    (hFail : ¬ CircuitIndistinguishableAt
      (obfWidthFor B (innerSecParam κExp κ C₀.1) C₀.1 C₀.2.size) (2 ^ m) (((2 : ℝ≥0) ^ m)⁻¹)
      (ProbComp.eval (feToIOObf hEnc G κExp κ C₀))
      (ProbComp.eval (feToIOObf hEnc G κExp κ C₁))) :
    1 ≤ C₀.1 ∧ ∃ ch : FEChallenge,
      TreeChallenge hEnc G (innerSecParam κExp κ C₀.1) C₀ C₁ ch ∧
      2 ^ m + (C₀.1 + 1) * O.ov (innerSecParam κExp κ C₀.1 + C₀.1 + C₀.2.size) + 2 ≤
        2 ^ (5 * (C₀.1 + κ + 1)) ∧
      ¬ E.IsINDAt (innerSecParam κExp κ C₀.1)
          (treeSizeMax hEnc G (innerSecParam κExp κ C₀.1) C₀.1 C₀.2.size)
          (B.pkfeMax (innerSecParam κExp κ C₀.1) C₀.1 C₀.2.size)
          (2 ^ m + (C₀.1 + 1) * O.ov (innerSecParam κExp κ C₀.1 + C₀.1 + C₀.2.size))
          (((2 : ℝ≥0) ^ (5 * (C₀.1 + κ + 1)))⁻¹) ch := by
  obtain ⟨hκ1, -, hEnv, hGκ⟩ := hGenv
  have h0 : C₀.1 ≠ 0 := fun hz =>
    hFail (feToIOObf_zero_eq_of_funcEquiv hEnc G κExp κ hz heq ▸
      CircuitIndistinguishableAt.refl fun P hP => length_feToIOObf_le B κExp κ C₀ hP)
  set u := C₀.1 + κ + 1
  set κ₂ := innerSecParam κExp κ C₀.1
  set T := treeEncTimeMax hEnc G κ₂ C₀.1 C₀.2.size
  set maxQ := max (2 * treeCtLen hEnc G κ₂ C₀.1 C₀.2.size) (prfNumQueries T)
  set maxD := max (otpDepth T) (prfDepth T)
  have harg : κ₂ + C₀.1 + C₀.2.size ≤ u ^ κExp + u + cS * (u + 1) ^ dS :=
    Nat.add_le_add (Nat.add_le_add le_rfl (by omega))
      (hS.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS)))
  have hT := (B.encTime_le κ₂ C₀.1 C₀.2.size).trans (B.poly_mono harg)
  have ⟨hQ, hD⟩ : maxQ ≤ 4 * B.poly (u ^ κExp + u + cS * (u + 1) ^ dS) + 4 ∧
      maxD ≤ 4 * B.poly (u ^ κExp + u + cS * (u + 1) ^ dS) + 4 := by
    have := Nat.clog_le_self 2 (2 * (2 * T + 1) + 1)
    have := Nat.clog_le_self 2 (prfNumQueries T + 1)
    simp only [maxQ, maxD, otpDepth, prfDepth, treeCtLen, prfNumQueries] at *
    omega
  have hm1 := Nat.mul_le_mul (by omega : C₀.1 + 1 ≤ u + 1) (O.ov_mono harg)
  have hm2 : maxQ * κ₂ * (maxD * complexity interpretation ⇑(G.doublingGen κ₂) + 1) ≤
      (4 * B.poly (u ^ κExp + u + cS * (u + 1) ^ dS) + 4) * u ^ κExp *
        ((4 * B.poly (u ^ κExp + u + cS * (u + 1) ^ dS) + 4) *
          (2 * u ^ κExp * (5 * 2 ^ G.locality)) + 1) := by
    have := G.complexity_doublingGen_le κ₂
    dsimp only [κ₂, innerSecParam] at this ⊢
    gcongr
  have hm3 := Nat.mul_le_mul hD hQ
  simp only [treeEnvBound] at hEnv
  have hsz := leveraging_size_le (u := u) (m := m) (by omega) (by omega)
    (extra := (C₀.1 + 1) * O.ov (κ₂ + C₀.1 + C₀.2.size) + 2 +
      maxQ * κ₂ * (maxD * complexity interpretation ⇑(G.doublingGen κ₂) + 1)) (by omega)
  have hadv := leveraging_adv_le (u := u) (m := m) (n := C₀.1) (by omega) (by omega) (by omega)
    (loss := 1 + maxD * maxQ) (by omega)
  refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
  by_contra hAll
  push Not at hAll
  dsimp only [κ₂, T, maxQ, maxD, u] at hsz hAll hGκ
  exact hFail ((feToIOObf_ind_of_challenges O h0 hshape (fun ch hch => hAll ch hch (by omega))
    (hGκ.of_admissible fun _ ⟨f, hf, hA⟩ => ⟨f, hf.trans (by omega), hA⟩)).mono le_rfl (by
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hadv))

private theorem pb_treeEnvBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    (κExp cS dS : ℕ) : PolynomiallyBounded (treeEnvBound O κExp cS dS) := by
  have := B.poly_pb
  have := O.ov_pb
  unfold treeEnvBound
  dsimp only
  fun_prop

private theorem pb_obfWidthFor {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κExp : ℕ} {C₀ : ℕ → BoolCircuit}
    (hC₀ : PolynomiallyBounded fun κ => (encCircuit 1 (C₀ κ)).length) :
    PolynomiallyBounded fun κ =>
      obfWidthFor B (innerSecParam κExp κ (C₀ κ).1) (C₀ κ).1 (C₀ κ).2.size := by
  have hnPB : PolynomiallyBounded fun κ => (C₀ κ).1 :=
    hC₀.mono_of_le fun κ => le_length_encCircuit (C₀ κ)
  have hSPB : PolynomiallyBounded fun κ => (C₀ κ).2.size :=
    hC₀.mono_of_le fun κ => Circuit.size_le_length_encCircuit (σ := signature) encOp (C₀ κ)
  have := B.poly_pb
  refine PolynomiallyBounded.mono_of_le (g := fun κ => 22 + 2 * innerSecParam κExp κ (C₀ κ).1 +
    5 * B.poly (innerSecParam κExp κ (C₀ κ).1 + (C₀ κ).1 + (C₀ κ).2.size)) (by
      unfold innerSecParam
      fun_prop) fun κ => ?_
  have := B.encTime_le (innerSecParam κExp κ (C₀ κ).1) (C₀ κ).1 (C₀ κ).2.size
  have := B.viewMax_le (innerSecParam κExp κ (C₀ κ).1) (C₀ κ).1 (C₀ κ).2.size
  simp only [obfWidthFor, treeCtLen]
  omega

private theorem eventually_good_env {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {B : TreeWidthData E hEnc G} (O : TreeHopOverheads E hEnc G B)
    {dFE dPRG κExp cS dS : ℕ} (hκFE : dFE < κExp) (hκPRG : dPRG < κExp)
    (hG : PRG.IsSubexponentiallySecure G.doublingGen dPRG) (C₀ : ℕ → BoolCircuit) :
    ∀ᶠ κ in atTop, GoodEnv O dFE κExp cS dS κ (C₀ κ) := by
  have hu : Tendsto (fun κ => (C₀ κ).1 + κ + 1) atTop atTop :=
    tendsto_atTop_mono (fun κ => (Nat.le_add_left κ _).trans (Nat.le_add_right _ 1)) tendsto_id
  have hκ₂ : Tendsto (fun κ => innerSecParam κExp κ (C₀ κ).1) atTop atTop :=
    (tendsto_pow_atTop (by omega : κExp ≠ 0)).comp hu
  have hExp : ∀ᶠ v in atTop, treeEnvBound O κExp cS dS v ≤ 2 ^ v := by
    simpa only [Nat.div_one] using
      (pb_treeEnvBound O κExp cS dS).subexponentiallyBounded.eventually_le_two_pow_div 1 Nat.one_pos
  filter_upwards [eventually_ge_atTop 1,
    hκ₂.eventually (Cslib.ForMathlib.Nat.eventually_mul_add_pow_le dFE 5 0),
    hκ₂.eventually (Cslib.ForMathlib.Nat.eventually_mul_add_pow_le dPRG 5 0),
    hu.eventually hExp, hκ₂.eventually hG] with κ hκ1 hshFE hshPRG hpoly hGκ
  have hu1 : 1 ≤ (C₀ κ).1 + κ + 1 := Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨hκ1, by simpa only [add_zero] using hshFE _ (Nat.pow_le_pow_right hu1 (by omega)),
    hpoly, hGκ _ (by simpa only [add_zero] using hshPRG _ (Nat.pow_le_pow_right hu1 (by omega)))⟩

/-- **Asymptotic sub-exponential security of `feToIOObf`** for any leveraging exponent `κExp`
strictly exceeding both the `CompactPKFE` and `NC⁰` PRG reciprocal exponents. Passing an explicit
sub-exponentially secure `NC⁰` PRG (`G.doublingGen`) alongside `CompactPKFE` strengthens the
PKFE-only hypothesis of JLS21 Theorem 5.4 (`arXiv:2008.09317v1`, pp. 21-22) / AJ15 / BV15 (left
open), while matching the combined hypothesis budget of JLS21 Theorem 5.5. -/
theorem feToIOObf_subExp_of_exp {E : CompactPKFE} (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) {dFE dPRG κExp : ℕ}
    (hκFE : dFE < κExp) (hκPRG : dPRG < κExp)
    (hFE : ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge),
      PolynomiallyBounded (fun k => sizeBound k + (encMultiBoolCircuit (ch k).circuit).length) →
      (∀ k, (ch k).Admissible (sizeBound k)) →
      ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishableWithExp dFE width
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₀)
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₁))
    (hG : PRG.IsSubexponentiallySecure G.doublingGen dPRG)
    {C₀ C₁ : ℕ → BoolCircuit}
    (hC₀ : PolynomiallyBounded fun κ => (encCircuit 1 (C₀ κ)).length)
    (hShape : ∀ κ, (C₀ κ).SameShape (C₁ κ))
    (hEq : ∀ κ, (C₀ κ).FuncEquiv (C₁ κ)) :
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      SubExpCircuitIndistinguishableWithExp 1 width
        (fun κ => ProbComp.eval (feToIOObf hEnc G κExp κ (C₀ κ)))
        (fun κ => ProbComp.eval (feToIOObf hEnc G κExp κ (C₁ κ))) := by
  classical
  let B := Classical.choice (exists_treeWidthData hPPT hEnc G)
  let O := Classical.choice (exists_treeHopOverheads hPPT hEnc G B)
  let κ₂ (κ : ℕ) := innerSecParam κExp κ (C₀ κ).1
  obtain ⟨cS, dS, hSc⟩ := polynomiallyBounded_iff_le.mp
    (hC₀.mono_of_le fun κ => Circuit.size_le_length_encCircuit (σ := signature) encOp (C₀ κ))
  refine ⟨fun κ => obfWidthFor B (κ₂ κ) (C₀ κ).1 (C₀ κ).2.size, pb_obfWidthFor B hC₀, Nat.one_pos,
    fun κ P hP => length_feToIOObf_le B κExp κ (C₀ κ) hP,
    fun κ P hP => (length_feToIOObf_le B κExp κ (C₁ κ) hP).trans_eq (by
      simp only [κ₂, (hShape κ).1, (hShape κ).2]), ?_⟩
  by_contra hNotEv
  let Bad (κ : ℕ) : Prop := GoodEnv O dFE κExp cS dS κ (C₀ κ) ∧
    ∃ m ≤ κ, ¬ CircuitIndistinguishableAt (obfWidthFor B (κ₂ κ) (C₀ κ).1 (C₀ κ).2.size)
      (2 ^ m) (((2 : ℝ≥0) ^ m)⁻¹) (ProbComp.eval (feToIOObf hEnc G κExp κ (C₀ κ)))
      (ProbComp.eval (feToIOObf hEnc G κExp κ (C₁ κ)))
  have hFreq : ∃ᶠ κ in atTop, Bad κ :=
    ((Filter.not_eventually.mp hNotEv).and_eventually
      (eventually_good_env O hκFE hκPRG hG C₀)).mono fun κ ⟨hf, hg⟩ =>
      ⟨hg, by simpa only [pow_one, not_forall, exists_prop] using hf⟩
  have hBadEx (κ : ℕ) (hB : Bad κ) := exists_bad_challenge_of_env O (hShape κ) (hEq κ) (hSc κ)
    hB.2.choose_spec.1 hB.1 hB.2.choose_spec.2
  let HasBad (k : ℕ) : Prop := ∃ κ, Bad κ ∧ κ₂ κ = k
  let sizeB (k : ℕ) :=
    if h : HasBad k then treeSizeMax hEnc G k (C₀ h.choose).1 (C₀ h.choose).2.size else 0
  let chSeq (k : ℕ) :=
    if h : HasBad k then (hBadEx h.choose h.choose_spec.1).2.choose else dummyFEChallenge
  have hPick (k : ℕ) (h : HasBad k) : TreeChallenge hEnc G k (C₀ h.choose) (C₁ h.choose) (chSeq k) ∧
      (chSeq k).Admissible (sizeB k) := by
    have hs := (hBadEx h.choose h.choose_spec.1).2.choose_spec.1
    simpa only [sizeB, chSeq, dite_eq_left h] using
      h.choose_spec.2.subst (motive := fun k' =>
        TreeChallenge hEnc G k' (C₀ h.choose) (C₁ h.choose) _ ∧
        FEChallenge.Admissible (treeSizeMax hEnc G k' (C₀ h.choose).1 (C₀ h.choose).2.size) _)
        ⟨hs, hs.admissible (hBadEx h.choose h.choose_spec.1).1 (hShape _) (hEq _)⟩
  obtain ⟨wFE, -, -, -, -, hFEev⟩ := hFE sizeB chSeq
    (TreeChallenge.polynomiallyBounded_enc B (by omega : 1 ≤ κExp) (C₁ := C₁) hSc sizeB chSeq
      fun k => if h : HasBad k then Or.inl ⟨_, h.choose_spec.2, dite_eq_left h, (hPick k h).1⟩
        else Or.inr ⟨dite_eq_right h, dite_eq_right h⟩)
    (fun k => if h : HasBad k then (hPick k h).2 else by
      simp only [sizeB, chSeq, dite_eq_right h, dummyFEChallenge]
      exact ⟨le_rfl, rfl, rfl, rfl⟩)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hFEev
  obtain ⟨κ₀, hκ₀N, hκ₀Bad⟩ := Filter.frequently_atTop.mp hFreq N
  have hHas : HasBad (κ₂ κ₀) := ⟨κ₀, hκ₀Bad, rfl⟩
  have hIND := hHas.choose_spec.2.symm.subst (motive := fun k' => E.IsINDAt k'
      (treeSizeMax hEnc G k' (C₀ hHas.choose).1 (C₀ hHas.choose).2.size) (wFE (κ₂ κ₀))
      (2 ^ (5 * ((C₀ hHas.choose).1 + hHas.choose + 1)))
      (((2 : ℝ≥0) ^ (5 * ((C₀ hHas.choose).1 + hHas.choose + 1)))⁻¹) _) (by
    simpa only [CompactPKFE.IsINDAt, sizeB, chSeq, dite_eq_left hHas] using
      hN (κ₂ κ₀) (hκ₀N.trans (((Nat.le_add_left κ₀ _).trans (Nat.le_add_right _ 1)).trans
        (Nat.le_self_pow (by omega : κExp ≠ 0) _))) _
        (hHas.choose_spec.1.1.2.1.trans_eq hHas.choose_spec.2))
  obtain ⟨hTr, hSz, hNot⟩ := (hBadEx hHas.choose hHas.choose_spec.1).2.choose_spec
  exact hNot (CircuitIndistinguishableAt.switch_width
    (B.pkfeView_le _ _ _ _ _ hTr.shape.1 hTr.shape.2.1 hTr.shape.2.2.1 hTr.shape.2.2.2.1)
    (B.pkfeView_le _ _ _ _ _ hTr.shape.1 hTr.shape.2.1 hTr.shape.2.2.1 hTr.shape.2.2.2.2)
    (hIND.mono hSz le_rfl))

end Cslib.Crypto.Obfuscation.FEToIO
