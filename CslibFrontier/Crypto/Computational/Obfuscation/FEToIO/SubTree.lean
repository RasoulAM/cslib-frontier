/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Tree
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Suffix tree views, GGM multi-query uniformity, and PPT postprocessing for `FEToIO`

Provides the recursive suffix decomposition of the depth-`n` binary `CompactPKFE` evaluation tree
(`SubTreeView`, `subTreeKeys`, `subTreeView`), uniform polynomial width bounds across all tree
levels (`TreeWidthData`), concrete multi-query GGM uniformity against De Morgan circuits
(`circuitIndistinguishableAt_ggmMultiQuery_uniform`), uniform projection laws for trapdoor OTP
masks and normal-mode PRF slices, and a reusable strict-PPT postprocessing theorem for
`Cslib.Crypto.CircuitIndistinguishableAt`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.SubTreeView`, `encSubTreeView`, `decSubTreeView`: suffix tree
  view `(mpk, ct, nodeSks, leafSk)` and its framed binary encoding/decoding.
* `Cslib.Crypto.Obfuscation.FEToIO.subTreeKeys`, `subTreeView`, `subTreeViewDist`,
  `treeProgOfSubTreeView`: recursive bottom-up tree distribution matching `feToIOObf`.
* `Cslib.Crypto.Obfuscation.FEToIO.TreeWidthData`: uniform polynomial length bounds for master
  keys, function secret keys, ciphertexts, circuit encodings, and suffix/PK-FE views.
* `Cslib.Crypto.Obfuscation.FEToIO.extractOtpMask`, `xorList`: word-level OTP mask projection and
  fixed-length bitwise XOR.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.decSubTreeView_encSubTreeView`,
  `computableInPolyTime_decSubTreeView`: lossless decoding and polynomial-time decodability.
* `Cslib.Crypto.Obfuscation.FEToIO.eval_feToIOObf_eq_map_subTreeView`: exact distributional
  equivalence between `feToIOObf` and `subTreeViewDist` mapped through `treeProgOfSubTreeView`.
* `Cslib.Crypto.Obfuscation.FEToIO.exists_treeWidthData`: every uniform strict-PPT
  sublinear-encryption-time `CompactPKFE` admits uniform polynomial `TreeWidthData`.
* `Cslib.Crypto.Obfuscation.FEToIO.circuitIndistinguishableAt_ggmMultiQuery_uniform`: injective
  `Q`-query GGM expansion is concretely circuit-indistinguishable from `BitString.uniformList`.
* `Cslib.Crypto.Obfuscation.FEToIO.uniformList_map_otpMask_xor`,
  `uniformList_bind_prfSlices`: exact uniform projection laws for OTP masks and PRF child slices.
* `Cslib.Crypto.Obfuscation.FEToIO.exists_ppt_postprocess_circuitIndistinguishableAt`,
  `exists_polyTime_postprocess_circuitIndistinguishableAt`: reusable PPT and deterministic
  polynomial-time postprocessing transfers for `CircuitIndistinguishableAt`.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986], Sec. 3.2.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.4.
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `ac171fabdf40925be260658ddd070ad34829406d`), including
  `CslibFrontier/Probability/PMF/Bind.lean` (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth,
  Samuel Schlesinger), `CslibFrontier/Probability/Uniform.lean` (Karn Seth, Samuel Schlesinger),
  and `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.GGM
open Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped NNReal

/-! ### `SubTreeView` encoding, decoding, and recursive tree distribution -/

/-- Suffix view of the depth-`n` binary `CompactPKFE` evaluation tree starting at height `r` above
the leaf (`level = n - 1 - r`). -/
structure SubTreeView where
  /-- Master public key `mpk_level` at the root of this suffix subtree. -/
  mpk : List Bool
  /-- Ciphertext encrypted under `mpk_level`. -/
  ct : List Bool
  /-- Internal-level function secret keys `[sk_level, ..., sk_{n-2}]`. -/
  nodeSks : List (List Bool)
  /-- Leaf-level function secret key `sk_{n-1}`. -/
  leafSk : List Bool

/-- Framed binary encoding of `SubTreeView`. -/
enc_structure encSubTreeView : SubTreeView where
  mpk : encBits, ct : encBits, nodeSks : (encList encBits), leafSk : encBits

/-- Total decoder inverting `encSubTreeView`. -/
@[expose] def decSubTreeView (bs : List Bool) : SubTreeView :=
  let r1 := dropDelimited bs
  let r2 := dropDelimited r1
  ⟨undelimit bs, undelimit r1, frames (undelimit r2), dropDelimited r2⟩

/-- `decSubTreeView` is a left inverse to `encSubTreeView`. -/
@[scoped grind =]
theorem decSubTreeView_encSubTreeView (v : SubTreeView) :
    decSubTreeView (encSubTreeView v) = v := by
  rcases v with ⟨mpk, ct, nsk, lsk⟩
  simp [decSubTreeView, encSubTreeView_apply, encSubTreeViewFields,
    Turing.MultiTapeTM.encProd_apply, frames_encList]

/-- `decSubTreeView` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_decSubTreeView :
    ComputableInPolyTime decSubTreeView encBits encSubTreeView := by
  unfold decSubTreeView
  exact encSubTreeView_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_frames.comp (by polytime)) (by polytime)

/-- Recursive suffix of `CompactPKFE` master keys and function keys from height `r` down to the
leaf (`level = n - 1 - r`, returning `(kp_level, [sk_level, ..., sk_{n-2}], leafSk)`). -/
@[expose] noncomputable def subTreeKeys {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) :
    ℕ → ProbComp (MasterKeyPair × List (List Bool) × List Bool)
  | 0 => do
      let kp ← E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C)
      let leafSk ← E.keyGen κ₂ kp.msk (leafMultiCircuit n S_C κ₂)
      return (kp, [], leafSk)
  | r + 1 => do
      let (kpNext, nextSks, leafSk) ← subTreeKeys hEnc G κ₂ n S_C r
      let kp ← E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C)
      let T := treeEncTimeMax hEnc G κ₂ n S_C
      let ctLen := treeCtLen hEnc G κ₂ n S_C
      let trap ← BitString.sampleList (2 * ctLen)
      let sk ← E.keyGen κ₂ kp.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r) T
        kpNext.mpk (BitString.ofList (2 * ctLen) trap))
      return (kp, sk :: nextSks, leafSk)

/-- Suffix tree view at height `r` above the leaf encrypting `normalPlaintext pref code seed`
under the level's master public key. -/
@[expose] noncomputable def subTreeView {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (r : ℕ) (pref : BitString n)
    (code : BitString (codeLen n S_C)) : ProbComp SubTreeView := do
  let (kp, nodeSks, leafSk) ← subTreeKeys hEnc G κ₂ n S_C r
  let seed ← BitString.sampleList κ₂
  let ct ← E.enc κ₂ kp.mpk
    (encodeNodePlaintext (normalPlaintext pref code (BitString.ofList κ₂ seed)))
  return ⟨kp.mpk, ct, nodeSks, leafSk⟩

/-- Encoded word distribution of `subTreeView`. -/
@[expose] noncomputable def subTreeViewDist {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) (r : ℕ) (pref : BitString n)
    (code : BitString (codeLen n S_C)) : PMF (List Bool) :=
  (ProbComp.eval (subTreeView hEnc G κ₂ n S_C r pref code)).map encSubTreeView

/-- Deterministic projection turning an encoded root `SubTreeView` into an encoded `TreeProgram`. -/
@[expose] def treeProgOfSubTreeView (κ₂ ctLen : ℕ) (vWord : List Bool) : List Bool :=
  let v := decSubTreeView vWord
  encTreeProgram ⟨false, false, κ₂, ctLen, v.ct, v.nodeSks, v.leafSk⟩

private theorem mapM_range_succ_eq {α : Type*} (m : ℕ) (f : ℕ → ProbComp α) :
    ProbComp.eval ((List.range (m + 1)).mapM f) =
      (ProbComp.eval (f 0)).bind fun a =>
        ((ProbComp.eval ((List.range m).mapM fun i => f (i + 1))).map (a :: ·)) := by
  rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  simp only [pmf_norm, Function.comp_def, PMF.map]

private theorem pmf_bind_comm_two {α β γ δ ε : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (s : PMF δ) (f : α → β → γ → δ → PMF ε) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => f a b c d) =
    (r.bind fun c => s.bind fun d => p.bind fun a => q.bind fun b => f a b c d) := by
  have h1 (a : α) : (q.bind fun b => r.bind fun c => s.bind fun d => f a b c d) =
      r.bind fun c => s.bind fun d => q.bind fun b => f a b c d := by
    rw [PMF.bind_comm q r]
    exact PMF.bind_congr_on_support r _ _ fun c _ => PMF.bind_comm q s _
  simp_rw [h1]
  rw [PMF.bind_comm p r]
  exact PMF.bind_congr_on_support r _ _ fun c _ => PMF.bind_comm p s _

private theorem eval_range_keys_eq_subTreeKeys {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ n S_C : ℕ) :
    ∀ r, r < n →
      ProbComp.eval (do
        let kps ← (List.range (r + 1)).mapM fun _ =>
          E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C)
        let traps ← (List.range r).mapM fun _ =>
          BitString.sampleList (2 * treeCtLen hEnc G κ₂ n S_C)
        let nodeSks ← (List.range r).mapM fun i =>
          E.keyGen κ₂ (kps.getD i ⟨[], []⟩).msk
            (nodeMultiCircuit hEnc G κ₂ n S_C ((n - 1 - r) + i) (treeEncTimeMax hEnc G κ₂ n S_C)
              (kps.getD (i + 1) ⟨[], []⟩).mpk
              (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) (traps.getD i [])))
        let leafSk ← E.keyGen κ₂ (kps.getD r ⟨[], []⟩).msk (leafMultiCircuit n S_C κ₂)
        return (kps.getD 0 ⟨[], []⟩, nodeSks, leafSk)) =
      ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)
  | 0, _ => by
      simp [subTreeKeys, List.range_succ_eq_map, pmf_norm]
  | r + 1, hr => by
      let setupP := E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C)
      let trapP := BitString.sampleList (2 * treeCtLen hEnc G κ₂ n S_C)
      have h1 := mapM_range_succ_eq (r + 1) (fun _ => setupP)
      have h2 := mapM_range_succ_eq r (fun _ => trapP)
      have ih := eval_range_keys_eq_subTreeKeys hEnc G κ₂ n S_C r (by omega)
      simp only [subTreeKeys, ProbComp.eval_bind, ProbComp.eval_pure] at ih ⊢
      rw [← ih, h1, PMF.bind_bind]
      simp only [pmf_norm]
      rw [PMF.bind_comm (ProbComp.eval setupP)]
      refine PMF.bind_congr_on_support _ _ _ fun kps _ => ?_
      rw [PMF.bind_comm (ProbComp.eval setupP), h2, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm (ProbComp.eval trapP)]
      refine PMF.bind_congr_on_support _ _ _ fun traps _ => ?_
      rw [PMF.bind_comm (ProbComp.eval trapP)]
      let sksD := ProbComp.eval ((List.range r).mapM fun i =>
        E.keyGen κ₂ (kps.getD i ⟨[], []⟩).msk
          (nodeMultiCircuit hEnc G κ₂ n S_C (n - 1 - r + i)
            (treeEncTimeMax hEnc G κ₂ n S_C) (kps.getD (i + 1) ⟨[], []⟩).mpk
            (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) (traps.getD i []))))
      let leafD := ProbComp.eval (E.keyGen κ₂ (kps.getD r ⟨[], []⟩).msk (leafMultiCircuit n S_C κ₂))
      have hbody (kp0 : MasterKeyPair) (trap0 : List Bool) :
          ProbComp.eval ((List.range (r + 1)).mapM fun i =>
            E.keyGen κ₂ ((kp0 :: kps).getD i ⟨[], []⟩).msk
              (nodeMultiCircuit hEnc G κ₂ n S_C (n - 1 - (r + 1) + i)
                (treeEncTimeMax hEnc G κ₂ n S_C)
                ((kp0 :: kps).getD (i + 1) ⟨[], []⟩).mpk
                (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) ((trap0 :: traps).getD i [])))) =
          (ProbComp.eval (E.keyGen κ₂ kp0.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r)
            (treeEncTimeMax hEnc G κ₂ n S_C) (kps.getD 0 ⟨[], []⟩).mpk
            (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) trap0)))).bind
            (fun sk0 => sksD.map (sk0 :: ·)) := by
        rw [mapM_range_succ_eq r]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero, sksD,
          show n - 1 - (r + 1) = n - 2 - r by omega,
          show ∀ i, n - 2 - r + (i + 1) = (n - 1 - r) + i from fun i => by omega]
      simp_rw [hbody, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.getD_cons_zero,
        List.getD_cons_succ]
      have hinner (kp0 : MasterKeyPair) (trap0 : List Bool) :
          (ProbComp.eval (E.keyGen κ₂ kp0.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r)
              (treeEncTimeMax hEnc G κ₂ n S_C) (kps.getD 0 ⟨[], []⟩).mpk
              (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) trap0)))).bind
            (fun sk0 => sksD.bind fun sks => leafD.bind fun leafSk =>
              PMF.pure (kp0, sk0 :: sks, leafSk)) =
          sksD.bind fun sks => leafD.bind fun leafSk =>
            (ProbComp.eval (E.keyGen κ₂ kp0.msk (nodeMultiCircuit hEnc G κ₂ n S_C (n - 2 - r)
              (treeEncTimeMax hEnc G κ₂ n S_C) (kps.getD 0 ⟨[], []⟩).mpk
              (BitString.ofList (2 * treeCtLen hEnc G κ₂ n S_C) trap0)))).bind fun sk0 =>
              PMF.pure (kp0, sk0 :: sks, leafSk) := by
        rw [PMF.bind_comm]
        exact PMF.bind_congr_on_support _ _ _ fun sks _ => PMF.bind_comm _ _ _
      refine Eq.trans (PMF.bind_congr_on_support _ _ _ fun kp0 _ =>
        PMF.bind_congr_on_support _ _ _ fun trap0 _ => hinner kp0 trap0) ?_
      exact pmf_bind_comm_two (ProbComp.eval setupP) (ProbComp.eval trapP) sksD leafD _

/-- For every circuit `C` with `C.1 ≠ 0`, `ProbComp.eval (feToIOObf hEnc G κExp κ C)` equals
`subTreeViewDist` at height `C.1 - 1` mapped through `treeProgOfSubTreeView`. -/
theorem eval_feToIOObf_eq_map_subTreeView {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κExp κ : ℕ) {C : BoolCircuit} (h0 : C.1 ≠ 0) :
    let n := C.1
    let S_C := C.2.size
    let κ₂ := innerSecParam κExp κ n
    let ctLen := treeCtLen hEnc G κ₂ n S_C
    let code := toFixedBitString (encCircuitBound n S_C) (encCircuit 1 C)
    ProbComp.eval (feToIOObf hEnc G κExp κ C) =
      (subTreeViewDist hEnc G κ₂ n S_C (n - 1) (fun _ => false) code).map
        (treeProgOfSubTreeView κ₂ ctLen) := by
  intro n S_C κ₂ ctLen code
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
  have hkeys := eval_range_keys_eq_subTreeKeys hEnc G κ₂ n S_C (n - 1) (by omega)
  have hnr : n - 1 + 1 = n := by omega
  have hsub : n - 1 - (n - 1) = 0 := by omega
  simp only [hnr, hsub, zero_add] at hkeys
  simp only [feToIOObf, h0, ↓reduceIte, subTreeViewDist, subTreeView, PMF.map_comp,
    Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    treeProgOfSubTreeView, decSubTreeView_encSubTreeView]
  rw [← hkeys]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun kps _ =>
    PMF.bind_congr_on_support _ _ _ fun traps _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (BitString.sampleList κ₂))]
  refine PMF.bind_congr_on_support _ _ _ fun nodeSks _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (BitString.sampleList κ₂))]

/-! ### Uniform polynomial width bounds (`TreeWidthData`) -/

/-- Uniform polynomial upper bounds on master keys, function keys, circuit encodings, and suffix /
PK-FE views across all levels of the `CompactPKFE` evaluation tree. -/
structure TreeWidthData (E : CompactPKFE) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) where
  /-- Upper bound on `kp.mpk.length` and `kp.msk.length` for `E.setup` at `(κ₂, n, S_C)`. -/
  mpkMax : ℕ → ℕ → ℕ → ℕ
  /-- Upper bound on `sk.length` for any tree `E.keyGen` call at `(κ₂, n, S_C)`. -/
  skMax : ℕ → ℕ → ℕ → ℕ
  /-- Upper bound on `(encSubTreeView v).length` for any suffix view with `nodeSks.length < n`. -/
  viewMax : ℕ → ℕ → ℕ → ℕ
  /-- Upper bound on `(encPKFEView v).length` for any tree challenge PK-FE view. -/
  pkfeMax : ℕ → ℕ → ℕ → ℕ
  /-- Shared monotone polynomially bounded envelope in `κ₂ + n + S_C`. -/
  poly : ℕ → ℕ
  /-- `poly` is polynomially bounded. -/
  poly_pb : PolynomiallyBounded poly
  /-- `poly` is monotone. -/
  poly_mono : Monotone poly
  /-- `treeSizeMax` fits under `poly (κ₂ + n + S_C)`. -/
  sizeMax_le : ∀ κ₂ n S_C, treeSizeMax hEnc G κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- `treeEncTimeMax` fits under `poly (κ₂ + n + S_C)`. -/
  encTime_le : ∀ κ₂ n S_C, treeEncTimeMax hEnc G κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- `mpkMax` fits under `poly (κ₂ + n + S_C)`. -/
  mpkMax_le : ∀ κ₂ n S_C, mpkMax κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- `skMax` fits under `poly (κ₂ + n + S_C)`. -/
  skMax_le : ∀ κ₂ n S_C, skMax κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- `viewMax` fits under `poly (κ₂ + n + S_C)`. -/
  viewMax_le : ∀ κ₂ n S_C, viewMax κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- `pkfeMax` fits under `poly (κ₂ + n + S_C)`. -/
  pkfeMax_le : ∀ κ₂ n S_C, pkfeMax κ₂ n S_C ≤ poly (κ₂ + n + S_C)
  /-- Every supported `E.setup` key pair has both `mpk` and `msk` bounded by `mpkMax`. -/
  setup_le : ∀ κ₂ n S_C kp,
    kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMax hEnc G κ₂ n S_C))).support →
      kp.mpk.length ≤ mpkMax κ₂ n S_C ∧ kp.msk.length ≤ mpkMax κ₂ n S_C
  /-- Every supported `E.keyGen` key on any tree circuit of size `≤ treeSizeMax` and output arity
  `≤ 2 * treeCtLen + 2` has length at most `skMax`. -/
  keyGen_le : ∀ κ₂ n S_C msk (C : MultiBoolCircuit) sk,
    msk.length ≤ mpkMax κ₂ n S_C →
    C.numInputs = nodeMsgLen κ₂ n S_C →
    C.numOutputs ≤ 2 * treeCtLen hEnc G κ₂ n S_C + 2 →
    C.circuit.size ≤ treeSizeMax hEnc G κ₂ n S_C →
    sk ∈ (ProbComp.eval (E.keyGen κ₂ msk C)).support →
      sk.length ≤ skMax κ₂ n S_C
  /-- Encoding length bound for `SubTreeView` whenever components satisfy the level bounds. -/
  encSubTreeView_le : ∀ κ₂ n S_C (v : SubTreeView),
    v.mpk.length ≤ mpkMax κ₂ n S_C →
    v.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C →
    v.nodeSks.length ≤ n →
    (∀ sk ∈ v.nodeSks, sk.length ≤ skMax κ₂ n S_C) →
    v.leafSk.length ≤ skMax κ₂ n S_C →
      (encSubTreeView v).length ≤ viewMax κ₂ n S_C
  /-- Encoding length bound for `PKFEView` on every tree challenge view. -/
  pkfeView_le : ∀ κ₂ n S_C (C : MultiBoolCircuit) (msg : List Bool),
    C.numInputs = nodeMsgLen κ₂ n S_C →
    C.numOutputs ≤ 2 * treeCtLen hEnc G κ₂ n S_C + 2 →
    C.circuit.size ≤ treeSizeMax hEnc G κ₂ n S_C →
    msg.length = nodeMsgLen κ₂ n S_C →
    ∀ w ∈ (E.viewDist κ₂ (treeSizeMax hEnc G κ₂ n S_C) C msg).support,
      w.length ≤ pkfeMax κ₂ n S_C

/-- Encoded length of any `MultiBoolCircuit` bounded by its arities and gate count. -/
theorem length_encMultiBoolCircuit_le (C : MultiBoolCircuit) :
    (encMultiBoolCircuit C).length ≤
      2 * C.numOutputs + 1 + (2 * C.numInputs + 1 +
        (2 * C.circuit.size * (23 + 8 * (C.numInputs + C.circuit.size)) + 1 +
          C.numOutputs * (2 * (C.numInputs + C.circuit.size) + 1))) := by
  have hcode := length_encCode_le C.circuit
  change (encProd encUnary encBits
    (C.numOutputs, encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩)).length ≤ _
  rw [length_encProd, Turing.MultiTapeTM.encBits_apply, encCircuit_apply, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  exact Nat.add_le_add_left (Nat.add_le_add_left hcode _) _

private theorem poly_bound_of_computableUnary {f : (ℕ × ℕ) × ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnaryTriple encUnary) :
    ∃ c d : ℕ, ∀ a b e, f ((a, b), e) ≤ c * (a + b + e + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := hf.isPPTOn.length_le
  refine ⟨c * 5 ^ d, d, fun a b e => ?_⟩
  have h := hlen ((a, b), e) (f ((a, b), e)) (by simp)
  have hin : (encUnaryTriple ((a, b), e)).length + 1 ≤ 5 * (a + b + e + 1) := by
    simp only [encUnaryTriple, Turing.MultiTapeTM.encProd_apply, encUnary_apply,
      List.length_append, length_delimit, List.length_replicate]
    omega
  simp only [encUnary_apply, List.length_replicate] at h
  calc f ((a, b), e) ≤ c * ((encUnaryTriple ((a, b), e)).length + 1) ^ d := h
    _ ≤ c * (5 * (a + b + e + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hin d)
    _ = c * 5 ^ d * (a + b + e + 1) ^ d := by
      rw [mul_pow]
      ring

private theorem length_encSubTreeView_bound (v : SubTreeView) {m c k n : ℕ}
    (hm : v.mpk.length ≤ m) (hc : v.ct.length ≤ c) (hn : v.nodeSks.length ≤ n)
    (hsk : ∀ sk ∈ v.nodeSks, sk.length ≤ k) (hl : v.leafSk.length ≤ k) :
    (encSubTreeView v).length ≤ 2 * m + 1 + (2 * c + 1 + (2 * (n * (2 * k + 1)) + 1 + k)) := by
  have hlist : (encList encBits v.nodeSks).length ≤ n * (2 * k + 1) :=
    length_encList_le_mul encBits hn fun s hs => by
      simpa [Turing.MultiTapeTM.encBits_apply] using hsk s hs
  simp only [encSubTreeView_apply, encSubTreeViewFields, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit]
  omega

private def treeMsgBound (u : ℕ) : ℕ :=
  1 + u + (2 * (2 * u + 1 + (2 * u * (23 + 8 * (u + u)) + 1 + (2 * (u + u) + 1))) + 1) + u + u

private def treeCircBound (szB tB : ℕ → ℕ) (u : ℕ) : ℕ :=
  2 * (4 * tB u + 4) + 1 + (2 * treeMsgBound u + 1 + (2 * szB u * (23 + 8 * (treeMsgBound u +
    szB u)) + 1 + (4 * tB u + 4) * (2 * (treeMsgBound u + szB u) + 1)))

private theorem nodeMsgLen_le_treeMsgBound (κ₂ n S_C : ℕ) :
    nodeMsgLen κ₂ n S_C ≤ treeMsgBound (κ₂ + n + S_C) := by
  unfold nodeMsgLen codeLen encCircuitBound treeMsgBound
  have : 2 * S_C * (23 + 8 * (n + S_C)) ≤
      2 * (κ₂ + n + S_C) * (23 + 8 * (κ₂ + n + S_C + (κ₂ + n + S_C))) := by gcongr <;> omega
  omega

private theorem treeSetup_length_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {cSz dSz cS dS : ℕ}
    (hSz : ∀ κ₂ n S_C, treeSizeMax hEnc G κ₂ n S_C ≤ cSz * (κ₂ + n + S_C + 1) ^ dSz)
    (hS : ∀ x kp, kp ∈ (ProbComp.eval (E.setup x.secParam x.msgLen x.sizeBound)).support →
      (encMasterKeyPair kp).length ≤ cS * ((encFESetupInput x).length + 1) ^ dS)
    (κ₂ n S_C : ℕ) (kp : MasterKeyPair)
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMax hEnc G κ₂ n S_C))).support) :
    let u := κ₂ + n + S_C
    let mpkB := cS * (2 * u + 1 + (2 * treeMsgBound u + 1 + cSz * (u + 1) ^ dSz) + 1) ^ dS
    kp.mpk.length ≤ mpkB ∧ kp.msk.length ≤ mpkB := by
  have h2 : (encFESetupInput ⟨κ₂, nodeMsgLen κ₂ n S_C, treeSizeMax hEnc G κ₂ n S_C⟩).length ≤
      2 * (κ₂ + n + S_C) + 1 + (2 * treeMsgBound (κ₂ + n + S_C) + 1 +
        cSz * (κ₂ + n + S_C + 1) ^ dSz) := by
    have := nodeMsgLen_le_treeMsgBound κ₂ n S_C
    have := hSz κ₂ n S_C
    simp [encFESetupInput_apply, encFESetupInputFields, Turing.MultiTapeTM.encProd_apply]
    omega
  have h3 := (hS ⟨κ₂, nodeMsgLen κ₂ n S_C, treeSizeMax hEnc G κ₂ n S_C⟩ kp hkp).trans
    (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) dS))
  simp only [encMasterKeyPair_apply, encMasterKeyPairFields, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit] at h3
  exact ⟨by omega, by omega⟩

private theorem treeKeyGen_length_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} {cSz dSz cT dT cK dK : ℕ} {mpkB : ℕ → ℕ}
    (hSz : ∀ κ₂ n S_C, treeSizeMax hEnc G κ₂ n S_C ≤ cSz * (κ₂ + n + S_C + 1) ^ dSz)
    (hT : ∀ κ₂ n S_C, treeEncTimeMax hEnc G κ₂ n S_C ≤ cT * (κ₂ + n + S_C + 1) ^ dT)
    (hK : ∀ x sk, sk ∈ (ProbComp.eval (E.keyGen x.secParam x.msk x.circuit)).support →
      sk.length ≤ cK * ((encFEKeyGenInput x).length + 1) ^ dK)
    (κ₂ n S_C : ℕ) (msk : List Bool) (C : MultiBoolCircuit) (sk : List Bool)
    (hmsk : msk.length ≤ mpkB (κ₂ + n + S_C)) (hIn : C.numInputs = nodeMsgLen κ₂ n S_C)
    (hOut : C.numOutputs ≤ 2 * treeCtLen hEnc G κ₂ n S_C + 2)
    (hCsz : C.circuit.size ≤ treeSizeMax hEnc G κ₂ n S_C)
    (hsk : sk ∈ (ProbComp.eval (E.keyGen κ₂ msk C)).support) :
    let u := κ₂ + n + S_C
    let szB (v : ℕ) := cSz * (v + 1) ^ dSz
    let tB (v : ℕ) := cT * (v + 1) ^ dT
    sk.length ≤ cK * (2 * u + 1 + (2 * mpkB u + 1 + treeCircBound szB tB u) + 1) ^ dK := by
  have hOutB : C.numOutputs ≤ 4 * (cT * (κ₂ + n + S_C + 1) ^ dT) + 4 := by
    have := hT κ₂ n S_C
    unfold treeCtLen at hOut
    omega
  have hCLen : (encMultiBoolCircuit C).length ≤
      treeCircBound (fun v => cSz * (v + 1) ^ dSz) (fun v => cT * (v + 1) ^ dT) (κ₂ + n + S_C) :=
    (length_encMultiBoolCircuit_le C).trans (by
      have := hIn ▸ nodeMsgLen_le_treeMsgBound κ₂ n S_C
      have := hCsz.trans (hSz κ₂ n S_C)
      dsimp only [treeCircBound]
      gcongr)
  have h2 : (encFEKeyGenInput ⟨κ₂, msk, C⟩).length ≤ 2 * (κ₂ + n + S_C) + 1 + (2 * mpkB
      (κ₂ + n + S_C) + 1 + treeCircBound (fun v => cSz * (v + 1) ^ dSz)
        (fun v => cT * (v + 1) ^ dT) (κ₂ + n + S_C)) := by
    enc_len [encFEKeyGenInput_apply, encFEKeyGenInputFields]
  exact (hK ⟨κ₂, msk, C⟩ sk hsk).trans
    (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) dK))

/-- Every uniform strict-PPT sublinear-encryption-time `CompactPKFE` admits uniform polynomial
`TreeWidthData`. -/
theorem exists_treeWidthData {E : CompactPKFE} (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) : Nonempty (TreeWidthData E hEnc G) := by
  obtain ⟨cSz, dSz, hSz⟩ := poly_bound_of_computableUnary (computableInPolyTime_treeSizeMax hEnc G)
  obtain ⟨cT, dT, hT⟩ := poly_bound_of_computableUnary (computableInPolyTime_treeEncTimeMax hEnc G)
  obtain ⟨cS, dS, hS⟩ := hPPT.setup_ppt.length_le
  obtain ⟨cK, dK, hK⟩ := hPPT.keyGen_ppt.length_le
  let szB (u : ℕ) := cSz * (u + 1) ^ dSz
  let tB (u : ℕ) := cT * (u + 1) ^ dT
  let mpkB (u : ℕ) := cS * (2 * u + 1 + (2 * treeMsgBound u + 1 + szB u) + 1) ^ dS
  let skB (u : ℕ) := cK * (2 * u + 1 + (2 * mpkB u + 1 + treeCircBound szB tB u) + 1) ^ dK
  let viewB (u : ℕ) := 2 * mpkB u + 1 + (2 * tB u + 1 + (2 * (u * (2 * skB u + 1)) + 1 + skB u))
  let pkfeB (u : ℕ) := 2 * mpkB u + 1 + (2 * skB u + 1 + tB u)
  let P (u : ℕ) := szB u + tB u + mpkB u + skB u + viewB u + pkfeB u
  have hsetupLe := treeSetup_length_le hSz hS
  have hkeyGenLe := treeKeyGen_length_le hSz hT (mpkB := mpkB) fun x sk hsk => by
    simpa only [Turing.MultiTapeTM.encBits_apply] using hK x sk hsk
  refine ⟨⟨fun κ₂ n S_C => mpkB (κ₂ + n + S_C), fun κ₂ n S_C => skB (κ₂ + n + S_C),
    fun κ₂ n S_C => viewB (κ₂ + n + S_C), fun κ₂ n S_C => pkfeB (κ₂ + n + S_C), P,
    by
      dsimp only [P, pkfeB, viewB, skB, treeCircBound, mpkB, treeMsgBound, tB, szB]
      fun_prop,
    fun _ _ _ => by
      dsimp only [P, pkfeB, viewB, skB, treeCircBound, mpkB, treeMsgBound, tB, szB]
      gcongr,
    fun κ₂ n S_C => (hSz κ₂ n S_C).trans (by
      dsimp [P, szB]
      omega),
    fun κ₂ n S_C => (hT κ₂ n S_C).trans (by
      dsimp [P, tB]
      omega),
    fun _ _ _ => by
      dsimp [P]
      omega,
    fun _ _ _ => by
      dsimp [P]
      omega,
    fun _ _ _ => by
      dsimp [P]
      omega,
    fun _ _ _ => by
      dsimp [P]
      omega, hsetupLe, hkeyGenLe,
    fun κ₂ n S_C v hm hc hn hsk hl => (length_encSubTreeView_bound v hm hc hn hsk hl).trans
      (by have : treeEncTimeMax hEnc G κ₂ n S_C ≤ tB (κ₂ + n + S_C) := hT κ₂ n S_C
          dsimp only [viewB]
          gcongr
          omega),
    fun κ₂ n S_C C msg hIn hOut hCsz hmsg w hw => ?_⟩⟩
  simp only [CompactPKFE.viewDist, PMF.mem_support_map_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  supp_cases hv with ⟨kp, hkp, sk, hsk, ct, hct, rfl⟩
  rw [hIn] at hkp
  have hkpB : kp.mpk.length ≤ mpkB (κ₂ + n + S_C) ∧ kp.msk.length ≤ mpkB (κ₂ + n + S_C) :=
    hsetupLe κ₂ n S_C kp hkp
  have hskB : sk.length ≤ skB (κ₂ + n + S_C) :=
    hkeyGenLe κ₂ n S_C kp.msk C sk hkpB.2 hIn hOut hCsz hsk
  have hctB : ct.length ≤ tB (κ₂ + n + S_C) :=
    (length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C msg hmsg hkp hct).trans (hT κ₂ n S_C)
  enc_len [encPKFEView_apply, encPKFEViewFields, pkfeB]

/-- Every supported sample of `subTreeKeys` satisfies `TreeWidthData`'s key and list bounds. -/
theorem mem_support_subTreeKeys_bounds {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (κ₂ n S_C : ℕ) :
    ∀ r {kpNext nextSks leafSk},
      (kpNext, nextSks, leafSk) ∈ (ProbComp.eval (subTreeKeys hEnc G κ₂ n S_C r)).support →
      kpNext.mpk.length ≤ B.mpkMax κ₂ n S_C ∧ kpNext.msk.length ≤ B.mpkMax κ₂ n S_C ∧
      nextSks.length = r ∧ (∀ sk ∈ nextSks, sk.length ≤ B.skMax κ₂ n S_C) ∧
      leafSk.length ≤ B.skMax κ₂ n S_C ∧
      kpNext ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
        (treeSizeMax hEnc G κ₂ n S_C))).support
  | 0, kp, nextSks, leafSk, hp => by
      simp only [subTreeKeys] at hp
      supp_cases hp with ⟨kp', hkp, leafSk', hleaf, rfl, rfl, rfl⟩
      have hkpB := B.setup_le κ₂ n S_C kp hkp
      have hleafB := B.keyGen_le κ₂ n S_C kp.msk (leafMultiCircuit n S_C κ₂) leafSk hkpB.2 rfl
        (by simp [leafMultiCircuit]) (size_leafCircuit_le hEnc G κ₂ n S_C) hleaf
      exact ⟨hkpB.1, hkpB.2, rfl, by simp, hleafB, hkp⟩
  | r + 1, kp, allSks, leafSk, hp => by
      simp only [subTreeKeys] at hp
      supp_cases hp with ⟨⟨kpNext, nextSks, leafSk'⟩, hnext, kp', hkp, trap, -, sk, hsk,
        rfl, rfl, rfl⟩
      obtain ⟨-, -, hlen, hsks, hleaf, -⟩ :=
        mem_support_subTreeKeys_bounds B κ₂ n S_C r hnext
      have hkpB := B.setup_le κ₂ n S_C kp hkp
      have hskB := B.keyGen_le κ₂ n S_C kp.msk _ sk hkpB.2 rfl
        (by simp [nodeMultiCircuit, treeCtLen])
        (size_nodeCircuit_le hEnc G κ₂ n S_C _ _ _) hsk
      refine ⟨hkpB.1, hkpB.2, by simp [hlen], fun s hs => ?_, hleaf, hkp⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hskB
      · exact hsks s hs'

/-- Every supported word of `subTreeViewDist` at `r ≤ n` has length at most `B.viewMax κ₂ n S_C`. -/
theorem length_mem_support_subTreeViewDist {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C r : ℕ} (hr : r ≤ n)
    (pref : BitString n) (code : BitString (codeLen n S_C)) {w : List Bool}
    (hw : w ∈ (subTreeViewDist hEnc G κ₂ n S_C r pref code).support) :
    w.length ≤ B.viewMax κ₂ n S_C := by
  simp only [subTreeViewDist, subTreeView, PMF.mem_support_map_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  supp_cases hv with ⟨⟨kp, nodeSks, leafSk⟩, hkeys, seed, -, ct, hct, rfl⟩
  obtain ⟨hmpk, -, hlen, hsks, hleaf, hkp⟩ := mem_support_subTreeKeys_bounds B κ₂ n S_C r hkeys
  exact B.encSubTreeView_le κ₂ n S_C _ hmpk
    (length_enc_le_treeEncTimeMax hEnc G κ₂ n S_C _ (length_encodeNodePlaintext _) hkp hct)
    (hlen.trans_le hr) hsks hleaf

/-! ### Concrete GGM multi-query uniformity and projection laws -/

/-- **Concrete multi-query GGM uniformity**: for any injective query tuple
`xs : Fin Q → BitString depth`, `GGM.evalBits G` on a uniform `κ₂`-bit seed is concretely
circuit-indistinguishable from `BitString.uniformList (Q * κ₂)` with loss `depth * Q * ε`. -/
theorem circuitIndistinguishableAt_ggmMultiQuery_uniform {κ₂ depth Q sizeBound : ℕ}
    (G : PRG.Generator (BitString κ₂) (BitString (2 * κ₂))) {ε : ℝ≥0}
    (xs : Fin Q → BitString depth) (hxs : Function.Injective xs)
    (hG : G.Secure (PRG.IsCircuitTest
      (sizeBound + 2 + Q * κ₂ * (depth * complexity interpretation ⇑G + 1))) ε) :
    CircuitIndistinguishableAt (Q * κ₂) sizeBound ((depth : ℝ≥0) * (Q : ℝ≥0) * ε)
      ((BitString.uniformList κ₂).map fun seed =>
        List.ofFn ((BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i =>
          GGM.evalBits G (BitString.ofList κ₂ seed) (xs i)))
      (BitString.uniformList (Q * κ₂)) := by
  have hreal : ((BitString.uniformList κ₂).map fun seed =>
      List.ofFn ((BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i =>
        GGM.evalBits G (BitString.ofList κ₂ seed) (xs i))) =
      ((PMF.uniformOfFintype (BitString κ₂)).map fun seed =>
        (BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i =>
          GGM.evalBits G seed (xs i)).map List.ofFn := by
    simp only [BitString.uniformList, PMF.map_comp, Function.comp_def, BitString.ofList_ofFn]
  have hideal : BitString.uniformList (Q * κ₂) =
      ((PMF.uniformOfFintype (BitString depth → BitString κ₂)).map fun f =>
        (BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i => f (xs i)).map List.ofFn := by
    have hcomp : ((PMF.uniformOfFintype (BitString depth → BitString κ₂)).map fun f =>
        (BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i => f (xs i)) =
        PMF.uniformOfFintype (BitString (Q * κ₂)) := by
      have h1 : (fun f : BitString depth → BitString κ₂ =>
          (BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun i => f (xs i)) =
          (BitString.blocksEquiv (m := Q) (k := κ₂)).symm ∘ (fun f => f ∘ xs) := rfl
      rw [h1, ← PMF.map_comp, PMF.uniformOfFintype_map_comp hxs, PMF.uniformOfFintype_map_equiv]
    rw [hcomp, BitString.uniformList]
  refine ⟨fun bs hbs => ?_, fun bs hbs => (BitString.length_of_mem_support_uniformList hbs).le,
    fun D hDsize => ?_⟩
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · let F : Circuit signature (Q * κ₂) (2 * (Q * κ₂) + 1) :=
      substituteCircuit (delimitExactSub (Q * κ₂))
    let test : BitString (Q * κ₂) → Bool := fun z => (D.comp F).eval interpretation z 0
    have htest : complexity interpretation (single test) ≤ sizeBound + 2 :=
      (complexity_le_of_computes (D.comp F) (Circuit.computes_single_iff.mpr fun _ => rfl)).trans
        (by
          simp only [Circuit.size_comp, F, size_substituteCircuit]
          omega)
    have hmap (P : PMF (BitString (Q * κ₂))) :
        (P.map List.ofFn).map (fun bs => D.eval interpretation (toFixedBitString (Q * κ₂) bs) 0) =
          P.map test := by
      simp only [PMF.map_comp, Function.comp_def, test, Circuit.eval_comp, F,
        eval_substituteCircuit, toFixedBitString_ofFn_eq_substitute]
    rw [hreal, hideal, circuitDistinguishingAdvantage, hmap, hmap, PMF.map_comp, PMF.map_comp]
    exact GGM.ggm_multiQuery_advantage_le G hG xs test htest

/-- Extract bit `0` of each `κ₂`-bit block from an expanded GGM word. -/
@[expose] def extractOtpMask (κ₂ len : ℕ) (word : List Bool) : List Bool :=
  (List.range len).map fun j => word.getD (j * κ₂) false

/-- Fixed-length bitwise XOR of two bit lists (zero-padded beyond their lengths). -/
@[expose] def xorList (len : ℕ) (a b : List Bool) : List Bool :=
  (List.range len).map fun j => xor (a.getD j false) (b.getD j false)

/-- Length of `extractOtpMask`. -/
@[simp, scoped grind =]
theorem length_extractOtpMask (κ₂ len : ℕ) (word : List Bool) :
    (extractOtpMask κ₂ len word).length = len := by simp [extractOtpMask]

/-- Length of `xorList`. -/
@[simp, scoped grind =]
theorem length_xorList (len : ℕ) (a b : List Bool) :
    (xorList len a b).length = len := by simp [xorList]

/-- `extractOtpMask` recovers `List.ofFn (otpMaskBits ...)` from the expanded GGM word. -/
theorem extractOtpMask_ofFn_otp {G : PRG.NC0PRGFamily} {κ₂ T : ℕ} (hκ : 1 ≤ κ₂)
    (seed : BitString κ₂) :
    extractOtpMask κ₂ (2 * (2 * T + 1))
      (List.ofFn ((BitString.blocksEquiv (m := 2 * (2 * T + 1)) (k := κ₂)).symm fun j =>
        GGM.evalBits (G.doublingGen κ₂) seed (queryBits (otpDepth T) j.val))) =
      List.ofFn (otpMaskBits G κ₂ T hκ seed) := by
  refine List.ext_getElem (by
    simp
    omega) fun j hj _ => ?_
  simp only [extractOtpMask, List.length_map, List.length_range] at hj
  have hlt : j * κ₂ < 2 * (2 * T + 1) * κ₂ := Nat.mul_lt_mul_of_pos_right hj hκ
  simp only [extractOtpMask, List.getElem_map, List.getElem_range, List.getElem_ofFn, otpMaskBits,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
  have hidx : (⟨j * κ₂, hlt⟩ : Fin (2 * (2 * T + 1) * κ₂)) =
      finProdFinEquiv (⟨j, hj⟩, ⟨0, hκ⟩) :=
    Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm])
  rw [hidx]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) ⟨j, hj⟩) ⟨0, hκ⟩

/-- `BitString.ofList len (xorList len a b)` equals coordinatewise XOR. -/
theorem ofList_xorList (len : ℕ) (a b : List Bool) :
    BitString.ofList len (xorList len a b) =
      fun j : Fin len => xor (BitString.ofList len a j) (BitString.ofList len b j) := by
  funext j
  simp only [BitString.ofList, xorList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]

/-- Pushing `BitString.uniformList (len * κ₂)` through `extractOtpMask` and `xorList` with any
fixed `base` produces `BitString.uniformList len` (for `1 ≤ κ₂`). -/
theorem uniformList_map_otpMask_xor {κ₂ len : ℕ} (hκ : 1 ≤ κ₂) (base : List Bool) :
    (BitString.uniformList (len * κ₂)).map (fun w => xorList len base (extractOtpMask κ₂ len w)) =
      BitString.uniformList len := by
  let proj : BitString (len * κ₂) →+ BitString len :=
    { toFun := fun u j => u ⟨j.val * κ₂, Nat.mul_lt_mul_of_pos_right j.isLt hκ⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun y =>
    ⟨fun i => if i.val % κ₂ = 0 then
        y ⟨i.val / κ₂, Nat.div_lt_of_lt_mul (Nat.mul_comm len κ₂ ▸ i.isLt)⟩ else false,
      funext fun j => by
        simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.mul_mod_left, ↓reduceIte,
          Nat.mul_div_cancel _ hκ]⟩
  have hadd : (PMF.uniformOfFintype (BitString (len * κ₂))).map
      (fun u => BitString.ofList len base + proj u) = PMF.uniformOfFintype (BitString len) := by
    rw [show (fun u => BitString.ofList len base + proj u) =
        (BitString.ofList len base + ·) ∘ proj from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_addHom proj hsurj,
      PMF.uniformOfFintype_map_add_left]
  rw [BitString.uniformList, BitString.uniformList, ← hadd, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [Function.comp_apply, xorList, List.length_map, List.length_range] at hj
  have hlt : j * κ₂ < len * κ₂ := Nat.mul_lt_mul_of_pos_right hj hκ
  simp only [Function.comp_apply, xorList, extractOtpMask, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, Pi.add_apply, Bool.add_eq_xor, BitString.ofList, proj, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    List.getElem?_ofFn, dite_eq_left hlt, Option.map_some, Option.getD_some]

/-- Uniform 4-slice splitting of `BitString.uniformList (prfNumQueries T * κ₂)` into two
independent `κ₂`-bit seeds and two independent `T`-bit coin tapes (for `1 ≤ κ₂`). -/
theorem uniformList_bind_prfSlices {β : Type*} {κ₂ T : ℕ} (hκ : 1 ≤ κ₂)
    (f : List Bool → List Bool → List Bool → List Bool → PMF β) :
    (BitString.uniformList (prfNumQueries T * κ₂)).bind (fun w =>
      f (w.take κ₂) ((w.drop κ₂).take κ₂) ((w.drop (2 * κ₂)).take T)
        ((w.drop (2 * κ₂ + T)).take T)) =
    (BitString.uniformList κ₂).bind fun s0 =>
      (BitString.uniformList κ₂).bind fun s1 =>
        (BitString.uniformList T).bind fun c0 =>
          (BitString.uniformList T).bind fun c1 => f s0 s1 c0 c1 := by
  have hle : 2 * κ₂ + 2 * T ≤ prfNumQueries T * κ₂ := by
    unfold prfNumQueries
    nlinarith
  set rest := prfNumQueries T * κ₂ - (2 * κ₂ + 2 * T)
  have hsplit : prfNumQueries T * κ₂ = κ₂ + (κ₂ + (T + (T + rest))) := by omega
  rw [hsplit]
  have h1 := BitString.uniformList_bind_split κ₂ (κ₂ + (T + (T + rest)))
    (fun s0 r1 => f s0 (r1.take κ₂) ((r1.drop κ₂).take T) ((r1.drop (κ₂ + T)).take T))
  have hEq : (fun w : List Bool => f (w.take κ₂) ((w.drop κ₂).take κ₂)
      ((w.drop (2 * κ₂)).take T) ((w.drop (2 * κ₂ + T)).take T)) =
      fun w => f (w.take κ₂) ((w.drop κ₂).take κ₂)
        (((w.drop κ₂).drop κ₂).take T) (((w.drop κ₂).drop (κ₂ + T)).take T) := by
    funext w
    simp only [List.drop_drop, show κ₂ + κ₂ = 2 * κ₂ by omega,
      show κ₂ + (κ₂ + T) = 2 * κ₂ + T by omega]
  rw [hEq, h1]
  refine PMF.bind_congr_on_support _ _ _ fun s0 _ => ?_
  have h2 := BitString.uniformList_bind_split κ₂ (T + (T + rest))
    (fun s1 r2 => f s0 s1 (r2.take T) ((r2.drop T).take T))
  rw [show (fun r1 : List Bool => f s0 (r1.take κ₂) ((r1.drop κ₂).take T)
      ((r1.drop (κ₂ + T)).take T)) =
      fun r1 => f s0 (r1.take κ₂) ((r1.drop κ₂).take T) (((r1.drop κ₂).drop T).take T) from
      funext fun r1 => by simp only [List.drop_drop], h2]
  refine PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
  rw [BitString.uniformList_bind_split T (T + rest) (fun c0 r3 => f s0 s1 c0 (r3.take T))]
  refine PMF.bind_congr_on_support _ _ _ fun c0 _ => ?_
  rw [BitString.uniformList_bind_split T rest (fun c1 _ => f s0 s1 c0 c1)]
  refine PMF.bind_congr_on_support _ _ _ fun c1 _ => by simp

/-- The 4 list slices of `List.ofFn (prfExpandBits G κ₂ T seed)` recover `prfChildSeed` and
`prfChildCoins` for both children. -/
theorem prfSlices_ofFn_prfExpandBits (G : PRG.NC0PRGFamily) {κ₂ T : ℕ} (hκ : 1 ≤ κ₂)
    (seed : BitString κ₂) :
    let w := List.ofFn (prfExpandBits G κ₂ T seed)
    w.take κ₂ = List.ofFn (prfChildSeed G κ₂ T seed false) ∧
    (w.drop κ₂).take κ₂ = List.ofFn (prfChildSeed G κ₂ T seed true) ∧
    (w.drop (2 * κ₂)).take T = List.ofFn (prfChildCoins G κ₂ T hκ seed false) ∧
    (w.drop (2 * κ₂ + T)).take T = List.ofFn (prfChildCoins G κ₂ T hκ seed true) := by
  have hle : 2 * κ₂ + 2 * T ≤ prfNumQueries T * κ₂ := by
    unfold prfNumQueries
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine List.ext_getElem (by
      simp
      omega) fun j hj _ => ?_
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hj
    simp [prfChildSeed, prfChildCoins, Nat.add_assoc]

/-! ### Reusable PPT and deterministic polynomial-time postprocessing transfers -/

/-- **Generic strict-PPT postprocessing transfer for `CircuitIndistinguishableAt`**: any
`IsPPTOn (encProd encAux encBits) encBits` program `prog` induces a monotone polynomial circuit-size
overhead `p` such that concrete circuit indistinguishability of `(X, Y)` transfers across
`bind (ProbComp.eval ∘ prog (aux, ·))` with zero error loss. -/
theorem exists_ppt_postprocess_circuitIndistinguishableAt
    {α : Type} {encAux : α ↪ List Bool}
    {prog : α × List Bool → ProbComp (List Bool)}
    (hPPT : IsPPTOn (encProd encAux encBits) encBits prog) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : α) (w₁ w₂ sizeBound : ℕ) (err : ℝ≥0) (X Y : PMF (List Bool)),
        (∀ w ∈ X.support, ∀ y ∈ (ProbComp.eval (prog (aux, w))).support, y.length ≤ w₂) →
        (∀ w ∈ Y.support, ∀ y ∈ (ProbComp.eval (prog (aux, w))).support, y.length ≤ w₂) →
        CircuitIndistinguishableAt w₁
          (sizeBound + p ((encAux aux).length + w₁ + w₂)) err X Y →
        CircuitIndistinguishableAt w₂ sizeBound err
          (X.bind fun w => ProbComp.eval (prog (aux, w)))
          (Y.bind fun w => ProbComp.eval (prog (aux, w))) := by
  obtain ⟨c, dC, evalP, heval, hsupp, hlaw⟩ := hPPT.exists_total_seeded_evaluator
  have hF : ComputableInPolyTime (fun q : (α × List Bool) × List Bool =>
      delimit (evalP (q.1.1, undelimit q.2) q.1.2))
      (encProd (encProd encAux encBits) encBits) encBits :=
    ComputableInPolyTime.delimit.comp (heval.comp
      ((((ComputableInPolyTime.fst encAux encBits).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd encAux encBits).comp (ComputableInPolyTime.fst _ _))))
  obtain ⟨q, hqPoly, hqMono, hcirc⟩ := exists_multiOutput_circuit_of_computableInPolyTime_aux hF
  refine ⟨fun u => q (2 * u + 1 + c * (2 * u + 2) ^ dC + (2 * u + 1) + (2 * u + 1)),
    by fun_prop, fun _ _ _ => hqMono (by gcongr),
    fun aux w₁ w₂ sizeBound err X Y hXout hYout hind => ?_⟩
  have hXw := hind.1
  have hYw := hind.2.1
  let coinLen := c * (2 * (encAux aux).length + 1 + w₁ + 1) ^ dC
  have hbind (P : PMF (List Bool)) (hPw : ∀ w ∈ P.support, w.length ≤ w₁) :
      P.bind (fun w => ProbComp.eval (prog (aux, w))) =
        (BitString.uniformList coinLen).bind fun coins => P.map fun w => evalP (aux, w) coins := by
    refine Eq.trans ?_ (PMF.bind_comm P (BitString.uniformList coinLen) _)
    refine PMF.bind_congr_on_support P _ _ fun w hw => hlaw (aux, w) coinLen ?_
    have hlen : (encProd encAux encBits (aux, w)).length ≤ 2 * (encAux aux).length + 1 + w₁ := by
      have := hPw w hw
      enc_len
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dC)
  rw [hbind X hXw, hbind Y hYw]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun coins hcoins => ?_
  obtain ⟨R, hRsize, hReval⟩ := hcirc (aux, coins) (2 * w₁ + 1) (2 * w₂ + 1)
  have hRle : R.size ≤ q (2 * ((encAux aux).length + w₁ + w₂) + 1 +
      c * (2 * ((encAux aux).length + w₁ + w₂) + 2) ^ dC +
      (2 * ((encAux aux).length + w₁ + w₂) + 1) + (2 * ((encAux aux).length + w₁ + w₂) + 1)) :=
    hRsize.trans (hqMono (by
      have hc := BitString.length_of_mem_support_uniformList hcoins
      simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
        List.length_append, length_delimit, hc, coinLen]
      have hpow : (2 * (encAux aux).length + 1 + w₁ + 1) ^ dC ≤
          (2 * ((encAux aux).length + w₁ + w₂) + 2) ^ dC := Nat.pow_le_pow_left (by omega) dC
      have hmul := Nat.mul_le_mul_left c hpow
      omega))
  exact CircuitIndistinguishableAt.map_circuit R hRle
    (fun w hw => hXout w hw _ (hsupp (aux, w) coins))
    (fun w hw => hYout w hw _ (hsupp (aux, w) coins))
    (fun w hw => (hReval (toFixedBitString w₁ w)).trans
      (congrArg (toFixedBitString w₂ ∘ fun x => evalP (aux, x) coins)
        (undelimit_ofFn_toFixedBitString (hXw w hw))))
    (fun w hw => (hReval (toFixedBitString w₁ w)).trans
      (congrArg (toFixedBitString w₂ ∘ fun x => evalP (aux, x) coins)
        (undelimit_ofFn_toFixedBitString (hYw w hw)))) hind

/-- **Deterministic polynomial-time postprocessing transfer for `CircuitIndistinguishableAt`**:
specializes `exists_ppt_postprocess_circuitIndistinguishableAt` to pure deterministic maps. -/
theorem exists_polyTime_postprocess_circuitIndistinguishableAt
    {α : Type} {encAux : α ↪ List Bool} {f : α × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encAux encBits) encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : α) (w₁ w₂ sizeBound : ℕ) (err : ℝ≥0) (X Y : PMF (List Bool)),
        (∀ w ∈ X.support, (f (aux, w)).length ≤ w₂) →
        (∀ w ∈ Y.support, (f (aux, w)).length ≤ w₂) →
        CircuitIndistinguishableAt w₁
          (sizeBound + p ((encAux aux).length + w₁ + w₂)) err X Y →
        CircuitIndistinguishableAt w₂ sizeBound err
          (X.map fun w => f (aux, w)) (Y.map fun w => f (aux, w)) := by
  obtain ⟨p, hpPoly, hpMono, hstep⟩ :=
    exists_ppt_postprocess_circuitIndistinguishableAt hf.isPPTOn
  refine ⟨p, hpPoly, hpMono, fun aux w₁ w₂ sizeBound err X Y hX hY hind => ?_⟩
  have hS (P : PMF (List Bool)) (hP : ∀ w ∈ P.support, (f (aux, w)).length ≤ w₂) :
      ∀ w ∈ P.support, ∀ y ∈ (ProbComp.eval (pure (f (aux, w)))).support, y.length ≤ w₂ :=
    fun w hw y hy => by
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact hP w hw
  simpa only [ProbComp.eval_pure, PMF.map, Function.comp_def] using
    hstep aux w₁ w₂ sizeBound err X Y (hS X hX) (hS Y hY) hind

end Cslib.Crypto.Obfuscation.FEToIO
