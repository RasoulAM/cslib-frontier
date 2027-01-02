/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ArcsinEvalMod
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNative
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MetaBootstrap
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SparseBootstrap
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Native Residue Arithmetic and Exactness for CKKS Bootstrapping Variants

Core definitions, `@[ext]` residue bundles with `enc_structure` binary encodings, exact semantic
equivalences, `CKKS.decode` bridges at arbitrary decoding scales `Δ : ℝ`, and approximate-decryption
error-bound bridges for three CKKS bootstrapping extensions built on
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean`:

1. **Sparse-secret encapsulation bootstrapping**
   (`CslibFrontier/Crypto/Computational/RLWE/CKKS/SparseBootstrap.lean`, motivated by
   [BossuatMouchetTroncosoPastorizaHubaux2021]).
2. **Iterative precision-boosting META-BTS bootstrapping**
   (`CslibFrontier/Crypto/Computational/RLWE/CKKS/MetaBootstrap.lean`, background:
   [BaeCheonChoKimKim2022]).
3. **Composite degree-`3` and degree-`5` inverse-sine `EvalMod` bootstrapping**
   (`CslibFrontier/Crypto/Computational/RLWE/CKKS/ArcsinEvalMod.lean`, background:
   [LeeLeeLeeKimNo2021]).

Polynomial-time Turing machine certificates live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative.lean`; concrete active,
boundary, and guard-separation witnesses live in `CslibFrontierTests.Crypto.CKKSBootstrapping`.

## Scope

`sparseEncapKeysResidues`, `metaStepResidues`, `bootstrapKeysResidues`, and `chebBSGSLeafCoeffs`
are `noncomputable` representation maps passed as precomputed binary inputs (and the arcsin Taylor
constants `c1_6 := round (P.Δ (ℓ_out + 2) * (1 / 6))` and
`c3_40 := round (P.Δ (ℓ_out + 3) * (3 / 40))` are passed as binary integers). Complex-slot
`CKKS.decode` (`Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ`) is `noncomputable` and bridged solely
in the `decode_*_eq_decrypt` and `decode_*_error_le` theorems.

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
with sufficient guards on non-trivial regimes:
* `sparseEncapsulateResidues_eq`: `Q ≠ 1 → q₀ ≠ 0`, `Q ≠ 0`.
* `ckksSparseBootstrap{,Decrypt}Residues_eq`: `m ≠ 0 → P.q ℓ_out ≠ 1 → P.q L_top ≠ 1 → q₀ ≠ 0`
  and `m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top`.
* `ckksMetaBootstrapStepResidues_eq`: `m ≠ 0 → P.q ℓ_out ≠ 1 → M ≠ 0 → P.q L_top ≠ 1 → q₀ ≠ 0`
  and `m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top`.
* `ckksMetaBootstrapResidues_eq`:
  `m ≠ 0 → P.q ℓ_out ≠ 1 → (2 < P.q L_top ∨ (P.q L_top ≠ 1 ∧ ∃ k : Fin t, M k ≠ 0)) → q₀ ≠ 0` and
  `m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top`.
* `ckksMetaBootstrapDecryptResidues_eq` and `ckksArcsinBootstrap{3,5}DecryptResidues_eq`:
  `m ≠ 0 → P.q ℓ_out ≠ 1 → P.q L_top ≠ 1 → q₀ ≠ 0` and `m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top`.
* `ckksArcsinPoly{3,5}Residues_eq`: `P.q ℓ ≠ 1 → ℓ + {2,3} ≤ top`.
* `ckksArcsinBootstrap{3,5}Residues_eq`: `m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q L_top → q₀ ≠ 0` and
  `m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top`.
* All four `decode_*DecryptResidues_eq_decrypt` theorems quantify over arbitrary `Δ : ℝ` and gate
  `hq₀`/`htop` on `Δ ≠ 0 →`; all four `decode_*DecryptResidues_error_le` theorems take
  `P.q ℓ_out ≠ 1 → L_top ≤ top` (where `j : Fin (2 ^ m / 2)` forces `1 ≤ m`).

Leveled parameters allow non-monotone `P.q` with intermediate `P.q k = 1`, which are not separately
gated. Noise bounds, key generation, minimax synthesis, RNS execution, and computational security
reductions are out of scope. All headline theorems are registered in
`CslibFrontierResults.Entries.CKKSBootstrapVariantsNative`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSSparseEncapKeysResidues`, `encCKKSSparseEncapKeysResidues`,
  `sparseEncapKeysResidues` (noncomputable); `CKKSMetaStepResidues`, `encCKKSMetaStepResidues`,
  `metaStepResidues` (noncomputable).
* `sparseEncapsulateResidues`, `ckksSparseBootstrapResidues`, `ckksSparseBootstrapDecryptResidues`;
  `ckksMetaBootstrapStepResidues`, `ckksMetaBootstrapResidues`, `ckksMetaBootstrapDecryptResidues`.
* `ckksArcsinPoly3Residues`, `ckksArcsinPoly5Residues`, `ckksArcsinBootstrap3Residues`,
  `ckksArcsinBootstrap5Residues`, `ckksArcsinBootstrap3DecryptResidues`,
  `ckksArcsinBootstrap5DecryptResidues`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.sparseEncapsulateResidues_eq`, `ckksSparseBootstrapResidues_eq`,
  `ckksSparseBootstrapDecryptResidues_eq`, `decode_ckksSparseBootstrapDecryptResidues_eq_decrypt`,
  `decode_ckksSparseBootstrapDecryptResidues_error_le`.
* `ckksMetaBootstrapStepResidues_eq`, `ckksMetaBootstrapResidues_eq`,
  `ckksMetaBootstrapDecryptResidues_eq`, `decode_ckksMetaBootstrapDecryptResidues_eq_decrypt`,
  `decode_ckksMetaBootstrapDecryptResidues_error_le`.
* `ckksArcsinPoly3Residues_eq`, `ckksArcsinPoly5Residues_eq`, `ckksArcsinBootstrap3Residues_eq`,
  `ckksArcsinBootstrap5Residues_eq`, `ckksArcsinBootstrap3DecryptResidues_eq`,
  `ckksArcsinBootstrap5DecryptResidues_eq`, `decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt`,
  `decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt`,
  `decode_ckksArcsinBootstrap3DecryptResidues_error_le`,
  `decode_ckksArcsinBootstrap5DecryptResidues_error_le`.

## References

Background references only.

* [Y. Bae, J. H. Cheon, W. Cho, J. Kim, and T. Kim, *META-BTS: Bootstrapping Precision Beyond the
  Limit*][BaeCheonChoKimKim2022], ACM CCS 2022, pp. 223–234, ACM, 2022.
* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping
  for Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, LNCS 12696, pp. 587–617,
  Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Turing.MultiTapeTM

/-! ### 1. Residue Bundles and Native Operations -/

/-- Named bundle for sparse-secret encapsulation keys `(d2s, s2d)`. -/
@[ext] structure CKKSSparseEncapKeysResidues where
  /-- Gadget bit-width for `s_dense → s_sparse` key switching at `q₀`. -/
  bD2s : ℕ
  /-- Gadget digit count for `s_dense → s_sparse` key switching at `q₀`. -/
  ℓD2s : ℕ
  /-- Encoded `s_dense → s_sparse` key-switching key at `q₀`. -/
  d2s : List (List ℕ × List ℕ)
  /-- Gadget bit-width for `s_sparse → s_dense` key switching at `Q`. -/
  bS2d : ℕ
  /-- Gadget digit count for `s_sparse → s_dense` key switching at `Q`. -/
  ℓS2d : ℕ
  /-- Encoded `s_sparse → s_dense` key-switching key at `Q`. -/
  s2d : List (List ℕ × List ℕ)
  deriving DecidableEq

/-- Binary encoding of `CKKSSparseEncapKeysResidues` via `enc_structure`. -/
enc_structure encCKKSSparseEncapKeysResidues : CKKSSparseEncapKeysResidues where
  bD2s : encNat, ℓD2s : encNat, d2s : encKeySwitchKeyResidues,
  bS2d : encNat, ℓS2d : encNat, s2d : encKeySwitchKeyResidues

/-- Canonical `CKKSSparseEncapKeysResidues` projection of `CKKS.SparseEncapKeys`. -/
@[expose] noncomputable def sparseEncapKeysResidues {m q₀ Q : ℕ}
    {ksD2s ksS2d : KeySwitchSpec} (ek : SparseEncapKeys m q₀ Q ksD2s ksS2d) :
    CKKSSparseEncapKeysResidues where
  bD2s := ksD2s.b
  ℓD2s := ksD2s.ℓ
  d2s := kskResidues ek.d2s
  bS2d := ksS2d.b
  ℓS2d := ksS2d.ℓ
  s2d := kskResidues ek.s2d

/-- Named residue-list bundle for a single META-BTS refinement step (`M`, `diags`, `leaves`). -/
@[ext] structure CKKSMetaStepResidues where
  /-- Integer residual amplification factor `M`. -/
  amp : ℕ
  /-- Encoded diagonal tables carrying the `1 / M` output scale. -/
  diags : CKKSBootstrapDiagsResidues
  /-- Encoded Chebyshev leaf coefficient blocks for this refinement step. -/
  leaves : List (List ℤ)
  deriving DecidableEq

/-- Binary encoding of `CKKSMetaStepResidues` via `enc_structure`. -/
enc_structure encCKKSMetaStepResidues : CKKSMetaStepResidues where
  amp : encNat, diags : encCKKSBootstrapDiagsResidues, leaves : encIntPolyList

/-- Canonical `CKKSMetaStepResidues` projection of one META-BTS refinement step. -/
@[expose] noncomputable def metaStepResidues {m b s r ℓ_out : ℕ} (P : LeveledParams m)
    (M : ℕ) (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ) :
    CKKSMetaStepResidues where
  amp := M
  diags := bootstrapDiagsResidues diagsStep
  leaves := chebBSGSLeafCoeffs P b s (ℓ_out + r) cStep

/-- Native sparse-secret encapsulation (`dense → sparse → modRaise → dense`) matching
`CKKS.sparseEncapsulate`. -/
@[expose] def sparseEncapsulateResidues (d q₀ Q : ℕ) (ek : CKKSSparseEncapKeysResidues)
    (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ctSp := keySwitchResidues d q₀ ek.bD2s ek.ℓD2s ek.d2s ct_in
  let ctMr := modRaiseResidues d q₀ Q ctSp
  keySwitchResidues d Q ek.bS2d ek.ℓS2d ek.s2d ctMr

/-- Native sparse-secret-encapsulated CKKS bootstrapping matching `CKKS.ckksSparseBootstrap`. -/
@[expose] def ckksSparseBootstrapResidues (d b s r ℓ_out q₀ : ℕ)
    (ek : CKKSSparseEncapKeysResidues) (keys : CKKSBootstrapKeysResidues)
    (diags : CKKSBootstrapDiagsResidues) (leaves : List (List ℤ))
    (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qTop := keys.leveled.qs.getD (ℓ_out + r + b + s + 1) 0
  ckksBootstrapFromRaisedResidues d b s r ℓ_out keys diags leaves
    (sparseEncapsulateResidues d q₀ qTop ek ct_in)

/-- End-to-end native encrypt → sparse-secret bootstrap → centered integer decrypt pipeline. -/
@[expose] def ckksSparseBootstrapDecryptResidues (d b s r ℓ_out q₀ : ℕ)
    (ek : CKKSSparseEncapKeysResidues) (keys : CKKSBootstrapKeysResidues)
    (diags : CKKSBootstrapDiagsResidues) (leaves : List (List ℤ))
    (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let sIn := s_key.map fun c => (c % (q₀ : ℤ)).toNat
  let sOut := s_key.map fun c => (c % (qOut : ℤ)).toNat
  let ctIn := ckksEncryptResidues d q₀ sIn a msg e
  ckksDecryptIntResidues d qOut sOut
    (ckksSparseBootstrapResidues d b s r ℓ_out q₀ ek keys diags leaves ctIn)

/-- Native single META-BTS residual refinement step matching `CKKS.ckksMetaBootstrapStep`. -/
@[expose] def ckksMetaBootstrapStepResidues (d b s r ℓ_out q₀ K M : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diagsStep : CKKSBootstrapDiagsResidues)
    (leavesStep : List (List ℤ)) (ct_in ct_cur : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let ctRes := ctSubResidues q₀ (modRaiseResidues d qOut q₀ ct_cur)
    (ctScalarMulResidues q₀ (K : ℤ) ct_in)
  let ctAmp := ctScalarMulResidues q₀ (M : ℤ) ctRes
  let ctCorr := ckksBootstrapResidues d b s r ℓ_out q₀ keys diagsStep leavesStep ctAmp
  ctSubResidues qOut ct_cur ctCorr

/-- Native iterated META-BTS bootstrapping pipeline matching `CKKS.ckksMetaBootstrap`, folding
binary step descriptors `steps : List CKKSMetaStepResidues` linearly. -/
@[expose] def ckksMetaBootstrapResidues (d b s r ℓ_out q₀ K : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags0 : CKKSBootstrapDiagsResidues)
    (leaves0 : List (List ℤ)) (steps : List CKKSMetaStepResidues)
    (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ct0 := ckksBootstrapResidues d b s r ℓ_out q₀ keys diags0 leaves0 ct_in
  steps.foldl (fun ctCur st =>
    ckksMetaBootstrapStepResidues d b s r ℓ_out q₀ K st.amp keys st.diags st.leaves ct_in ctCur)
    ct0

/-- End-to-end native encrypt → iterated META-BTS bootstrap → centered integer decrypt pipeline. -/
@[expose] def ckksMetaBootstrapDecryptResidues (d b s r ℓ_out q₀ K : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags0 : CKKSBootstrapDiagsResidues)
    (leaves0 : List (List ℤ)) (steps : List CKKSMetaStepResidues)
    (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let sIn := s_key.map fun c => (c % (q₀ : ℤ)).toNat
  let sOut := s_key.map fun c => (c % (qOut : ℤ)).toNat
  let ctIn := ckksEncryptResidues d q₀ sIn a msg e
  ckksDecryptIntResidues d qOut sOut
    (ckksMetaBootstrapResidues d b s r ℓ_out q₀ K keys diags0 leaves0 steps ctIn)

/-- Native depth-`2` homomorphic evaluator for `arcsinPoly3 u = u + ((1 / 6) * u) * u ^ 2`,
taking precomputed `c1_6 := round (P.Δ (ℓ + 2) * (1 / 6))`. -/
@[expose] def ckksArcsinPoly3Residues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (c1_6 : ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let q2 := keys.qs.getD (ℓ + 2) 0
  let q1 := keys.qs.getD (ℓ + 1) 0
  let q0 := keys.qs.getD ℓ 0
  let ct2 := ckksMulRescaleResidues d q2 q1 keys.b (keys.ksLens.getD (ℓ + 2) 0)
    (keys.rlks.getD (ℓ + 2) []) ct ct
  let ctu6 := ckksLinCombRescaleResidues d q2 q1 [c1_6] [ct]
  let ct3 := ckksMulRescaleResidues d q1 q0 keys.b (keys.ksLens.getD (ℓ + 1) 0)
    (keys.rlks.getD (ℓ + 1) []) ctu6 ct2
  let ctu := ckksDropLevelResidues d q1 q0 (keys.deltas.getD (ℓ + 1) 0)
    (ckksDropLevelResidues d q2 q1 (keys.deltas.getD (ℓ + 2) 0) ct)
  ctAddResidues q0 ctu ct3

/-- Native depth-`3` homomorphic evaluator for
`arcsinPoly5 u = u + u ^ 2 * ((1 / 6) * u + ((3 / 40) * u) * u ^ 2)`, taking precomputed
`c1_6 := round (P.Δ (ℓ + 2) * (1 / 6))` and `c3_40 := round (P.Δ (ℓ + 3) * (3 / 40))`. -/
@[expose] def ckksArcsinPoly5Residues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (c1_6 c3_40 : ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ct2 := ckksMulRescaleResidues d (keys.qs.getD (ℓ + 3) 0) (keys.qs.getD (ℓ + 2) 0) keys.b
    (keys.ksLens.getD (ℓ + 3) 0) (keys.rlks.getD (ℓ + 3) []) ct ct
  let ctu1 := ckksDropLevelResidues d (keys.qs.getD (ℓ + 3) 0) (keys.qs.getD (ℓ + 2) 0)
    (keys.deltas.getD (ℓ + 3) 0) ct
  let ctu340 := ckksLinCombRescaleResidues d (keys.qs.getD (ℓ + 3) 0) (keys.qs.getD (ℓ + 2) 0)
    [c3_40] [ct]
  let ct3_340 := ckksMulRescaleResidues d (keys.qs.getD (ℓ + 2) 0) (keys.qs.getD (ℓ + 1) 0) keys.b
    (keys.ksLens.getD (ℓ + 2) 0) (keys.rlks.getD (ℓ + 2) []) ctu340 ct2
  let ctu6 := ckksLinCombRescaleResidues d (keys.qs.getD (ℓ + 2) 0) (keys.qs.getD (ℓ + 1) 0)
    [c1_6] [ctu1]
  let ct2_1 := ckksDropLevelResidues d (keys.qs.getD (ℓ + 2) 0) (keys.qs.getD (ℓ + 1) 0)
    (keys.deltas.getD (ℓ + 2) 0) ct2
  let ctu2 := ckksDropLevelResidues d (keys.qs.getD (ℓ + 2) 0) (keys.qs.getD (ℓ + 1) 0)
    (keys.deltas.getD (ℓ + 2) 0) ctu1
  let ctRest := ckksMulRescaleResidues d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0) keys.b
    (keys.ksLens.getD (ℓ + 1) 0) (keys.rlks.getD (ℓ + 1) []) ct2_1
    (ctAddResidues (keys.qs.getD (ℓ + 1) 0) ctu6 ct3_340)
  ctAddResidues (keys.qs.getD ℓ 0)
    (ckksDropLevelResidues d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0)
      (keys.deltas.getD (ℓ + 1) 0) ctu2) ctRest

/-- Native composite-`EvalMod` CKKS bootstrapping with `arcsinPoly3` matching
`CKKS.ckksArcsinBootstrap3`. -/
@[expose] def ckksArcsinBootstrap3Residues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (c1_6 : ℤ) (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qTop := keys.leveled.qs.getD (ℓ_out + 2 + r + b + s + 1) 0
  ckksBootstrapFromRaisedWithResidues d b s r ℓ_out 2 keys diags leaves
    (ckksArcsinPoly3Residues d ℓ_out keys.leveled c1_6) (modRaiseResidues d q₀ qTop ct_in)

/-- Native composite-`EvalMod` CKKS bootstrapping with `arcsinPoly5` matching
`CKKS.ckksArcsinBootstrap5`. -/
@[expose] def ckksArcsinBootstrap5Residues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (c1_6 c3_40 : ℤ) (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qTop := keys.leveled.qs.getD (ℓ_out + 3 + r + b + s + 1) 0
  ckksBootstrapFromRaisedWithResidues d b s r ℓ_out 3 keys diags leaves
    (ckksArcsinPoly5Residues d ℓ_out keys.leveled c1_6 c3_40) (modRaiseResidues d q₀ qTop ct_in)

/-- End-to-end native encrypt → `arcsinPoly3` composite bootstrapping → centered integer decrypt
pipeline. -/
@[expose] def ckksArcsinBootstrap3DecryptResidues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (c1_6 : ℤ)
    (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let sIn := s_key.map fun c => (c % (q₀ : ℤ)).toNat
  let sOut := s_key.map fun c => (c % (qOut : ℤ)).toNat
  let ctIn := ckksEncryptResidues d q₀ sIn a msg e
  ckksDecryptIntResidues d qOut sOut
    (ckksArcsinBootstrap3Residues d b s r ℓ_out q₀ keys diags leaves c1_6 ctIn)

/-- End-to-end native encrypt → `arcsinPoly5` composite bootstrapping → centered integer decrypt
pipeline. -/
@[expose] def ckksArcsinBootstrap5DecryptResidues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (c1_6 c3_40 : ℤ)
    (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let sIn := s_key.map fun c => (c % (q₀ : ℤ)).toNat
  let sOut := s_key.map fun c => (c % (qOut : ℤ)).toNat
  let ctIn := ckksEncryptResidues d q₀ sIn a msg e
  ckksDecryptIntResidues d qOut sOut
    (ckksArcsinBootstrap5Residues d b s r ℓ_out q₀ keys diags leaves c1_6 c3_40 ctIn)

/-! ### 2. Shared Private Collapse and Bridge Helpers -/

private theorem subResidues_q1 (d : ℕ) (a c : List ℕ) (ha : a.length = d) (hc : c.length = d) :
    subResidues 1 a c = List.replicate d 0 :=
  List.eq_replicate_iff.mpr ⟨by simp [subResidues, ha, hc], fun _ hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp⟩

private theorem keySwitchResidues_q1 (d b ℓ : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) :
    keySwitchResidues d 1 b ℓ ksk ct = (List.replicate d 0, List.replicate d 0) :=
  Prod.ext (subResidues_q1 d _ _ (by simp) (by simp [negacyclicInnerResidues]))
    (subResidues_q1 d _ _ (by simp [padResidues]) (by simp [negacyclicInnerResidues]))

private theorem ctModSwitch_all_zero (q q' : ℕ) (hq' : q' ≤ 1) (l : List ℕ) :
    ∀ v ∈ l.map (fun r : ℕ => ZMod.modulusSwitchResidue q q' (r : ℤ)), v = 0 := fun _ hm => by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
  exact Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq') (r : ℤ)

private theorem negacyclic_eq_zero_of_polyResidues {q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) 1)
    (hp : polyResidues p.coeffs = [0]) : p = 0 := by
  ext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  exact ZMod.val_injective _ (by simpa [polyResidues] using congrArg (·.getD 0 0) hp)

private theorem ctResidues_phase_zero_m0 {m ℓ_out : ℕ} (hm : m = 0) (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) (P.q ℓ_out))
    (hct : ctResidues ct = ([0], [0])) :
    ct.phase (castPoly (q := P.q ℓ_out) s_key) = 0 := by
  subst hm
  have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
  have hmk : ct = 0 := Ciphertext.ext
    (negacyclic_eq_zero_of_polyResidues _ (congrArg Prod.fst hct))
    (negacyclic_eq_zero_of_polyResidues _ (congrArg Prod.snd hct))
  simp [hmk, Ciphertext.phase]

private theorem ckksEncrypt_of_ne_zero {d q₀ : ℕ} (hq0 : q₀ ≠ 0)
    (s_key : Negacyclic ℤ d) (a : Negacyclic (ZMod q₀) d) (msg e : Negacyclic ℤ d) :
    ckksEncryptResidues d q₀ ((List.ofFn s_key.coeffs).map fun x => (x % (q₀ : ℤ)).toNat)
      (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      ctResidues (encrypt (castPoly s_key) a msg e) := by
  have : NeZero q₀ := ⟨hq0⟩
  rw [intResidues_castPoly (q := q₀) (fun _ => Nat.pos_of_ne_zero hq0) s_key,
    ckksEncryptResidues_eq (fun _ => hq0)]

private theorem decryptInt_of_ct_eq {m L_top ℓ_out top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P L_top ℓ_out ksC2s ksS2c)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m))
    (resCt : List ℕ × List ℕ) (specCt : Ciphertext (2 ^ m) (P.q ℓ_out))
    (hm0 : m = 0 → resCt = ([0], [0]) ∧ ctResidues specCt = ([0], [0]))
    (hq1 : P.q ℓ_out = 1 → resCt = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0))
    (heq : m ≠ 0 → P.q ℓ_out ≠ 1 → resCt = ctResidues specCt) :
    ckksDecryptIntResidues (2 ^ m) ((bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0)
        ((List.ofFn s_key.coeffs).map fun c =>
          (c % (((bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0) : ℤ)).toNat)
        resCt =
      List.ofFn (centerLiftPoly (specCt.phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  by_cases hm : m = 0
  · obtain ⟨hr, hs⟩ := hm0 hm
    have hp := ctResidues_phase_zero_m0 hm P s_key specCt hs
    subst hm
    rw [hr, ckksDecryptIntResidues_zero_ct _ _ _ _ (by simp) (by simp), hp]
    simp [centerLiftPoly]
  · by_cases hq : P.q ℓ_out = 1
    · rw [hq1 hq, ckksDecryptIntResidues_zero_ct _ _ _ _
        (fun _ h => List.eq_of_mem_replicate h) (fun _ h => List.eq_of_mem_replicate h),
        centerLift_zero_of_q1 P hq]
    · have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
      rw [show (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0 = P.q ℓ_out from
          leveledKeys_qs_getD P keys.rlk (htop hm hq),
        intResidues_castPoly (q := P.q ℓ_out) (fun _ => P.q_pos _) s_key, heq hm hq]
      exact ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne') (castPoly s_key) specCt

/-! ### 3. Sparse-Secret Encapsulation Bootstrapping Exactness -/

/-- `sparseEncapsulateResidues` agrees with `ctResidues (CKKS.sparseEncapsulate ek ct_in)` for all
`m, q₀, Q : ℕ` with `Q ≠ 1 → q₀ ≠ 0` and `Q ≠ 0` (holding unconditionally at `Q = 1`, including
`q₀ = 0`). -/
theorem sparseEncapsulateResidues_eq {m q₀ Q : ℕ} {ksD2s ksS2d : KeySwitchSpec}
    (hq₀ : Q ≠ 1 → q₀ ≠ 0) (hQ : Q ≠ 0)
    (ek : SparseEncapKeys m q₀ Q ksD2s ksS2d) (ct_in : Ciphertext (2 ^ m) q₀) :
    sparseEncapsulateResidues (2 ^ m) q₀ Q (sparseEncapKeysResidues ek) (ctResidues ct_in) =
      ctResidues (sparseEncapsulate ek ct_in) := by
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [sparseEncapsulateResidues, keySwitchResidues_q1]
    have hz : (0 : Ciphertext (2 ^ m) 1) = sparseEncapsulate ek ct_in :=
      Ciphertext.ext (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
        (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
    rw [← hz]
    exact ctResidues_zero.symm
  · have hq0' := hq₀ hQ1
    have : NeZero q₀ := ⟨hq0'⟩
    have : NeZero Q := ⟨hQ⟩
    rw [sparseEncapsulateResidues, sparseEncapsulate,
      materializeCiphertext_eq, materializeCiphertext_eq, materializeCiphertext_eq]
    dsimp only [sparseEncapKeysResidues]
    rw [keySwitchResidues_eq, modRaiseResidues_eq (fun _ _ => hq0') (fun _ _ => hQ),
      keySwitchResidues_eq]

private theorem ckksSparseBootstrapResidues_m0 {b s r ℓ_out q₀ top : ℕ} (P : LeveledParams 0)
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (ek : SparseEncapKeys 0 q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ) (l : List ℕ × List ℕ) :
    ckksSparseBootstrapResidues (2 ^ 0) b s r ℓ_out q₀ (sparseEncapKeysResidues ek)
        (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
        (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) l = ([0], [0]) :=
  slotToCoeff_one_eq _ _ _ _ _ _ _ _

/-- `ckksSparseBootstrapResidues` agrees with
`ctResidues (CKKS.ckksSparseBootstrap P ek keys diags c ct_in)`. -/
theorem ckksSparseBootstrapResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksSparseBootstrapResidues (2 ^ m) b s r ℓ_out q₀ (sparseEncapKeysResidues ek)
        (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
        (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) (ctResidues ct_in) =
      ctResidues (ckksSparseBootstrap P ek keys diags c ct_in) := by
  by_cases hm : m = 0
  · subst hm
    refine (ckksSparseBootstrapResidues_m0 P ek keys diags c _).trans ?_
    rw [ckksSparseBootstrap_def, ckksBootstrapFromRaised_def]
    dsimp only
    rw [← slotToCoeffResidues_eq (m := 0) (fun h => absurd rfl h)]
    exact (slotToCoeff_one_eq _ _ _ _ _ _ _ _).symm
  · by_cases hq : P.q ℓ_out = 1
    · rw [ckksSparseBootstrapResidues, ctResidues_q1 P hq]
      exact bootstrapFromRaised_q1 P keys hq diags c _
    · rw [ckksSparseBootstrapResidues, ckksSparseBootstrap_def]
      dsimp only [bootstrapKeysResidues]
      rw [leveledKeys_qs_getD P keys.rlk (htop hm hq),
        sparseEncapsulateResidues_eq (hq₀ hm hq) (P.q_pos _).ne' ek ct_in]
      exact ckksBootstrapFromRaisedResidues_eq P keys htop diags c _

/-- `ckksSparseBootstrapDecryptResidues` agrees with centered integer decryption of
`CKKS.ckksSparseBootstrap`. -/
theorem ckksSparseBootstrapDecryptResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksSparseBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (sparseEncapKeysResidues ek)
        (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
        (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
        (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksSparseBootstrap P ek keys diags c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  rw [ckksSparseBootstrapDecryptResidues]
  dsimp only
  refine decryptInt_of_ct_eq (top := top) P keys (fun hm hq => Nat.le_trans (by omega) (htop hm hq))
    s_key _ _
    (fun hm => by
      subst hm
      exact ⟨ckksSparseBootstrapResidues_m0 P ek keys diags c _,
        (ckksSparseBootstrapResidues_eq P ek keys hq₀ htop diags c _).symm.trans
          (ckksSparseBootstrapResidues_m0 P ek keys diags c _)⟩)
    (fun hq => by
      rw [ckksSparseBootstrapResidues]
      exact bootstrapFromRaised_q1 P keys hq diags c _)
    (fun hm hq => by
      by_cases hqTop : P.q (ℓ_out + r + b + s + 1) = 1
      · rw [ckksSparseBootstrapResidues, ckksSparseBootstrap_def]
        dsimp only
        rw [show (bootstrapKeysResidues P keys top).leveled.qs.getD (ℓ_out + r + b + s + 1) 0 = 1
            from (leveledKeys_qs_getD P keys.rlk (htop hm hq)).trans hqTop,
          sparseEncapsulateResidues]
        dsimp only
        rw [modRaiseResidues_q1, keySwitchResidues_q1, ← ctResidues_q1 P hqTop]
        exact ckksBootstrapFromRaisedResidues_eq P keys htop diags c _
      · rw [ckksEncrypt_of_ne_zero (hq₀ hm hq hqTop)]
        exact ckksSparseBootstrapResidues_eq P ek keys hq₀ htop diags c _)

/-- Decoding `ckksSparseBootstrapDecryptResidues` at arbitrary `Δ : ℝ` agrees with `CKKS.decrypt`
on `ckksSparseBootstrap` (unconditional at `m = 0` or `Δ = 0`). -/
theorem decode_ckksSparseBootstrapDecryptResidues_eq_decrypt {m b s r ℓ_out q₀ top : ℕ}
    (P : LeveledParams m) {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec} (Δ : ℝ)
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksSparseBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (sparseEncapKeysResidues ek)
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
        (ckksSparseBootstrap P ek keys diags c (encrypt (castPoly s_key) a msg e)) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ (castPoly s_key) _ _ fun hd2 hΔ =>
    let hm : m ≠ 0 := fun h => absurd (h ▸ hd2) (by decide)
    ckksSparseBootstrapDecryptResidues_eq P ek keys (fun _ => hq₀ hm hΔ) (fun _ => htop hm hΔ)
      diags c s_key a msg e

/-- End-to-end approximate decryption error bound chaining `ckksSparseBootstrapDecryptResidues`
to `CKKS.decrypt_ckksSparseBootstrap_error_le`. -/
theorem decode_ckksSparseBootstrapDecryptResidues_error_le {m b s r ℓ_out q₀ B_v h_sp top : ℕ}
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (P : LeveledParams m) (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (hek : ValidSparseEncapKeys h_sp s_dense s_sparse ek)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_dense keys)
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (a : Negacyclic (ZMod q₀) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |(msg + e).coeffs i| ≤ B_v)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (Negacyclic.ofCoeffs fun i =>
        (ckksSparseBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (sparseEncapKeysResidues ek)
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
          (List.ofFn s_dense.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx / (Δ_out * Δ_msg) := by
  rw [decode_ckksSparseBootstrapDecryptResidues_eq_decrypt P (Δ_out * Δ_msg) ek keys
    (fun _ _ _ _ => by omega) (fun _ _ => htop) diags c s_dense a msg e]
  exact decrypt_ckksSparseBootstrap_error_le hBv P s_dense s_sparse ek hek keys hkeys diags c hBr
    hΔ_out hΔ_msg hK hdiags happrox (encrypt (castPoly s_dense) a msg e) (msg + e) z hv_in
    (by rw [phase_encrypt, map_add]) hz hnowrap j

private theorem ctAdd_all_zero (q : ℕ) (a b : List ℕ × List ℕ)
    (ha : (∀ v ∈ a.1, v = 0) ∧ (∀ v ∈ a.2, v = 0))
    (hb : (∀ v ∈ b.1, v = 0) ∧ (∀ v ∈ b.2, v = 0)) :
    (∀ v ∈ (ctAddResidues q a b).1, v = 0) ∧ (∀ v ∈ (ctAddResidues q a b).2, v = 0) := by
  have h (x y : List ℕ) (hx : ∀ v ∈ x, v = 0) (hy : ∀ v ∈ y, v = 0) :
      ∀ v ∈ addResidues q x y, v = 0 := fun _ hm => by
    obtain ⟨⟨u, w⟩, hz, rfl⟩ := List.mem_map.mp hm
    rw [hx u (List.of_mem_zip hz).1, hy w (List.of_mem_zip hz).2]
    simp
  exact ⟨h _ _ ha.1 hb.1, h _ _ ha.2 hb.2⟩

private theorem ckksMulRescaleResidues_eq_mulRescale {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k : ℕ)
    (x y : Ciphertext (2 ^ m) (P.q (k + 1))) :
    ckksMulRescaleResidues (2 ^ m) (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1))
        (kskResidues (rlk (k + 1))) (ctResidues x) (ctResidues y) =
      ctResidues (mulRescale P rlk k x y) := by
  simpa [mulRescale, mulRescaleWith] using
    ckksMulRescaleResidues_eq (d := 2 ^ m) (q := P.q (k + 1)) (q' := P.q k)
      (ℓ := P.ksLen (k + 1)) P.b (rlk (k + 1)) x y

/-! ### 4. Iterative META-BTS Bootstrapping Exactness -/

private theorem metaFold_zero {m b s r ℓ_out q₀ K top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hsub : ∀ (a c : List ℕ × List ℕ),
      a = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) →
      c = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) →
      ctSubResidues ((bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0) a c =
        (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0))
    (steps : List CKKSMetaStepResidues)
    (hbt : ∀ st ∈ steps, ∀ l : List ℕ × List ℕ,
      ckksBootstrapResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        st.diags st.leaves l = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0))
    (ctIn acc : List ℕ × List ℕ)
    (hacc : acc = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)) :
    steps.foldl (fun cur st =>
        ckksMetaBootstrapStepResidues (2 ^ m) b s r ℓ_out q₀ K st.amp
          (bootstrapKeysResidues P keys top) st.diags st.leaves ctIn cur) acc =
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
  induction steps generalizing acc with
  | nil => exact hacc
  | cons st sts ih =>
    refine ih (fun s hs => hbt s (by simp [hs])) _ ?_
    dsimp only [ckksMetaBootstrapStepResidues]
    rw [hbt st (by simp)]
    exact hsub _ _ hacc rfl

private theorem ckksBootstrapResidues_qTop1 {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hqTop : P.q (ℓ_out + r + b + s + 1) = 1) (htop : ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (l : List ℕ × List ℕ) (ct : Ciphertext (2 ^ m) q₀) :
    ckksBootstrapResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) l =
      ctResidues (ckksBootstrap P keys diags c ct) := by
  have hmr : ctResidues (modRaise q₀ (P.q (ℓ_out + r + b + s + 1)) ct) =
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := ctResidues_q1 P hqTop _
  rw [ckksBootstrapResidues, ckksBootstrap_eq_fromRaised]
  dsimp only [bootstrapKeysResidues]
  rw [show (leveledKeysResidues P keys.rlk top).qs.getD (ℓ_out + r + b + s + 1) 0 = 1 from
      (leveledKeys_qs_getD P keys.rlk htop).trans hqTop,
    modRaiseResidues_q1, ← hmr]
  exact ckksBootstrapFromRaisedResidues_eq P keys (fun _ _ => htop) diags c _

private theorem ckksBootstrapResidues_m0 {b s r ℓ_out q₀ top : ℕ} (P : LeveledParams 0)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (d : CKKSBootstrapDiagsResidues) (lv : List (List ℤ)) (l : List ℕ × List ℕ) :
    ckksBootstrapResidues (2 ^ 0) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top) d lv l =
      ([0], [0]) := by
  rw [ckksBootstrapResidues, ckksBootstrapFromRaisedResidues]
  exact slotToCoeff_one_eq _ _ _ _ _ _ _ _

private theorem ckksBootstrapResidues_zero_of_q0 {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (htop' : ℓ_out + r + b + s + 1 ≤ top) (diags : BootstrapDiags m)
    (c : Fin (2 ^ (b + s)) → ℝ) :
    ckksBootstrapResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (ctResidues (0 : Ciphertext (2 ^ m) q₀)) =
      ctResidues (ckksBootstrap P keys diags c (0 : Ciphertext (2 ^ m) q₀)) := by
  have hm : modRaiseResidues (2 ^ m) q₀ (P.q (ℓ_out + r + b + s + 1))
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
    simp [modRaiseResidues, padResidues_eq_replicate_zero (2 ^ m) q₀ (List.replicate (2 ^ m) 0)
      fun _ => List.eq_of_mem_replicate, valMinAbsResidue]
  rw [ckksBootstrapResidues, ckksBootstrap_eq_fromRaised]
  dsimp only [bootstrapKeysResidues]
  rw [leveledKeys_qs_getD P keys.rlk htop', show modRaise q₀ _ (0 : Ciphertext (2 ^ m) q₀) = 0 by
    ext i <;> simp [modRaise, castPoly, centerLiftPoly], ctResidues_zero, hm, ← ctResidues_zero]
  exact ckksBootstrapFromRaisedResidues_eq P keys (fun _ _ => htop') diags c _

private theorem ckksMetaBootstrapStep_m0 {b s r ℓ_out q₀ K M top : ℕ} (P : LeveledParams 0)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diagsStep : BootstrapDiags 0) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ 0) q₀) (ct_cur : Ciphertext (2 ^ 0) (P.q ℓ_out)) :
    ckksMetaBootstrapStepResidues (2 ^ 0) b s r ℓ_out q₀ K M (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diagsStep) (chebBSGSLeafCoeffs P b s (ℓ_out + r) cStep)
        (ctResidues ct_in) (ctResidues ct_cur) =
      ctResidues (ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur) := by
  have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
  have h2 := (ckksBootstrapResidues_eq (top := top) P keys (fun h => absurd rfl h)
    (fun h => absurd rfl h) diagsStep cStep ((M : ZMod q₀) • (modRaise (P.q ℓ_out) q₀ ct_cur -
      (K : ZMod q₀) • ct_in))).symm.trans (ckksBootstrapResidues_m0 P keys _ _ _)
  rw [ckksMetaBootstrapStepResidues, ckksMetaBootstrapStep_def, show ckksBootstrap P keys
    diagsStep cStep _ = 0 from Ciphertext.ext (negacyclic_eq_zero_of_polyResidues _ (congrArg
    Prod.fst h2)) (negacyclic_eq_zero_of_polyResidues _ (congrArg Prod.snd h2))]
  dsimp only
  rw [ckksBootstrapResidues_m0 (q₀ := q₀) (top := top) P keys _ _ _,
    show ct_cur - 0 = ct_cur from Ciphertext.ext (by simp) (by simp)]
  by_cases h : ℓ_out ≤ top
  · rw [show (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0 = P.q ℓ_out from
      leveledKeys_qs_getD P keys.rlk h, ← List.replicate_one,
      ← ctResidues_zero (d := 1) (q := P.q ℓ_out),
      ctSubResidues_eq, show ct_cur - 0 = ct_cur from Ciphertext.ext (by simp) (by simp)]
  · simp [bootstrapKeysResidues, leveledKeysResidues, List.getD_eq_getElem?_getD,
      show ¬ℓ_out < top + 1 by omega, ctSubResidues, subResidues, ctResidues, polyResidues]

/-- `ckksMetaBootstrapStepResidues` agrees with
`ctResidues (CKKS.ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur)`. -/
theorem ckksMetaBootstrapStepResidues_eq {m b s r ℓ_out q₀ K M top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → M ≠ 0 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out)) :
    ckksMetaBootstrapStepResidues (2 ^ m) b s r ℓ_out q₀ K M (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diagsStep) (chebBSGSLeafCoeffs P b s (ℓ_out + r) cStep)
        (ctResidues ct_in) (ctResidues ct_cur) =
      ctResidues (ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur) := by
  have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
  by_cases hm : m = 0
  · subst hm
    exact ckksMetaBootstrapStep_m0 P keys diagsStep cStep ct_in ct_cur
  by_cases hq : P.q ℓ_out = 1
  · dsimp only [ckksMetaBootstrapStepResidues, ckksBootstrapResidues]
    rw [ctResidues_q1 P hq, ctResidues_q1 P hq, bootstrapFromRaised_q1 P keys hq diagsStep cStep _]
    simp [ctSubResidues, subResidues_replicate_zero]
  dsimp only [ckksMetaBootstrapStepResidues]
  rw [ckksMetaBootstrapStep_def, show (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0 =
    P.q ℓ_out from leveledKeys_qs_getD P keys.rlk (Nat.le_trans (by omega) (htop hm hq))]
  by_cases hM : M = 0
  · subst hM
    rw [Nat.cast_zero, (show ctScalarMulResidues q₀ 0 _ = (List.replicate (2 ^ m) 0,
      List.replicate (2 ^ m) 0) by simp [ctScalarMulResidues, ctSubResidues, subResidues,
        modRaiseResidues, padResidues, ctResidues, polyResidues, Function.comp_def,
        List.map_const']), ← ctResidues_zero (d := 2 ^ m) (q := q₀),
      ckksBootstrapResidues_zero_of_q0 P keys (htop hm hq), show ((0 : ℕ) : ZMod q₀) •
        (modRaise (P.q ℓ_out) q₀ ct_cur - (K : ZMod q₀) • ct_in) = 0 from
        Ciphertext.ext (by simp) (by simp), ctSubResidues_eq]
  by_cases hqTop : P.q (ℓ_out + r + b + s + 1) = 1
  · rw [ckksBootstrapResidues_qTop1 P keys hqTop (htop hm hq) diagsStep cStep, ctSubResidues_eq]
  have : NeZero q₀ := ⟨hq₀ hm hq hM hqTop⟩
  have hs (n : ℕ) (x : Ciphertext (2 ^ m) q₀) :=
    Int.cast_natCast (R := ZMod q₀) n ▸ ctScalarMulResidues_eq (n : ℤ) x
  rw [modRaiseResidues_eq (fun _ _ => (P.q_pos _).ne') (fun _ _ => hq₀ hm hq hM hqTop), hs K ct_in,
    ctSubResidues_eq, hs M, ckksBootstrapResidues_eq P keys (fun _ _ _ => hq₀ hm hq hM hqTop)
      (fun _ _ => htop hm hq), ctSubResidues_eq]

/-- `ckksMetaBootstrapResidues` agrees with
`ctResidues (CKKS.ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in)`. -/
theorem ckksMetaBootstrapResidues_eq {m b s r ℓ_out q₀ K top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ) :
    ∀ (t : ℕ) (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
      (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
      (_hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 →
        (2 < P.q (ℓ_out + r + b + s + 1) ∨
          (P.q (ℓ_out + r + b + s + 1) ≠ 1 ∧ ∃ k : Fin t, M k ≠ 0)) → q₀ ≠ 0)
      (_htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
      (ct_in : Ciphertext (2 ^ m) q₀),
      ckksMetaBootstrapResidues (2 ^ m) b s r ℓ_out q₀ K (bootstrapKeysResidues P keys top)
          (bootstrapDiagsResidues diags0) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0)
          (List.ofFn fun i : Fin t =>
            metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i))
          (ctResidues ct_in) =
        ctResidues (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in)
  | 0, _, _, _, hq₀, htop, ct_in => by
      simp only [ckksMetaBootstrapResidues, List.ofFn_zero, List.foldl_nil, ckksMetaBootstrap]
      exact ckksBootstrapResidues_eq P keys (fun hm hq hgt => hq₀ hm hq (Or.inl hgt)) htop
        diags0 c0 ct_in
  | t + 1, M, diagsStep, cStep, hq₀, htop, ct_in => by
      have ih := ckksMetaBootstrapResidues_eq (K := K) P keys diags0 c0 t
        (fun i => M i.castSucc) (fun i => diagsStep i.castSucc) (fun i => cStep i.castSucc)
        (fun hm hq h => hq₀ hm hq (h.elim Or.inl fun ⟨h1, k, hk⟩ =>
          Or.inr ⟨h1, k.castSucc, hk⟩)) htop ct_in
      rw [ckksMetaBootstrapResidues, List.ofFn_succ']
      dsimp only
      rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← ckksMetaBootstrapResidues, ih, ckksMetaBootstrap]
      exact ckksMetaBootstrapStepResidues_eq P keys
        (fun hm hq hM hne => hq₀ hm hq (Or.inr ⟨hne, Fin.last t, hM⟩))
        htop (diagsStep (Fin.last t)) (cStep (Fin.last t)) ct_in _

private theorem ckksMetaBootstrapResidues_qTop1 {m b s r ℓ_out q₀ K top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hqTop : P.q (ℓ_out + r + b + s + 1) = 1) (htop : ℓ_out + r + b + s + 1 ≤ top)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (ctIn : List ℕ × List ℕ) (ct : Ciphertext (2 ^ m) q₀) :
    ∀ (t : ℕ) (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
      (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ),
      ckksMetaBootstrapResidues (2 ^ m) b s r ℓ_out q₀ K (bootstrapKeysResidues P keys top)
          (bootstrapDiagsResidues diags0) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0)
          (List.ofFn fun i : Fin t =>
            metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i)) ctIn =
        ctResidues (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct)
  | 0, _, _, _ => by
      simpa only [ckksMetaBootstrapResidues, List.ofFn_zero, List.foldl_nil, ckksMetaBootstrap]
        using ckksBootstrapResidues_qTop1 P keys hqTop htop diags0 c0 ctIn ct
  | t + 1, M, diagsStep, cStep => by
      have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
      rw [ckksMetaBootstrapResidues, List.ofFn_succ']
      dsimp only
      rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← ckksMetaBootstrapResidues,
        ckksMetaBootstrapResidues_qTop1 (K := K) P keys hqTop htop diags0 c0 ctIn ct t
          (fun i => M i.castSucc) (fun i => diagsStep i.castSucc) (fun i => cStep i.castSucc),
        ckksMetaBootstrap, ckksMetaBootstrapStepResidues, ckksMetaBootstrapStep_def]
      dsimp only [metaStepResidues]
      rw [show (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0 = P.q ℓ_out from
          leveledKeys_qs_getD P keys.rlk (by omega : ℓ_out ≤ top),
        ckksBootstrapResidues_qTop1 P keys hqTop htop (diagsStep (Fin.last t))
          (cStep (Fin.last t)), ctSubResidues_eq]

/-- `ckksMetaBootstrapDecryptResidues` agrees with centered integer decryption of
`CKKS.ckksMetaBootstrap`. -/
theorem ckksMetaBootstrapDecryptResidues_eq {m b s r ℓ_out q₀ K t top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksMetaBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ K (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags0) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0)
        (List.ofFn fun i : Fin t =>
          metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i))
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
        (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  refine decryptInt_of_ct_eq (top := top) P keys (fun hm hq => Nat.le_trans (by omega) (htop hm hq))
    s_key _ _ (fun hm => by
      subst hm
      have hz (l : List ℕ × List ℕ) := metaFold_zero (K := K) (q₀ := q₀) (top := top) P keys
        (fun _ _ ha hc => by
          rw [ha, hc]
          simp [ctSubResidues, subResidues])
        (List.ofFn fun i : Fin t =>
          metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i))
        (fun st _ l' => ckksBootstrapResidues_m0 P keys st.diags st.leaves l') l ([0], [0])
        (ckksBootstrapResidues_m0 (q₀ := q₀) (top := top) P keys
          (bootstrapDiagsResidues diags0) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0) l)
      exact ⟨hz _, (ckksMetaBootstrapResidues_eq P keys diags0 c0 t M diagsStep cStep
        (fun h => absurd rfl h) (fun h => absurd rfl h) _).symm.trans (hz _)⟩)
    (fun hq => metaFold_zero (K := K) P keys
      (fun _ _ ha hc => by
        rw [ha, hc]
        simp [ctSubResidues, subResidues_replicate_zero])
      _ (fun _ hm _ => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
        exact bootstrapFromRaised_q1 P keys hq (diagsStep i) (cStep i) _)
      _ _ (bootstrapFromRaised_q1 P keys hq diags0 c0 _))
    (fun hm hq => by
      by_cases hqTop : P.q (ℓ_out + r + b + s + 1) = 1
      · exact ckksMetaBootstrapResidues_qTop1 P keys hqTop (htop hm hq) diags0 c0 _ _ t M
          diagsStep cStep
      · rw [ckksEncrypt_of_ne_zero (hq₀ hm hq hqTop)]
        exact ckksMetaBootstrapResidues_eq P keys diags0 c0 t M diagsStep cStep
          (fun _ _ _ => hq₀ hm hq hqTop) htop _)

/-- Decoding `ckksMetaBootstrapDecryptResidues` at arbitrary `Δ : ℝ` agrees with `CKKS.decrypt`
on `ckksMetaBootstrap` (unconditional at `m = 0` or `Δ = 0`). -/
theorem decode_ckksMetaBootstrapDecryptResidues_eq_decrypt {m b s r ℓ_out q₀ K t top : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (Δ : ℝ)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksMetaBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ K
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags0)
          (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0)
          (List.ofFn fun i : Fin t =>
            metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
        (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep
          (encrypt (castPoly s_key) a msg e)) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ (castPoly s_key) _ _ fun hd2 hΔ =>
    let hm : m ≠ 0 := fun h => absurd (h ▸ hd2) (by decide)
    ckksMetaBootstrapDecryptResidues_eq P keys (fun _ => hq₀ hm hΔ) (fun _ => htop hm hΔ)
      diags0 c0 M diagsStep cStep s_key a msg e

/-- End-to-end approximate decryption error bound chaining `ckksMetaBootstrapDecryptResidues`
to `CKKS.decrypt_ckksMetaBootstrap_error_le`. -/
theorem decode_ckksMetaBootstrapDecryptResidues_error_le {m b s r ℓ_out q₀ B_v K top : ℕ}
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ) (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ} (hΔ_msg : 0 < Δ_msg) (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (a : Negacyclic (ZMod q₀) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |(msg + e).coeffs i| ≤ B_v)
    (hM : ∀ k : Fin t, 1 ≤ M k) (hBcur : ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (hnowrap : (K : ℝ) * (B_v : ℝ) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decode (pow_ne_zero m two_ne_zero) ((K : ℝ) * Δ_msg) (Negacyclic.ofCoeffs fun i =>
        (ckksMetaBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ K
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags0)
          (chebBSGSLeafCoeffs P b s (ℓ_out + r) c0)
          (List.ofFn fun i : Fin t =>
            metaStepResidues (r := r) (ℓ_out := ℓ_out) P (M i) (diagsStep i) (cStep i))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
          cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg) := by
  rw [decode_ckksMetaBootstrapDecryptResidues_eq_decrypt P ((K : ℝ) * Δ_msg) keys
    (fun _ _ _ _ => by omega) (fun _ _ => htop) diags0 c0 M diagsStep cStep s_key a msg e]
  exact decrypt_ckksMetaBootstrap_error_le hBv hK_pos P s_key keys hkeys diags0 c0 t hdiv M B_cur
    diagsStep cStep B_range0 B_rangeStep hΔ_msg hBr0 hK0 hdiags0 happrox0
    (encrypt (castPoly s_key) a msg e) (msg + e) z hv_in (by rw [phase_encrypt, map_add])
    hM hBcur hBr hKr hdS haS hBstep hnowrap j hz

/-! ### 5. Composite Arcsin-`EvalMod` Bootstrapping Exactness -/

private theorem arcsinPoly_q1_eq {m ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (hq : P.q ℓ = 1)
    (cs : List ℤ) (cts : List (List ℕ × List ℕ))
    (hcts : ∀ c ∈ cts, c.1.length = 2 ^ m ∧ c.2.length = 2 ^ m)
    (ct₁ ct₂ : List ℕ × List ℕ) (spec : Ciphertext (2 ^ m) (P.q ℓ)) :
    let K := leveledKeysResidues P rlk top
    ctAddResidues (K.qs.getD ℓ 0)
        (ckksLinCombRescaleResidues (2 ^ m) (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) cs cts)
        (ckksMulRescaleResidues (2 ^ m) (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
          (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) []) ct₁ ct₂) =
      ctResidues spec := by
  have hq0 := (keys_q1 (top := top) P rlk hq).1
  rw [ctResidues_q1 P hq]
  dsimp only
  rw [(linComb_len_q1 _ _ _ _ _ (fun c hc => ⟨(hcts c hc).1.ge, (hcts c hc).2.ge⟩)).2 hq0,
    (mulRescale_len_q1 _ _ _ _ _ _ _ _).2 hq0]
  exact ctAddResidues_ctZ (2 ^ m) _

/-- `ckksArcsinPoly3Residues` agrees with `ctResidues (CKKS.ckksArcsinPoly3 P rlk ℓ ct)`. -/
theorem ckksArcsinPoly3Residues_eq {m ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + 2 ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + 2))) :
    ckksArcsinPoly3Residues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (round (P.Δ (ℓ + 2) * (1 / 6))) (ctResidues ct) =
      ctResidues (ckksArcsinPoly3 P rlk ℓ ct) := by
  by_cases hq : P.q ℓ = 1
  · exact arcsinPoly_q1_eq P rlk hq _ _ (fun _ hc => List.mem_singleton.mp hc ▸
      (linComb_len_q1 (2 ^ m) _ _ _ _
        (by simp [ctResidues, polyResidues])).1) _ _ _
  · have htop' := htop hq
    have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
    have hlc := ckksLinCombRescaleResidues_eq P (ℓ := ℓ + 1) (![1 / 6] : Fin 1 → ℝ) ![ct]
    rw [ckksArcsinPoly3Residues, ckksArcsinPoly3_def]
    dsimp only [leveledKeysResidues]
    repeat' rw [List.getD_ofFn_of_lt _ (by omega : _ < top + 1)]
    simp only [Fin.val_mk]
    rw [ckksMulRescaleResidues_eq_mulRescale P rlk (ℓ + 1) ct ct,
      ckksDropLevelResidues_eq, ckksDropLevelResidues_eq,
      show ckksLinCombRescaleResidues (2 ^ m) (P.q (ℓ + 2)) (P.q (ℓ + 1))
          [round (P.Δ (ℓ + 2) * (1 / 6))] [ctResidues ct] =
        ctResidues (ckksLinCombRescale P (ℓ + 1) ![1 / 6] ![ct]) by
          simpa only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero] using hlc,
      ckksMulRescaleResidues_eq_mulRescale P rlk ℓ, ctAddResidues_eq]

/-- `ckksArcsinPoly5Residues` agrees with `ctResidues (CKKS.ckksArcsinPoly5 P rlk ℓ ct)`. -/
theorem ckksArcsinPoly5Residues_eq {m ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + 3 ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3))) :
    ckksArcsinPoly5Residues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (round (P.Δ (ℓ + 2) * (1 / 6))) (round (P.Δ (ℓ + 3) * (3 / 40))) (ctResidues ct) =
      ctResidues (ckksArcsinPoly5 P rlk ℓ ct) := by
  by_cases hq : P.q ℓ = 1
  · exact arcsinPoly_q1_eq P rlk hq _ _ (fun _ hc => List.mem_singleton.mp hc ▸
      (linComb_len_q1 (2 ^ m) _ _ _ _ (fun _ hc =>
        have hl := (linComb_len_q1 (2 ^ m) _ _ _ _
          (by simp [ctResidues, polyResidues])).1
        (List.mem_singleton.mp hc) ▸ ⟨hl.1.ge, hl.2.ge⟩)).1) _ _ _
  · have htop' := htop hq
    have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
    have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
    have hlc1 (c0 : ℝ) (k : ℕ) (x : Ciphertext (2 ^ m) (P.q (k + 1))) :
        ckksLinCombRescaleResidues (2 ^ m) (P.q (k + 1)) (P.q k)
          [round (P.Δ (k + 1) * c0)] [ctResidues x] =
        ctResidues (ckksLinCombRescale P k ![c0] ![x]) := by
      simpa only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero] using
        ckksLinCombRescaleResidues_eq P (ℓ := k) (![c0] : Fin 1 → ℝ) ![x]
    rw [ckksArcsinPoly5Residues, ckksArcsinPoly5_def]
    dsimp only [leveledKeysResidues]
    repeat' rw [List.getD_ofFn_of_lt _ (by omega : _ < top + 1)]
    simp only [Fin.val_mk]
    rw [ckksMulRescaleResidues_eq_mulRescale P rlk (ℓ + 2) ct ct, ckksDropLevelResidues_eq,
      hlc1 (3 / 40) (ℓ + 2) ct, ckksMulRescaleResidues_eq_mulRescale P rlk (ℓ + 1),
      hlc1 (1 / 6) (ℓ + 1), ckksDropLevelResidues_eq, ckksDropLevelResidues_eq, ctAddResidues_eq,
      ckksDropLevelResidues_eq, ckksMulRescaleResidues_eq_mulRescale P rlk ℓ, ctAddResidues_eq]

private noncomputable def arcsinBootSpec {m b s r ℓ_out k q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + k + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (fSpec : Ciphertext (2 ^ m) (P.q (ℓ_out + k)) → Ciphertext (2 ^ m) (P.q ℓ_out))
    (ctIn : Ciphertext (2 ^ m) q₀) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ctR := modRaise q₀ (P.q (ℓ_out + k + r + b + s + 1)) ctIn
  let c2s d' := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s d' ctR
  slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true)
    (fSpec (ckksEvalMod P keys.rlk b s r (ℓ_out + k) c (c2s (diags.diagC2s false))))
    (fSpec (ckksEvalMod P keys.rlk b s r (ℓ_out + k) c (c2s (diags.diagC2s true))))

private theorem arcsinBoot_eq_of_poly {m b s r ℓ_out k q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + k + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (fRes : List ℕ × List ℕ → List ℕ × List ℕ)
    (fSpec : Ciphertext (2 ^ m) (P.q (ℓ_out + k)) → Ciphertext (2 ^ m) (P.q ℓ_out))
    (hf_z : P.q ℓ_out = 1 → ∀ ct,
      (∀ v ∈ (fRes ct).1, v = 0) ∧ (∀ v ∈ (fRes ct).2, v = 0))
    (hf_eq : P.q ℓ_out ≠ 1 → ℓ_out + k ≤ top → ∀ ct,
      fRes (ctResidues ct) = ctResidues (fSpec ct))
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + k + r + b + s + 1) → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + k + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksBootstrapFromRaisedWithResidues (2 ^ m) b s r ℓ_out k (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + k + r) c) fRes
        (modRaiseResidues (2 ^ m) q₀
          ((bootstrapKeysResidues P keys top).leveled.qs.getD (ℓ_out + k + r + b + s + 1) 0)
          (ctResidues ct_in)) =
      ctResidues (arcsinBootSpec P keys diags c fSpec ct_in) := by
  by_cases hm : m = 0
  · subst hm
    refine (slotToCoeff_one_eq _ _ _ _ _ _ _ _).trans ?_
    rw [arcsinBootSpec]
    dsimp only
    rw [← slotToCoeffResidues_eq (m := 0) (fun h => absurd rfl h)]
    exact (slotToCoeff_one_eq _ _ _ _ _ _ _ _).symm
  · by_cases hq : P.q ℓ_out = 1
    · rw [ctResidues_q1 P hq]
      dsimp only [ckksBootstrapFromRaisedWithResidues, bootstrapKeysResidues]
      exact slotToCoeff_zero_of_le_one _ _ _ _ (keys_q1 (top := top) P keys.rlk hq).1
        _ _ _ _ _ (fun _ => (hf_z hq _).2) (fun _ => (hf_z hq _).2)
    · have htop' := htop hm hq
      dsimp only [ckksBootstrapFromRaisedWithResidues, arcsinBootSpec, bootstrapKeysResidues,
        bootstrapDiagsResidues]
      rw [leveledKeys_qs_getD P keys.rlk htop',
        leveledKeys_qs_getD P keys.rlk (by omega : ℓ_out ≤ top),
        modRaiseResidues_eq (fun _ hgt => hq₀ hm hq hgt) (fun _ _ => (P.q_pos _).ne'),
        coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
        coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
        ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
        ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
        hf_eq hq (by omega), hf_eq hq (by omega),
        slotToCoeffResidues_eq (fun _ => (P.q_pos _).ne')]

private theorem arcsinBootDecrypt_of_poly {m b s r ℓ_out k q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + k + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (fRes : List ℕ × List ℕ → List ℕ × List ℕ)
    (fSpec : Ciphertext (2 ^ m) (P.q (ℓ_out + k)) → Ciphertext (2 ^ m) (P.q ℓ_out))
    (hf_z : P.q ℓ_out = 1 → ∀ ct,
      (∀ v ∈ (fRes ct).1, v = 0) ∧ (∀ v ∈ (fRes ct).2, v = 0))
    (hf_eq : P.q ℓ_out ≠ 1 → ℓ_out + k ≤ top → ∀ ct,
      fRes (ctResidues ct) = ctResidues (fSpec ct))
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + k + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + k + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    let qOut := (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0
    let sIn := (List.ofFn s_key.coeffs).map fun c => (c % (q₀ : ℤ)).toNat
    let sOut := (List.ofFn s_key.coeffs).map fun c => (c % (qOut : ℤ)).toNat
    let ctIn := ckksEncryptResidues (2 ^ m) q₀ sIn (polyResidues a.coeffs)
      (List.ofFn msg.coeffs) (List.ofFn e.coeffs)
    ckksDecryptIntResidues (2 ^ m) qOut sOut
        (ckksBootstrapFromRaisedWithResidues (2 ^ m) b s r ℓ_out k
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + k + r) c) fRes
          (modRaiseResidues (2 ^ m) q₀
            ((bootstrapKeysResidues P keys top).leveled.qs.getD (ℓ_out + k + r + b + s + 1) 0)
            ctIn)) =
      List.ofFn (centerLiftPoly ((arcsinBootSpec P keys diags c fSpec
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs :=
  decryptInt_of_ct_eq (top := top) P keys (fun hm hq => Nat.le_trans (by omega) (htop hm hq))
    s_key _ _
    (fun hm => by
      subst hm
      exact ⟨slotToCoeff_one_eq _ _ _ _ _ _ _ _,
        (arcsinBoot_eq_of_poly P keys fRes fSpec hf_z hf_eq (fun h => absurd rfl h)
          (fun h => absurd rfl h) diags c
          (encrypt (castPoly s_key) a msg e)).symm.trans (slotToCoeff_one_eq _ _ _ _ _ _ _ _)⟩)
    (fun hq => by
      dsimp only [ckksBootstrapFromRaisedWithResidues, bootstrapKeysResidues]
      exact slotToCoeff_zero_of_le_one _ _ _ _ (keys_q1 (top := top) P keys.rlk hq).1
        _ _ _ _ _ (fun _ => (hf_z hq _).2) (fun _ => (hf_z hq _).2))
    (fun hm hq => by
      by_cases hqTop : P.q (ℓ_out + k + r + b + s + 1) = 1
      · have htop' := htop hm hq
        have hmr (l : List ℕ × List ℕ) :
            modRaiseResidues (2 ^ m) q₀ (P.q (ℓ_out + k + r + b + s + 1)) l =
            ctResidues (modRaise q₀ (P.q (ℓ_out + k + r + b + s + 1))
              (encrypt (castPoly s_key) a msg e)) := by
          rw [ctResidues_q1 P hqTop, hqTop, modRaiseResidues_q1]
        dsimp only [ckksBootstrapFromRaisedWithResidues, arcsinBootSpec, bootstrapKeysResidues,
          bootstrapDiagsResidues]
        rw [leveledKeys_qs_getD P keys.rlk htop',
          leveledKeys_qs_getD P keys.rlk (by omega : ℓ_out ≤ top), hmr,
          coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
          coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
          ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
          ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
          hf_eq hq (by omega), hf_eq hq (by omega),
          slotToCoeffResidues_eq (fun _ => (P.q_pos _).ne')]
      · rw [ckksEncrypt_of_ne_zero (hq₀ hm hq hqTop)]
        exact arcsinBoot_eq_of_poly P keys fRes fSpec hf_z hf_eq (fun _ _ _ => hq₀ hm hq hqTop)
          htop diags c _)

private theorem arcsinPoly_all_zero (d ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (hq : K.qs.getD ℓ 0 ≤ 1) (cs : List ℤ) (cts : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) :
    let u := ckksLinCombRescaleResidues d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) cs cts
    let m := ckksMulRescaleResidues d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
      (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) []) ct₁ ct₂
    (∀ v ∈ (ctAddResidues (K.qs.getD ℓ 0) u m).1, v = 0) ∧
      (∀ v ∈ (ctAddResidues (K.qs.getD ℓ 0) u m).2, v = 0) :=
  ctAdd_all_zero _ _ _
    (by
      unfold ckksLinCombRescaleResidues
      split_ifs
      · exact ⟨fun _ => List.eq_of_mem_replicate, fun _ => List.eq_of_mem_replicate⟩
      · exact ⟨ctModSwitch_all_zero _ _ hq _, ctModSwitch_all_zero _ _ hq _⟩)
    (by
      rw [(mulRescale_len_q1 _ _ _ _ _ _ _ _).2 hq]
      exact ⟨fun _ => List.eq_of_mem_replicate, fun _ => List.eq_of_mem_replicate⟩)

private theorem ckksArcsinPoly3_all_zero {m ℓ_out top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (c1_6 : ℤ)
    (hq : P.q ℓ_out = 1) (ct : List ℕ × List ℕ) :
    (∀ v ∈ (ckksArcsinPoly3Residues (2 ^ m) ℓ_out (leveledKeysResidues P rlk top) c1_6 ct).1,
      v = 0) ∧
    (∀ v ∈ (ckksArcsinPoly3Residues (2 ^ m) ℓ_out (leveledKeysResidues P rlk top) c1_6 ct).2,
      v = 0) :=
  arcsinPoly_all_zero _ _ _ (keys_q1 (top := top) P rlk hq).1 _ _ _ _

private theorem ckksArcsinPoly5_all_zero {m ℓ_out top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (c1_6 c3_40 : ℤ)
    (hq : P.q ℓ_out = 1) (ct : List ℕ × List ℕ) :
    (∀ v ∈ (ckksArcsinPoly5Residues (2 ^ m) ℓ_out (leveledKeysResidues P rlk top) c1_6 c3_40 ct).1,
      v = 0) ∧
    (∀ v ∈ (ckksArcsinPoly5Residues (2 ^ m) ℓ_out (leveledKeysResidues P rlk top) c1_6 c3_40 ct).2,
      v = 0) :=
  arcsinPoly_all_zero _ _ _ (keys_q1 (top := top) P rlk hq).1 _ _ _ _

/-- `ckksArcsinBootstrap3Residues` agrees with
`ctResidues (CKKS.ckksArcsinBootstrap3 P keys diags c ct_in)`. -/
theorem ckksArcsinBootstrap3Residues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + 2 + r + b + s + 1) → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 2 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap3Residues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + 2 + r) c)
        (round (P.Δ (ℓ_out + 2) * (1 / 6))) (ctResidues ct_in) =
      ctResidues (ckksArcsinBootstrap3 P keys diags c ct_in) := by
  rw [ckksArcsinBootstrap3Residues, ckksArcsinBootstrap3_def]
  exact arcsinBoot_eq_of_poly P keys _ _ (ckksArcsinPoly3_all_zero P keys.rlk _)
    (fun _ ht => ckksArcsinPoly3Residues_eq (top := top) P keys.rlk (fun _ => ht))
    hq₀ htop diags c ct_in

/-- `ckksArcsinBootstrap5Residues` agrees with
`ctResidues (CKKS.ckksArcsinBootstrap5 P keys diags c ct_in)`. -/
theorem ckksArcsinBootstrap5Residues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + 3 + r + b + s + 1) → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 3 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap5Residues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + 3 + r) c)
        (round (P.Δ (ℓ_out + 2) * (1 / 6))) (round (P.Δ (ℓ_out + 3) * (3 / 40)))
        (ctResidues ct_in) =
      ctResidues (ckksArcsinBootstrap5 P keys diags c ct_in) := by
  rw [ckksArcsinBootstrap5Residues, ckksArcsinBootstrap5_def]
  exact arcsinBoot_eq_of_poly P keys _ _ (ckksArcsinPoly5_all_zero P keys.rlk _ _)
    (fun _ ht => ckksArcsinPoly5Residues_eq (top := top) P keys.rlk (fun _ => ht))
    hq₀ htop diags c ct_in

/-- `ckksArcsinBootstrap3DecryptResidues` agrees with centered integer decryption of
`CKKS.ckksArcsinBootstrap3`. -/
theorem ckksArcsinBootstrap3DecryptResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + 2 + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 2 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksArcsinBootstrap3DecryptResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + 2 + r) c)
        (round (P.Δ (ℓ_out + 2) * (1 / 6)))
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
        (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksArcsinBootstrap3 P keys diags c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  rw [ckksArcsinBootstrap3DecryptResidues]
  dsimp only [ckksArcsinBootstrap3Residues]
  rw [ckksArcsinBootstrap3_def]
  exact arcsinBootDecrypt_of_poly P keys _ _ (ckksArcsinPoly3_all_zero P keys.rlk _)
    (fun _ ht => ckksArcsinPoly3Residues_eq (top := top) P keys.rlk (fun _ => ht))
    hq₀ htop diags c s_key a msg e

/-- `ckksArcsinBootstrap5DecryptResidues` agrees with centered integer decryption of
`CKKS.ckksArcsinBootstrap5`. -/
theorem ckksArcsinBootstrap5DecryptResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + 3 + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 3 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksArcsinBootstrap5DecryptResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + 3 + r) c)
        (round (P.Δ (ℓ_out + 2) * (1 / 6))) (round (P.Δ (ℓ_out + 3) * (3 / 40)))
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
        (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksArcsinBootstrap5 P keys diags c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  rw [ckksArcsinBootstrap5DecryptResidues]
  dsimp only [ckksArcsinBootstrap5Residues]
  rw [ckksArcsinBootstrap5_def]
  exact arcsinBootDecrypt_of_poly P keys _ _ (ckksArcsinPoly5_all_zero P keys.rlk _ _)
    (fun _ ht => ckksArcsinPoly5Residues_eq (top := top) P keys.rlk (fun _ => ht))
    hq₀ htop diags c s_key a msg e

/-- Decoding `ckksArcsinBootstrap3DecryptResidues` at an arbitrary scale `Δ : ℝ` agrees with
`CKKS.decrypt` on `ckksArcsinBootstrap3` (holding unconditionally at `m = 0` or `Δ = 0`). -/
theorem decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt {m b s r ℓ_out q₀ top : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (Δ : ℝ)
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + 2 + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 2 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksArcsinBootstrap3DecryptResidues (2 ^ m) b s r ℓ_out q₀
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + 2 + r) c) (round (P.Δ (ℓ_out + 2) * (1 / 6)))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
        (ckksArcsinBootstrap3 P keys diags c (encrypt (castPoly s_key) a msg e)) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ (castPoly s_key) _ _ fun hd2 hΔ =>
    let hm : m ≠ 0 := fun h => absurd (h ▸ hd2) (by decide)
    ckksArcsinBootstrap3DecryptResidues_eq P keys (fun _ => hq₀ hm hΔ) (fun _ => htop hm hΔ)
      diags c s_key a msg e

/-- Decoding `ckksArcsinBootstrap5DecryptResidues` at an arbitrary scale `Δ : ℝ` agrees with
`CKKS.decrypt` on `ckksArcsinBootstrap5` (holding unconditionally at `m = 0` or `Δ = 0`). -/
theorem decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt {m b s r ℓ_out q₀ top : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (Δ : ℝ)
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + 3 + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + 3 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksArcsinBootstrap5DecryptResidues (2 ^ m) b s r ℓ_out q₀
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + 3 + r) c)
          (round (P.Δ (ℓ_out + 2) * (1 / 6))) (round (P.Δ (ℓ_out + 3) * (3 / 40)))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
        (ckksArcsinBootstrap5 P keys diags c (encrypt (castPoly s_key) a msg e)) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ (castPoly s_key) _ _ fun hd2 hΔ =>
    let hm : m ≠ 0 := fun h => absurd (h ▸ hd2) (by decide)
    ckksArcsinBootstrap5DecryptResidues_eq P keys (fun _ => hq₀ hm hΔ) (fun _ => htop hm hΔ)
      diags c s_key a msg e

/-- End-to-end approximate decryption error bound chaining `ckksArcsinBootstrap3DecryptResidues`
to `CKKS.decrypt_ckksArcsinBootstrap3_error_le`. -/
theorem decode_ckksArcsinBootstrap3DecryptResidues_error_le {m b s r ℓ_out q₀ B_v top : ℕ}
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + 2 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (a : Negacyclic (ZMod q₀) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |(msg + e).coeffs i| ≤ B_v)
    (hnowrap : Δ_out * (B_v : ℝ) +
        ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decode (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (Negacyclic.ofCoeffs fun i =>
        (ckksArcsinBootstrap3DecryptResidues (2 ^ m) b s r ℓ_out q₀
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + 2 + r) c) (round (P.Δ (ℓ_out + 2) * (1 / 6)))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx / (Δ_out * Δ_msg) := by
  rw [decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt P (Δ_out * Δ_msg) keys
    (fun _ _ _ _ => by omega) (fun _ _ => htop) diags c s_key a msg e]
  exact decrypt_ckksArcsinBootstrap3_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg
    hK hdiags happrox (encrypt (castPoly s_key) a msg e) (msg + e) z hv_in
    (by rw [phase_encrypt, map_add]) hnowrap j hz

/-- End-to-end approximate decryption error bound chaining `ckksArcsinBootstrap5DecryptResidues`
to `CKKS.decrypt_ckksArcsinBootstrap5_error_le`. -/
theorem decode_ckksArcsinBootstrap5DecryptResidues_error_le {m b s r ℓ_out q₀ B_v top : ℕ}
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + 3 + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (a : Negacyclic (ZMod q₀) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |(msg + e).coeffs i| ≤ B_v)
    (hnowrap : Δ_out * (B_v : ℝ) +
        ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decode (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (Negacyclic.ofCoeffs fun i =>
        (ckksArcsinBootstrap5DecryptResidues (2 ^ m) b s r ℓ_out q₀
          (bootstrapKeysResidues P keys top) (bootstrapDiagsResidues diags)
          (chebBSGSLeafCoeffs P b s (ℓ_out + 3 + r) c)
          (round (P.Δ (ℓ_out + 2) * (1 / 6))) (round (P.Δ (ℓ_out + 3) * (3 / 40)))
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx / (Δ_out * Δ_msg) := by
  rw [decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt P (Δ_out * Δ_msg) keys
    (fun _ _ _ _ => by omega) (fun _ _ => htop) diags c s_key a msg e]
  exact decrypt_ckksArcsinBootstrap5_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg
    hK hdiags happrox (encrypt (castPoly s_key) a msg e) (msg + e) z hv_in
    (by rw [phase_encrypt, map_add]) hnowrap j hz

end Cslib.Crypto.RLWE.CKKS
