/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSort
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApproxNative
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip

/-!
# Native Residue Arithmetic and Exactness for Leveled CKKS Abs, Max, and Bitonic Sort

Core native residue-list definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, and
centered-integer-decryption equivalences for homomorphic absolute value, compare-swap, tournament
maximum, and Batcher bitonic merge and sort in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApproxNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative/Core.lean`. Uniform `@[fun_prop]`
polynomial-time certificates and concrete active, boundary, and input-separation witnesses live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative.lean` (background: [Batcher1968],
[CheonKimKimSong2017], [LeeLeeLeeKimNo2021]).

## Scope

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
with level-table bounds guarded on non-trivial output modulus/size:
`P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top` (`ckksAbsResidues_eq`, `ckksAbsDecryptResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top` (`ckksCompareSwapResidues_eq`,
`ckksCompareSwapDecryptResidues_eq`),
`n ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top` (`ckksBitonicCompareLayerResidues_eq`),
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top` (`ckksTournamentMaxResidues_eq`,
`ckksBitonicMergeResidues_eq`),
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top`
(`ckksBitonicSortResidues_eq`),
`(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top` (`ckksTournamentMaxDecryptResidues_eq`),
`(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top`
(`ckksBitonicSortDecryptResidues_eq`), the matching `m ≠ 0 →` guarded variants for the four
`decode_*_eq_decrypt` bridges, unconditional level bounds on
`decode_ckksAbsDecryptResidues_error_le` and `decode_ckksCompareSwapDecryptResidues_error_le`, and
`2 < P.q ℓ →` guarded level bounds on `decode_ckksTournamentMaxDecryptResidues_error_le` and
`decode_ckksBitonicSortDecryptResidues_error_le` (where `j : Fin (2 ^ m / 2)` forces `m ≥ 1`,
`r ≥ 1` gives `*Err ≥ 2`, and `r = 0, P.q ℓ ≤ 2` forces `msg + e = 0`). `leveledKeysResidues`,
`reluRoundLeaves`, `stageRoundLeaves`, and `CKKS.decode` are `noncomputable`. The eight
`CKKS.decode` / error-bound bridges and eleven
uniform `@[fun_prop]` polynomial-time certificates live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative.lean`. Noise bounds and real
approximation bounds are chained directly from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`. Bootstrapping between layers,
non-power-of-two padding, and IND-CPA security reductions are out of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSPlainInput`, `Cslib.Crypto.RLWE.CKKS.encCKKSPlainInput`: named
  `@[ext]` record and binary encoding for plaintext encryption inputs `(a, msg, e)`.
* `Cslib.Crypto.RLWE.CKKS.reluRoundLeaves` (noncomputable),
  `Cslib.Crypto.RLWE.CKKS.stageRoundLeaves` (noncomputable): precomputed per-round/layer leaf
  tables for `ckksReluResidues`.
* `Cslib.Crypto.RLWE.CKKS.ckksAbsResidues`, `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicCompareLayerResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicLayerStepResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicMergeResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortResidues`: native residue-list leveled CKKS evaluators.
* `Cslib.Crypto.RLWE.CKKS.ckksAbsDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortDecryptResidues`: end-to-end encrypt-evaluate-centered-
  integer-decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksAbsResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicCompareLayerResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicMergeResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortResidues_eq`: exact semantic equivalences against
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`.
* `Cslib.Crypto.RLWE.CKKS.ckksAbsDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortDecryptResidues_eq`: exact centered-integer-decryption
  equivalences.
* `Cslib.Crypto.RLWE.CKKS.ckksBitonicLayerStepResidues_length`: length preservation of
  `ckksBitonicLayerStepResidues`.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Conference
  Proceedings, vol. 32, pp. 307–314, 1968.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, pp. 618–647,
  Springer International Publishing, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.BitonicSort Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Input Record, Precomputed Leaf Tables, and Native Operations -/

/-- Plaintext encryption input triple `(a, msg, e)` in native residue-list representation. -/
@[ext]
structure CKKSPlainInput where
  /-- Uniform mask residues `a` modulo the input level modulus. -/
  a : List ℕ
  /-- Signed integer message coefficients `msg`. -/
  msg : List ℤ
  /-- Signed integer encryption error coefficients `e`. -/
  e : List ℤ

/-- Binary encoding of `CKKSPlainInput`. -/
enc_structure encCKKSPlainInput : CKKSPlainInput where
  a : (encList encNat), msg : (encList encIntBin), e : (encList encIntBin)

/-- Precomputed `(stepLeaves, compLeaves)` leaf-coefficient tables for `ckksReluResidues` at output
level `ℓ` with `k` sign iterations. -/
@[expose] noncomputable def reluRoundLeaves {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ) :
    List (List (List ℤ)) × List (List ℤ) :=
  (signStepLeafTables P k (ℓ + 1 + 3), chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)

/-- Precomputed per-round/layer leaf tables for `r` consecutive `ckksReluResidues` rounds from top
level `ℓ + r * (1 + 3 * (k + 1))` down to `ℓ`, in execution order. -/
@[expose] noncomputable def stageRoundLeaves {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    (ℓ r : ℕ) → List (List (List (List ℤ)) × List (List ℤ))
  | _, 0 => []
  | ℓ, r + 1 => reluRoundLeaves P k (ℓ + r * (1 + 3 * (k + 1))) :: stageRoundLeaves P k ℓ r

/-- Native leveled CKKS absolute value matching `CKKS.ckksAbs`, deriving `k = stepLeaves.length`.
-/
@[expose] def ckksAbsResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let k := stepLeaves.length
  let dropped := ckksDropLevelsResidues d (3 * k) (ℓ + 1) keys ct
  let sgn := ckksIterSignResidues d (ℓ + 1) keys stepLeaves ct
  ckksMulRescaleResidues d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0) keys.b
    (keys.ksLens.getD (ℓ + 1) 0) (keys.rlks.getD (ℓ + 1) []) dropped sgn

/-- Native single-ReLU compare-swap matching `CKKS.ckksCompareSwap`, returning `(min, max)`. -/
@[expose] def ckksCompareSwapResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ))
    (ct_a ct_b : List ℕ × List ℕ) : (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let step := 1 + 3 * (stepLeaves.length + 1)
  let q_top := keys.qs.getD (ℓ + step) 0
  let q_out := keys.qs.getD ℓ 0
  let rel := ckksReluResidues d ℓ keys stepLeaves compLeaves (ctSubResidues q_top ct_a ct_b)
  let da := ckksDropLevelsResidues d step ℓ keys ct_a
  let db := ckksDropLevelsResidues d step ℓ keys ct_b
  (ctSubResidues q_out da rel, ctAddResidues q_out db rel)

/-- Native leveled CKKS tournament maximum matching `CKKS.ckksTournamentMax`, folding adjacent
pairs linearly across `roundLeaves` from top level down to `ℓ`. -/
@[expose] def ckksTournamentMaxResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (roundLeaves : List (List (List (List ℤ)) × List (List ℤ)))
    (cts : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  let start := ℓ + roundLeaves.foldl (fun acc rl => acc + (1 + 3 * (rl.1.length + 1))) 0
  let out := roundLeaves.foldl (fun st rl =>
    let step := 1 + 3 * (rl.1.length + 1)
    let lvl := st.2 - step
    let qHi := keys.qs.getD st.2 0
    let qLo := keys.qs.getD lvl 0
    (pairAdjacent (fun a b =>
      ctAddResidues qLo (ckksDropLevelsResidues d step lvl keys b)
        (ckksReluResidues d lvl keys rl.1 rl.2 (ctSubResidues qHi a b))) st.1, lvl))
    (cts, start)
  out.1.getD 0 (List.replicate d 0, List.replicate d 0)

/-- Native half-split compare-swap layer matching `CKKS.ckksBitonicCompareLayer`. -/
@[expose] def ckksBitonicCompareLayerResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ))
    (ascending : Bool) (cts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let half := cts.length / 2
  let pairs := ((cts.take half).zip (cts.drop half)).map fun p =>
    ckksCompareSwapResidues d ℓ keys stepLeaves compLeaves p.1 p.2
  if ascending then pairs.map Prod.fst ++ pairs.map Prod.snd
  else pairs.map Prod.snd ++ pairs.map Prod.fst

/-- One compare-exchange layer pass at stage `kj.1` and step `kj.2`, splitting `cts` linearly into
blocks of size `2 * min (2 ^ min kj.2 cts.length.size) cts.length`. -/
@[expose] def ckksBitonicLayerStepResidues (d lvl : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ))
    (depth : ℕ) (ascending : Bool) (cts : List (List ℕ × List ℕ))
    (kj : ℕ × ℕ) : List (List ℕ × List ℕ) :=
  let half := min (2 ^ min kj.2 cts.length.size) cts.length
  let chunk := 2 * half
  let nChunks := if chunk = 0 then 0 else cts.length / chunk
  ((List.range nChunks).flatMap fun b =>
    let dir := if kj.1 + 1 = depth then ascending else !(b.testBit (kj.1 - kj.2))
    ckksBitonicCompareLayerResidues d lvl keys stepLeaves compLeaves dir
      ((cts.drop (min (b * chunk) cts.length)).take chunk)) ++
    cts.drop (min (nChunks * chunk) cts.length)

/-- Native leveled CKKS bitonic merge matching `CKKS.ckksBitonicMerge` over
`m := cts.length.size - 1` halving layers paired with `layerLeaves`. -/
@[expose] def ckksBitonicMergeResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (layerLeaves : List (List (List (List ℤ)) × List (List ℤ)))
    (ascending : Bool) (cts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let m := cts.length.size - 1
  let pairs := ((List.range m).reverse.map (m, ·)).zip layerLeaves
  let start := ℓ + pairs.foldl (fun acc (_, (sL, _)) => acc + (1 + 3 * (sL.length + 1))) 0
  (pairs.foldl (fun st (kj, (sL, cL)) =>
    let step := 1 + 3 * (sL.length + 1)
    let lvl := st.2 - step
    (ckksBitonicLayerStepResidues d lvl keys sL cL (m + 1) ascending st.1 kj, lvl))
    (cts, start)).1

/-- Native leveled CKKS Batcher bitonic sort matching `CKKS.ckksBitonicSort` over
`depth := cts.length.size - 1` stages paired with `layerLeaves`. -/
@[expose] def ckksBitonicSortResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (layerLeaves : List (List (List (List ℤ)) × List (List ℤ)))
    (ascending : Bool) (cts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let depth := cts.length.size - 1
  let schedule := (List.range depth).flatMap fun k => (List.range (k + 1)).reverse.map (k, ·)
  let pairs := schedule.zip layerLeaves
  let start := ℓ + pairs.foldl (fun acc (_, (sL, _)) => acc + (1 + 3 * (sL.length + 1))) 0
  (pairs.foldl (fun st (kj, (sL, cL)) =>
    let step := 1 + 3 * (sL.length + 1)
    let lvl := st.2 - step
    (ckksBitonicLayerStepResidues d lvl keys sL cL depth ascending st.1 kj, lvl))
    (cts, start)).1

/-- End-to-end native CKKS encrypt → abs → centered integer decrypt pipeline. -/
@[expose] def ckksAbsDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + 1 + 3 * stepLeaves.length) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  ckksDecryptIntResidues d q_out s_out (ckksAbsResidues d ℓ keys stepLeaves ct)

/-- End-to-end native CKKS encrypt pair → compare-swap → centered integer decrypt pair pipeline. -/
@[expose] def ckksCompareSwapDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ)) (s_key : List ℤ)
    (a_a a_b : List ℕ) (msg_a e_a msg_b e_b : List ℤ) : List ℤ × List ℤ :=
  let q_top := keys.qs.getD (ℓ + 1 + 3 * (stepLeaves.length + 1)) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct_a := ckksEncryptResidues d q_top s_top a_a msg_a e_a
  let ct_b := ckksEncryptResidues d q_top s_top a_b msg_b e_b
  let out := ckksCompareSwapResidues d ℓ keys stepLeaves compLeaves ct_a ct_b
  (ckksDecryptIntResidues d q_out s_out out.1, ckksDecryptIntResidues d q_out s_out out.2)

/-- End-to-end native CKKS encrypt list → tournament max → centered integer decrypt pipeline. -/
@[expose] def ckksTournamentMaxDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (roundLeaves : List (List (List (List ℤ)) × List (List ℤ))) (s_key : List ℤ)
    (inputs : List CKKSPlainInput) : List ℤ :=
  let q_top := keys.qs.getD
    (ℓ + roundLeaves.foldl (fun acc rl => acc + (1 + 3 * (rl.1.length + 1))) 0) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let cts := inputs.map fun inp => ckksEncryptResidues d q_top s_top inp.a inp.msg inp.e
  ckksDecryptIntResidues d q_out s_out (ckksTournamentMaxResidues d ℓ keys roundLeaves cts)

/-- End-to-end native CKKS encrypt list → bitonic sort → centered integer decrypt list pipeline. -/
@[expose] def ckksBitonicSortDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (layerLeaves : List (List (List (List ℤ)) × List (List ℤ))) (ascending : Bool)
    (s_key : List ℤ) (inputs : List CKKSPlainInput) : List (List ℤ) :=
  let depth := inputs.length.size - 1
  let schedule := (List.range depth).flatMap fun k => (List.range (k + 1)).reverse.map (k, ·)
  let pairs := schedule.zip layerLeaves
  let q_top := keys.qs.getD
    (ℓ + pairs.foldl (fun acc (_, (sL, _)) => acc + (1 + 3 * (sL.length + 1))) 0) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let cts := inputs.map fun inp => ckksEncryptResidues d q_top s_top inp.a inp.msg inp.e
  (ckksBitonicSortResidues d ℓ keys layerLeaves ascending cts).map
    (ckksDecryptIntResidues d q_out s_out)

/-! ### 2. Structural Helpers and Exact Semantic Equivalences -/

private abbrev ctLenM (d : ℕ) (c : List ℕ × List ℕ) := c.1.length = d ∧ c.2.length = d
private abbrev ctZM (d : ℕ) := (List.replicate d 0, List.replicate d 0)

private theorem stageRoundLeaves_len {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ∀ ℓ r, (stageRoundLeaves P k ℓ r).length = r
  | _, 0 => rfl
  | ℓ, r + 1 => congrArg (· + 1) (stageRoundLeaves_len P k ℓ r)

private theorem stageRoundLeaves_sum {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ∀ ℓ r acc, (stageRoundLeaves P k ℓ r).foldl
      (fun a rl => a + (1 + 3 * (rl.1.length + 1))) acc = acc + r * (1 + 3 * (k + 1))
  | _, 0, acc => by simp [stageRoundLeaves]
  | ℓ, r + 1, acc => by
    simp only [stageRoundLeaves, reluRoundLeaves, List.foldl_cons, signStepLeafTables_length,
      stageRoundLeaves_sum P k ℓ r]
    ring

private theorem zip_foldl_sum {α : Type*} (l : List α) {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ∀ ℓ r acc, l.length = r → (l.zip (stageRoundLeaves P k ℓ r)).foldl
      (fun a p => a + (1 + 3 * (p.2.1.length + 1))) acc = acc + r * (1 + 3 * (k + 1)) := by
  intro ℓ r acc hlen
  induction r generalizing l ℓ acc with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp
  | succ r ih =>
    rcases l with _ | ⟨x, xs⟩
    · simp at hlen
    · simp only [stageRoundLeaves, reluRoundLeaves, List.zip_cons_cons, List.foldl_cons,
        signStepLeafTables_length, ih xs ℓ _ (Nat.succ.inj hlen)]
      ring

private theorem dropLevel_len_q1 (d q q' : ℕ) (delta : ℤ) (ct : List ℕ × List ℕ)
    (hct : ctLenM d ct) :
    ctLenM d (ckksDropLevelResidues d q q' delta ct) ∧
      (q' ≤ 1 → ckksDropLevelResidues d q q' delta ct = ctZM d) := by
  by_cases hq : q = 0
  · subst hq
    exact ⟨by simp [ckksDropLevelResidues, ckksLinCombRescaleResidues, ctLenM],
      fun _ => by simp [ckksDropLevelResidues, ckksLinCombRescaleResidues, ctZM]⟩
  · have hf : ctLenM d (ctAddResidues q (ctZM d) (ctScalarMulResidues q delta ct)) := by
      simp [ctAddResidues, addResidues, ctScalarMulResidues, ctLenM, hct.1, hct.2]
    refine ⟨by simpa [ckksDropLevelResidues, ckksLinCombRescaleResidues, hq, ctModSwitchResidues,
        ctLenM] using hf, fun hq' => ?_⟩
    have hzm : ∀ l : List ℕ, l.length = d →
        l.map (fun r : ℕ => ZMod.modulusSwitchResidue q q' (r : ℤ)) = List.replicate d 0 :=
      fun l hl => List.ext_getElem (by simp [hl]) fun _ _ _ => by
        simp [Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq')]
    exact Prod.ext
      (by simpa [ckksDropLevelResidues, ckksLinCombRescaleResidues, hq, ctModSwitchResidues,
        ctZM] using hzm _ hf.1)
      (by simpa [ckksDropLevelResidues, ckksLinCombRescaleResidues, hq, ctModSwitchResidues,
        ctZM] using hzm _ hf.2)

private theorem dropLevels_len_q1 (d : ℕ) (K : CKKSLeveledKeysResidues) :
    ∀ k ℓ (ct : List ℕ × List ℕ), ctLenM d ct →
      ctLenM d (ckksDropLevelsResidues d k ℓ K ct) ∧
        (k ≠ 0 → K.qs.length ≠ 0 → K.qs.getD ℓ 0 ≤ 1 →
          ckksDropLevelsResidues d k ℓ K ct = ctZM d) := by
  intro k ℓ ct hct
  dsimp only [ckksDropLevelsResidues]
  have hall : ∀ n m, ctLenM d ((List.range m).foldl (fun acc i =>
      ckksDropLevelResidues d (K.qs.getD (ℓ + n - 1 - i + 1) 0) (K.qs.getD (ℓ + n - 1 - i) 0)
        (K.deltas.getD (ℓ + n - 1 - i + 1) 0) acc) ct) := fun n m =>
    Nat.rec hct (fun j ih => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (dropLevel_len_q1 d _ _ _ _ ih).1) m
  cases hn : min k K.qs.length with
  | zero => exact ⟨hct, fun hk hl => by omega⟩
  | succ n' =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show ℓ + (n' + 1) - 1 - n' = ℓ by omega]
    have hd := dropLevel_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0)
      (K.deltas.getD (ℓ + 1) 0) _ (hall (n' + 1) n')
    exact ⟨hd.1, fun _ _ hq => hd.2 hq⟩

private theorem ctSubAdd_len_q1 (d q : ℕ) (a b : List ℕ × List ℕ) (ha : ctLenM d a)
    (hb : ctLenM d b) :
    ctLenM d (ctSubResidues q a b) ∧ ctLenM d (ctAddResidues q a b) ∧
      (q = 1 → ctSubResidues q a b = ctZM d ∧ ctAddResidues q a b = ctZM d) ∧
      (ctSubResidues q (ctZM d) (ctZM d) = ctZM d ∧ ctAddResidues q (ctZM d) (ctZM d) = ctZM d) :=
  ⟨⟨by simp [ctSubResidues, subResidues, ha.1, hb.1],
      by simp [ctSubResidues, subResidues, ha.2, hb.2]⟩,
    ⟨by simp [ctAddResidues, addResidues, ha.1, hb.1],
      by simp [ctAddResidues, addResidues, ha.2, hb.2]⟩,
    fun hq => by
      subst hq
      have hz1 : ∀ l₁ l₂ : List ℕ, l₁.length = d → l₂.length = d →
          (l₁.zip l₂).map (fun x => (((x.1 : ℤ) - x.2) % (1 : ℤ)).toNat) = List.replicate d 0 :=
        fun l₁ l₂ h1 h2 => List.ext_getElem (by simp [h1, h2]) fun _ _ _ => by simp
      have hz2 : ∀ l₁ l₂ : List ℕ, l₁.length = d → l₂.length = d →
          (l₁.zip l₂).map (fun x => (x.1 + x.2) % 1) = List.replicate d 0 :=
        fun l₁ l₂ h1 h2 => List.ext_getElem (by simp [h1, h2]) fun _ _ _ => by simp [Nat.mod_one]
      exact ⟨Prod.ext (hz1 _ _ ha.1 hb.1) (hz1 _ _ ha.2 hb.2),
        Prod.ext (hz2 _ _ ha.1 hb.1) (hz2 _ _ ha.2 hb.2)⟩,
    ⟨by simp [ctSubResidues, subResidues, ctZM, List.zip_replicate],
     by simp [ctAddResidues, addResidues, ctZM, List.zip_replicate]⟩⟩

private theorem ctResidues_cast_eq {m : ℕ} {P : LeveledParams m} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (ct : Ciphertext (2 ^ m) (P.q ℓ₁)) :
    ctResidues (congrArg P.q h ▸ ct) = ctResidues ct := by
  subst h
  rfl

private theorem ckksReluResidues_len_q1 (d ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (ct : List ℕ × List ℕ) :
    ctLenM d (ckksReluResidues d ℓ K sL cL ct) ∧
      (K.qs.getD ℓ 0 ≤ 1 → ckksReluResidues d ℓ K sL cL ct = ctZM d) :=
  mulRescale_len_q1 d _ _ _ _ _ _ _

private theorem keys_parts_getD {m top j : ℕ} (P : LeveledParams m)
    (rlk : (i : ℕ) → KeySwitchKey (2 ^ m) (P.q i) (P.ksLen i)) (hj : j ≤ top) :
    (leveledKeysResidues P rlk top).ksLens.getD j 0 = P.ksLen j ∧
      (leveledKeysResidues P rlk top).rlks.getD j [] = kskResidues (rlk j) ∧
      (leveledKeysResidues P rlk top).b = P.b :=
  ⟨List.getD_ofFn_of_lt _ (by omega) 0, List.getD_ofFn_of_lt _ (by omega) [], rfl⟩

private theorem ctLenM_ctResidues {m ℓ : ℕ} {P : LeveledParams m}
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) : ctLenM (2 ^ m) (ctResidues ct) := by
  simp [ctLenM, ctResidues, polyResidues]

private theorem ctLenM_ckksEncrypt (d q : ℕ) (s a : List ℕ) (m e : List ℤ) :
    ctLenM d (ckksEncryptResidues d q s a m e) := by
  simp [ckksEncryptResidues, padResidues, ctLenM]

private theorem ctSubAdd_zero_ct (d q : ℕ) :
    ctSubResidues q (ctZM d) (ctZM d) = ctZM d ∧ ctAddResidues q (ctZM d) (ctZM d) = ctZM d :=
  ⟨by simp [ctSubResidues, subResidues, ctZM, List.zip_replicate],
   by simp [ctAddResidues, addResidues, ctZM, List.zip_replicate]⟩

/-- `ckksAbsResidues` agrees with `ctResidues (CKKS.ckksAbs P rlk k ℓ ct)` for all
`m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top`. -/
theorem ckksAbsResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * k))) :
    ckksAbsResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (signStepLeafTables P k (ℓ + 1))
        (ctResidues ct) =
      ctResidues (ckksAbs P rlk k ℓ ct) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    exact (mulRescale_len_q1 (2 ^ m) _ _ _ _ _ _ _).2 (keys_q1 P rlk hq).1
  · have htop' := htop hq
    have ⟨hks, hrlk, hb⟩ := keys_parts_getD P rlk (by omega : ℓ + 1 ≤ top)
    rw [ckksAbs_def, materializeCiphertext_eq]
    dsimp only [ckksAbsResidues, mulRescale]
    rw [signStepLeafTables_length, ckksDropLevelsResidues_eq P rlk (fun _ _ => by omega) ct,
      ckksIterSignResidues_eq P rlk (fun _ _ => by omega) ct,
      leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top), hks, hrlk, hb, ckksMulRescaleResidues_eq]

private theorem stageRoundLeaves_add {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ∀ a b ℓ, stageRoundLeaves P k ℓ (a + b) =
      stageRoundLeaves P k (ℓ + b * (1 + 3 * (k + 1))) a ++ stageRoundLeaves P k ℓ b
  | 0, _, _ => by simp [stageRoundLeaves]
  | a + 1, b, ℓ => by
    rw [Nat.succ_add, stageRoundLeaves, stageRoundLeaves, List.cons_append,
      show ℓ + (a + b) * (1 + 3 * (k + 1)) =
        (ℓ + b * (1 + 3 * (k + 1))) + a * (1 + 3 * (k + 1)) by ring,
      stageRoundLeaves_add P k a b ℓ]

private theorem ctLenM_ofFn_ctResidues {m n ℓ : ℕ} {P : LeveledParams m}
    (cts : Vector (Ciphertext (2 ^ m) (P.q ℓ)) n) :
    ∀ c ∈ List.ofFn (fun p => ctResidues (cts.get p)), ctLenM (2 ^ m) c :=
  fun _ hc => let ⟨_, h⟩ := List.mem_ofFn.mp hc
    h ▸ ctLenM_ctResidues _

private theorem ctLenM_map_encrypt (d q : ℕ) (s : List ℕ) (inps : List CKKSPlainInput) :
    ∀ c ∈ inps.map (fun inp => ckksEncryptResidues d q s inp.a inp.msg inp.e), ctLenM d c :=
  fun _ hc => let ⟨_, _, h⟩ := List.mem_map.mp hc
    h ▸ ctLenM_ckksEncrypt _ _ _ _ _ _

private theorem ofFn_arity_append {α : Type*} {r : ℕ} (f : Fin (BitonicSort.arity (r + 1)) → α) :
    List.ofFn f = List.ofFn (f ∘ Fin.castAdd (BitonicSort.arity r)) ++
      List.ofFn (f ∘ Fin.natAdd (BitonicSort.arity r)) := by
  rw [← List.ofFn_fin_append]
  exact congrArg List.ofFn <| funext fun i => by
    cases i using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      rfl
    | right j =>
      simp only [Fin.append_right]
      rfl

private theorem foldl_pair_lv {α β : Type*} (f : α × ℕ → β → α × ℕ) (ps : List β) (l : α)
    {a b : ℕ} (h : a = b) : ps.foldl f (l, a) = ps.foldl f (l, b) := by
  subst h
  rfl

private theorem vector_ofFn_append_ctResidues {m ℓ r : ℕ} {P : LeveledParams m}
    (vL vR : Vector (Ciphertext (2 ^ m) (P.q ℓ)) (BitonicSort.arity r)) :
    (List.ofFn fun p => ctResidues (vL.get p)) ++
      (List.ofFn fun p => ctResidues (vR.get p)) =
      List.ofFn fun p : Fin (BitonicSort.arity (r + 1)) =>
        ctResidues ((Vector.ofFn (Fin.append vL.get vR.get)).get p) := by
  rw [ofFn_arity_append]
  have hget : ∀ (j : Fin (BitonicSort.arity r + BitonicSort.arity r)),
      (Vector.ofFn (Fin.append vL.get vR.get)).get j = Fin.append vL.get vR.get j :=
    fun j => Vector.get_ofFn _ j
  exact congrArg₂ (· ++ ·)
    (congrArg List.ofFn <| funext fun i => by
      change ctResidues (vL.get i) = ctResidues ((Vector.ofFn (Fin.append vL.get vR.get)).get
        (Fin.castAdd (BitonicSort.arity r) i))
      rw [hget, Fin.append_left])
    (congrArg List.ofFn <| funext fun i => by
      change ctResidues (vR.get i) = ctResidues ((Vector.ofFn (Fin.append vL.get vR.get)).get
        (Fin.natAdd (BitonicSort.arity r) i))
      rw [hget, Fin.append_right])

private theorem splitCast_ctResidues {m ℓ₁ ℓ₂ r : ℕ} {P : LeveledParams m} (h : ℓ₁ = ℓ₂)
    (vs : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) (BitonicSort.arity (r + 1))) :
    List.ofFn (fun p => ctResidues (vs.get p)) =
      List.ofFn (fun p => ctResidues ((Vector.ofFn fun i : Fin (BitonicSort.arity r) =>
        congrArg P.q h ▸ vs.get (Fin.castAdd (BitonicSort.arity r) i)).get p)) ++
      List.ofFn (fun p => ctResidues ((Vector.ofFn fun i : Fin (BitonicSort.arity r) =>
        congrArg P.q h ▸ vs.get (Fin.natAdd (BitonicSort.arity r) i)).get p)) := by
  rw [ofFn_arity_append]
  exact congrArg₂ (· ++ ·)
    (congrArg List.ofFn <| funext fun p => by
      simp only [Vector.get_ofFn, ctResidues_cast_eq h]
      rfl)
    (congrArg List.ofFn <| funext fun p => by
      simp only [Vector.get_ofFn, ctResidues_cast_eq h]
      rfl)

/-- `ckksCompareSwapResidues` agrees with `ckksCompareSwap P rlk k ℓ ct_a ct_b` mapped to residue
pairs for all `m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`. -/
theorem ckksCompareSwapResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) :
    let res := ckksCompareSwap P rlk k ℓ ct_a ct_b
    ckksCompareSwapResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
        (ctResidues ct_a) (ctResidues ct_b) =
      (ctResidues res.1, ctResidues res.2) := by
  by_cases hq : P.q ℓ = 1
  · have hq1 := (keys_q1 (top := top) P rlk hq).1
    have hlen : (leveledKeysResidues P rlk top).qs.length ≠ 0 := by simp [leveledKeysResidues]
    have hda := (dropLevels_len_q1 (2 ^ m) (leveledKeysResidues P rlk top)
      (1 + 3 * ((signStepLeafTables P k (ℓ + 1 + 3)).length + 1)) ℓ (ctResidues ct_a)
      (ctLenM_ctResidues ct_a)).2 (by omega) hlen hq1
    have hdb := (dropLevels_len_q1 (2 ^ m) (leveledKeysResidues P rlk top)
      (1 + 3 * ((signStepLeafTables P k (ℓ + 1 + 3)).length + 1)) ℓ (ctResidues ct_b)
      (ctLenM_ctResidues ct_b)).2 (by omega) hlen hq1
    have hrel := (ckksReluResidues_len_q1 (2 ^ m) ℓ (leveledKeysResidues P rlk top)
      (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
      (ctSubResidues ((leveledKeysResidues P rlk top).qs.getD
        (ℓ + (1 + 3 * ((signStepLeafTables P k (ℓ + 1 + 3)).length + 1))) 0)
        (ctResidues ct_a) (ctResidues ct_b))).2 hq1
    dsimp only
    rw [ctResidues_q1 P hq, ctResidues_q1 P hq]
    dsimp only [ckksCompareSwapResidues]
    rw [hda, hdb, hrel, (ctSubAdd_zero_ct _ _).1, (ctSubAdd_zero_ct _ _).2]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    have hcast : ℓ + 1 + 3 * (k + 1) = ℓ + (1 + 3 * (k + 1)) := add_assoc _ _ _
    rw [ckksCompareSwap_def]
    dsimp only [ckksCompareSwapResidues]
    have hqtop : (leveledKeysResidues P rlk top).qs.getD (ℓ + (1 + 3 * (k + 1))) 0 =
        P.q (ℓ + 1 + 3 * (k + 1)) :=
      (congrArg (fun x => (leveledKeysResidues P rlk top).qs.getD x 0) hcast.symm).trans
        (leveledKeys_qs_getD P rlk htop')
    rw [signStepLeafTables_length, hqtop,
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      ctSubResidues_eq, ckksReluResidues_eq P rlk (fun _ => htop'),
      ← ctResidues_cast_eq hcast ct_a, ← ctResidues_cast_eq hcast ct_b,
      ckksDropLevelsResidues_eq P rlk (fun _ _ => by omega),
      ckksDropLevelsResidues_eq P rlk (fun _ _ => by omega),
      materializeCiphertext_eq, materializeCiphertext_eq, materializeCiphertext_eq,
      ctSubResidues_eq, ctAddResidues_eq]

private theorem pairAdjacent_append_even {α β : Type*} (f : α → α → β) :
    ∀ l₁ l₂ : List α, l₁.length % 2 = 0 →
      pairAdjacent f (l₁ ++ l₂) = pairAdjacent f l₁ ++ pairAdjacent f l₂
  | [], _, _ | [_], _, _ => by simp_all [pairAdjacent]
  | _ :: _ :: xs, l₂, h => by
    simp only [List.cons_append, pairAdjacent,
      pairAdjacent_append_even f xs l₂ (by
        simp only [List.length_cons] at h
        omega)]

private theorem pairAdjacent_length_eq {α β : Type*} (f : α → α → β) :
    ∀ l : List α, (pairAdjacent f l).length = l.length / 2
  | [] | [_] => by simp [pairAdjacent]
  | _ :: _ :: xs => by
    simp only [pairAdjacent, List.length_cons, pairAdjacent_length_eq f xs]
    omega

private abbrev tournStep (d : ℕ) (K : CKKSLeveledKeysResidues)
    (st : List (List ℕ × List ℕ) × ℕ) (rl : List (List (List ℤ)) × List (List ℤ)) :
    List (List ℕ × List ℕ) × ℕ :=
  let step := 1 + 3 * (rl.1.length + 1)
  let lvl := st.2 - step
  (pairAdjacent (fun a b =>
    ctAddResidues (K.qs.getD lvl 0) (ckksDropLevelsResidues d step lvl K b)
      (ckksReluResidues d lvl K rl.1 rl.2 (ctSubResidues (K.qs.getD st.2 0) a b))) st.1, lvl)

private theorem foldl_sum_append {α : Type*} (w : α → ℕ) (xs : List α) (x : α) (ℓ : ℕ) :
    ℓ + (xs ++ [x]).foldl (fun a y => a + w y) 0 =
      (ℓ + w x) + xs.foldl (fun a y => a + w y) 0 := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  omega

private theorem tournamentFold_len_q1 (d : ℕ) (K : CKKSLeveledKeysResidues)
    (hqs : K.qs.length ≠ 0) :
    ∀ (rls : List (List (List (List ℤ)) × List (List ℤ))) (cts : List (List ℕ × List ℕ)) (ℓ : ℕ),
      let out := rls.foldl (tournStep d K)
        (cts, ℓ + rls.foldl (fun a rl => a + (1 + 3 * (rl.1.length + 1))) 0)
      out.1.length = cts.length / 2 ^ rls.length ∧ out.2 = ℓ ∧
        ((∀ c ∈ cts, ctLenM d c) →
          (∀ c ∈ out.1, ctLenM d c) ∧
            (rls ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ∀ c ∈ out.1, c = ctZM d)) := by
  intro rls cts
  induction rls using List.reverseRecOn with
  | nil => exact fun _ => ⟨by simp, by simp, fun hcl => ⟨hcl, fun h => absurd rfl h⟩⟩
  | append_singleton rls' rl ih =>
    intro ℓ
    let step := 1 + 3 * (rl.1.length + 1)
    have hih := ih (ℓ + step)
    have hlhs := foldl_sum_append (fun x : List (List (List ℤ)) × List (List ℤ) =>
      1 + 3 * (x.1.length + 1)) rls' rl ℓ
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hlhs]
    generalize rls'.foldl (tournStep d K)
      (cts, (ℓ + step) + rls'.foldl (fun a x => a + (1 + 3 * (x.1.length + 1))) 0) = st at hih ⊢
    obtain ⟨hlen, hlvl, hmem⟩ := hih
    refine ⟨by
        simp only [List.length_append, List.length_singleton, pairAdjacent_length_eq,
          hlen, Nat.div_div_eq_div_mul, ← pow_succ],
      by
        dsimp only [tournStep]
        omega, fun hcl => ?_⟩
    have hsub : st.2 - step = ℓ := by omega
    have hstep : ∀ c ∈ (tournStep d K st rl).1,
        ctLenM d c ∧ (K.qs.getD ℓ 0 ≤ 1 → c = ctZM d) := fun c hc => by
      dsimp only [tournStep] at hc
      rw [hsub] at hc
      obtain ⟨a, _, b, hb, rfl⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 c hc
      have hd := dropLevels_len_q1 d K step ℓ b ((hmem hcl).1 b hb)
      have hr := ckksReluResidues_len_q1 d ℓ K rl.1 rl.2
        (ctSubResidues (K.qs.getD st.2 0) a b)
      refine ⟨(ctSubAdd_len_q1 d (K.qs.getD ℓ 0) _ _ hd.1 hr.1).2.1, fun hq => ?_⟩
      rw [hd.2 (by omega) hqs hq, hr.2 hq]
      exact (ctSubAdd_zero_ct d _).2
    exact ⟨fun c hc => (hstep c hc).1, fun _ hq c hc => (hstep c hc).2 hq⟩

private theorem tournamentFold_append_pow (d : ℕ) (K : CKKSLeveledKeysResidues) :
    ∀ (rls : List (List (List (List ℤ)) × List (List ℤ))) (l₁ l₂ : List (List ℕ × List ℕ))
      (s : ℕ), 2 ^ rls.length ∣ l₁.length →
      rls.foldl (tournStep d K) (l₁ ++ l₂, s) =
        ((rls.foldl (tournStep d K) (l₁, s)).1 ++ (rls.foldl (tournStep d K) (l₂, s)).1,
         (rls.foldl (tournStep d K) (l₁, s)).2)
  | [], _, _, _, _ => rfl
  | rl :: rls', l₁, l₂, s, hdvd => by
    simp only [List.foldl_cons, List.length_cons, pow_succ] at hdvd ⊢
    dsimp only [tournStep]
    rw [pairAdjacent_append_even _ l₁ l₂ (Nat.dvd_iff_mod_eq_zero.mp (dvd_of_mul_left_dvd hdvd))]
    exact tournamentFold_append_pow d K rls' _ _ _ (by
      rw [pairAdjacent_length_eq]
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨t, by
        rw [ht, show 2 ^ rls'.length * 2 * t = 2 ^ rls'.length * t * 2 by ring,
          Nat.mul_div_cancel _ (by omega : 0 < 2)]⟩)

private theorem tournFold_q1 {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q ℓ = 1)
    (cts : List (List ℕ × List ℕ)) (hlen : cts.length = BitonicSort.arity (r + 1))
    (hcm : ∀ c ∈ cts, ctLenM (2 ^ m) c) :
    (stageRoundLeaves P k ℓ (r + 1)).foldl (tournStep (2 ^ m) (leveledKeysResidues P rlk top))
        (cts, ℓ + (r + 1) * (1 + 3 * (k + 1))) = ([ctZM (2 ^ m)], ℓ) := by
  have hf := tournamentFold_len_q1 (2 ^ m) (leveledKeysResidues P rlk top)
    (by simp [leveledKeysResidues]) (stageRoundLeaves P k ℓ (r + 1)) cts ℓ
  rw [stageRoundLeaves_sum, Nat.zero_add, stageRoundLeaves_len] at hf
  have hlen1 := hf.1.trans (by
    rw [hlen, BitonicSort.arity_eq_two_pow, Nat.div_self (Nat.two_pow_pos _)])
  rcases hcs : (stageRoundLeaves P k ℓ (r + 1)).foldl
    (tournStep (2 ^ m) (leveledKeysResidues P rlk top))
    (cts, ℓ + (r + 1) * (1 + 3 * (k + 1))) with ⟨xs, lv⟩
  rw [hcs] at hlen1 hf
  rcases xs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hlen1
  exact Prod.ext (congrArg (· :: [])
    ((hf.2.2 hcm).2 (by simp [stageRoundLeaves]) (keys_q1 (top := top) P rlk hq).1 x
      List.mem_cons_self)) hf.2.1

private theorem tournFinal_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (ht1 : ℓ + (1 + 3 * (k + 1)) ≤ top)
    (ctL ctR : Ciphertext (2 ^ m) (P.q (ℓ + (1 + 3 * (k + 1))))) :
    tournStep (2 ^ m) (leveledKeysResidues P rlk top)
        ([ctResidues ctL, ctResidues ctR], ℓ + (1 + 3 * (k + 1))) (reluRoundLeaves P k ℓ) =
      ([ctResidues (ckksDropLevels P (1 + 3 * (k + 1)) ℓ ctR +
        ckksRelu P rlk k ℓ (congrArg P.q (add_assoc ℓ 1 (3 * (k + 1))).symm ▸
          materializeCiphertext (ctL - ctR)))], ℓ) := by
  have : NeZero (P.q (ℓ + (1 + 3 * (k + 1)))) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
  simp only [tournStep, pairAdjacent, reluRoundLeaves, signStepLeafTables_length,
    Nat.add_sub_cancel]
  rw [leveledKeys_qs_getD P rlk ht1, leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
    ctSubResidues_eq, ← ctResidues_cast_eq (add_assoc ℓ 1 (3 * (k + 1))).symm (ctL - ctR),
    ckksDropLevelsResidues_eq P rlk (fun _ _ => by omega),
    ckksReluResidues_eq P rlk (fun _ => by omega), ctAddResidues_eq, materializeCiphertext_eq]

private theorem tournFold_eq {m k top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) :
    ∀ (r ℓ : ℕ) (vs : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1)))))
        (BitonicSort.arity r)),
      (r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top) →
      (stageRoundLeaves P k ℓ r).foldl (tournStep (2 ^ m) (leveledKeysResidues P rlk top))
          (List.ofFn fun p => ctResidues (vs.get p), ℓ + r * (1 + 3 * (k + 1))) =
        ([ctResidues (ckksTournamentMax P rlk k ℓ r vs)], ℓ)
  | 0, ℓ, vs, _ => by
    rw [ckksTournamentMax_zero, ctResidues_cast_eq (by simp : ℓ + 0 * (1 + 3 * (k + 1)) = ℓ)]
    simp only [stageRoundLeaves, List.foldl_nil, arity_eq_two_pow, pow_zero, List.ofFn_succ,
      List.ofFn_zero, zero_mul, add_zero]
    exact Prod.ext (congrArg (fun p => [ctResidues (vs.get p)]) (Fin.ext rfl)) rfl
  | r + 1, ℓ, vs, ht => by
    let step := 1 + 3 * (k + 1)
    by_cases hq : P.q ℓ = 1
    · exact (ctResidues_q1 P hq _).symm ▸
        tournFold_q1 P rlk hq _ List.length_ofFn (ctLenM_ofFn_ctResidues vs)
    · have ht' := ht r.succ_ne_zero hq
      have hlv : ℓ + (r + 1) * step = (ℓ + step) + r * step := by ring
      have hrl : stageRoundLeaves P k ℓ (r + 1) =
          stageRoundLeaves P k (ℓ + step) r ++ [reluRoundLeaves P k ℓ] := by
        simpa [step, stageRoundLeaves] using stageRoundLeaves_add P k r 1 ℓ
      rw [hrl, List.foldl_append, List.foldl_cons, List.foldl_nil, splitCast_ctResidues hlv vs,
        tournamentFold_append_pow _ _ _ _ _ _
          (by rw [stageRoundLeaves_len, List.length_ofFn, BitonicSort.arity_eq_two_pow]),
        foldl_pair_lv _ _ _ hlv, foldl_pair_lv _ _ _ hlv,
        tournFold_eq P rlk r (ℓ + step) _ (fun _ _ => hlv ▸ ht'),
        tournFold_eq P rlk r (ℓ + step) _ (fun _ _ => hlv ▸ ht'), List.singleton_append]
      have htop_r : ℓ + step + r * step ≤ top := hlv ▸ ht'
      exact (tournFinal_eq P rlk (by omega) _ _).trans
        (by rw [ckksTournamentMax_succ, materializeCiphertext_eq, materializeCiphertext_eq])

/-- `ckksTournamentMaxResidues` agrees with `ctResidues (CKKS.ckksTournamentMax P rlk k ℓ r cts)`
for all `m, k, ℓ, r, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem ckksTournamentMaxResidues_eq {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r)) :
    ckksTournamentMaxResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ r) (List.ofFn fun p => ctResidues (cts.get p)) =
      ctResidues (ckksTournamentMax P rlk k ℓ r cts) := by
  dsimp only [ckksTournamentMaxResidues]
  rw [stageRoundLeaves_sum, Nat.zero_add]
  exact congrArg (fun st => st.1.getD 0 (ctZM (2 ^ m))) (tournFold_eq P rlk r ℓ cts htop)

private theorem compareLayer_length_le (d ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) :
    (ckksBitonicCompareLayerResidues d ℓ K sL cL asc cts).length = 2 * (cts.length / 2) := by
  dsimp only [ckksBitonicCompareLayerResidues]
  split_ifs
  · simp [List.length_append, List.length_map, List.length_zip]
    omega
  · simp [List.length_append, List.length_map, List.length_zip]
    omega

private theorem compareLayer_ofFn_eq {α : Type*} {n : ℕ} (asc : Bool) (f : Fin n → α × α) :
    (if asc then List.ofFn (Prod.fst ∘ f) ++ List.ofFn (Prod.snd ∘ f)
     else List.ofFn (Prod.snd ∘ f) ++ List.ofFn (Prod.fst ∘ f)) =
      List.ofFn fun p : Fin (n + n) =>
        Fin.addCases (fun i => if asc then (f i).1 else (f i).2)
          (fun i => if asc then (f i).2 else (f i).1) p := by
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [← List.ofFn_fin_append] <;>
    exact congrArg List.ofFn <| funext fun p => by
      cases p using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right] <;> rfl

private theorem ofFn_split_half {α : Type*} {n : ℕ} (f : Fin (n + n) → α) :
    (List.ofFn f).take n = List.ofFn (fun i : Fin n => f (Fin.castAdd n i)) ∧
      (List.ofFn f).drop n = List.ofFn (fun i : Fin n => f (Fin.natAdd n i)) :=
  ⟨List.ext_getElem (by simp) fun _ _ _ => by simp,
   List.ext_getElem (by simp) fun _ _ _ => by
     simp only [List.getElem_drop, List.getElem_ofFn]
     exact congrArg f (Fin.ext (by simp [Fin.natAdd]))⟩

/-- `ckksBitonicCompareLayerResidues` agrees with `CKKS.ckksBitonicCompareLayer` mapped to
residue lists for all `m, n, k, ℓ, top : ℕ` with `n ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`.
-/
theorem ckksBitonicCompareLayerResidues_eq {m n k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : n ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) (n + n)) :
    ckksBitonicCompareLayerResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
        ascending (List.ofFn fun p => ctResidues (cts.get p)) =
      List.ofFn fun p =>
        ctResidues ((ckksBitonicCompareLayer P rlk k ℓ ascending cts).get p) := by
  cases n with
  | zero => simp [ckksBitonicCompareLayerResidues]
  | succ n' =>
    have ⟨htake, hdrop⟩ := ofFn_split_half (fun p : Fin ((n' + 1) + (n' + 1)) =>
      ctResidues (cts.get p))
    have hmap : ((fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        ckksCompareSwapResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
          p.1 p.2) ∘ fun i : Fin (n' + 1) =>
            (ctResidues (cts.get (Fin.castAdd (n' + 1) i)),
             ctResidues (cts.get (Fin.natAdd (n' + 1) i)))) =
        fun i : Fin (n' + 1) =>
          let res := ckksCompareSwap P rlk k ℓ
            (cts.get (Fin.castAdd (n' + 1) i)) (cts.get (Fin.natAdd (n' + 1) i))
          (ctResidues res.1, ctResidues res.2) :=
      funext fun i => ckksCompareSwapResidues_eq P rlk (htop n'.succ_ne_zero)
        (cts.get (Fin.castAdd (n' + 1) i)) (cts.get (Fin.natAdd (n' + 1) i))
    rw [ckksBitonicCompareLayerResidues]
    dsimp only
    rw [show (List.ofFn fun p => ctResidues (cts.get p)).length / 2 = n' + 1 by
          rw [List.length_ofFn]
          omega,
      htake, hdrop, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, hmap,
      List.map_ofFn, List.map_ofFn, ckksBitonicCompareLayer_def]
    refine (by cases ascending <;> rfl :
      (if ascending then _ ++ _ else _ ++ _) = _).trans
      ((compareLayer_ofFn_eq ascending _).trans (congrArg List.ofFn <| funext fun p => by
        cases ascending <;> cases p using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right, Vector.get_ofFn,
            Bool.false_eq_true, ↓reduceIte]))

/-- `ckksBitonicLayerStepResidues` preserves the length of `cts`. -/
theorem ckksBitonicLayerStepResidues_length (d lvl : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ)) (depth : ℕ)
    (ascending : Bool) (cts : List (List ℕ × List ℕ)) (kj : ℕ × ℕ) :
    (ckksBitonicLayerStepResidues d lvl keys stepLeaves compLeaves depth ascending cts kj).length =
      cts.length := by
  dsimp only [ckksBitonicLayerStepResidues]
  set half := min (2 ^ min kj.2 cts.length.size) cts.length
  set chunk := 2 * half
  set nChunks := if chunk = 0 then 0 else cts.length / chunk
  have hmul : nChunks * chunk ≤ cts.length := by
    by_cases h0 : chunk = 0
    · simp [nChunks, h0]
    · simpa [nChunks, h0] using Nat.div_mul_le_self cts.length chunk
  have hbl : ∀ b ∈ List.range nChunks,
      (ckksBitonicCompareLayerResidues d lvl keys stepLeaves compLeaves
        (if kj.1 + 1 = depth then ascending else !(b.testBit (kj.1 - kj.2)))
        ((cts.drop (min (b * chunk) cts.length)).take chunk)).length = chunk := by
    intro b hb
    have hlt : b < nChunks := List.mem_range.mp hb
    have hbc : b * chunk + chunk ≤ cts.length :=
      (show b * chunk + chunk = (b + 1) * chunk by ring) ▸
        (Nat.mul_le_mul_right chunk hlt).trans hmul
    rw [compareLayer_length_le, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : b * chunk ≤ cts.length),
      Nat.min_eq_left (by omega : chunk ≤ cts.length - b * chunk)]
    exact Nat.mul_div_cancel' (dvd_mul_right 2 _)
  rw [List.length_append, List.length_flatMap,
    List.map_congr_left hbl, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range, List.length_drop, Nat.min_eq_left hmul]
  omega

private theorem range_two_mul (n : ℕ) :
    List.range (2 * n) = List.range n ++ (List.range n).map (· + n) := by
  rw [two_mul, List.range_add]
  simp [add_comm]

private theorem layerStep_half_eq {l : List (List ℕ × List ℕ)} {j s : ℕ}
    (h : l.length = 2 ^ s) (hj : j ≤ s) : min (2 ^ min j l.length.size) l.length = 2 ^ j := by
  have hsz : j ≤ (2 ^ s).size := by
    rw [Nat.size_pow]
    omega
  rw [h, Nat.min_eq_left hsz, Nat.min_eq_left (Nat.pow_le_pow_right (by omega) hj)]

private theorem layerStep_eq_compareLayer (d lvl : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (depth : ℕ) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (r : ℕ) (hl : cts.length = 2 ^ (r + 1)) :
    ckksBitonicLayerStepResidues d lvl K sL cL depth asc cts (depth - 1, r) =
      ckksBitonicCompareLayerResidues d lvl K sL cL (if depth = 0 then !(0 : ℕ).testBit 0 else asc)
        cts := by
  have hpos : cts.length ≠ 0 := hl.symm ▸ (Nat.two_pow_pos _).ne'
  simp [ckksBitonicLayerStepResidues, layerStep_half_eq hl (Nat.le_succ r),
    show 2 * 2 ^ r = cts.length by rw [hl, pow_succ'], hpos, Nat.div_self (Nat.pos_of_ne_zero hpos)]
  by_cases hd : depth = 0
  · simp [hd]
  · simp [hd, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]

private theorem layerStep_append_pow (d lvl : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (depth depth' : ℕ)
    (asc ascL ascR : Bool) (l₁ l₂ : List (List ℕ × List ℕ)) (r k' j' : ℕ)
    (hl1 : l₁.length = 2 ^ r) (hl2 : l₂.length = 2 ^ r) (hj : j' < r)
    (hdirL : ∀ b < 2 ^ (r - 1 - j'),
      (if k' + 1 = depth then asc else !(b.testBit (k' - j'))) =
      (if k' + 1 = depth' then ascL else !(b.testBit (k' - j'))))
    (hdirR : ∀ b < 2 ^ (r - 1 - j'),
      (if k' + 1 = depth then asc else !((b + 2 ^ (r - 1 - j')).testBit (k' - j'))) =
      (if k' + 1 = depth' then ascR else !(b.testBit (k' - j')))) :
    ckksBitonicLayerStepResidues d lvl K sL cL depth asc (l₁ ++ l₂) (k', j') =
      ckksBitonicLayerStepResidues d lvl K sL cL depth' ascL l₁ (k', j') ++
      ckksBitonicLayerStepResidues d lvl K sL cL depth' ascR l₂ (k', j') := by
  have hl12 : (l₁ ++ l₂).length = 2 ^ (r + 1) := by
    rw [List.length_append, hl1, hl2, pow_succ, mul_two]
  set ch := 2 * 2 ^ j'
  set m := 2 ^ (r - 1 - j')
  have hmch : m * ch = 2 ^ r := by
    dsimp only [m, ch]
    rw [mul_left_comm, ← pow_add, ← pow_succ']
    congr 1
    omega
  have hcp : 0 < ch := by positivity
  have hd1 : l₁.length / ch = m := by rw [hl1, ← hmch, Nat.mul_div_cancel _ hcp]
  have hd2 : l₂.length / ch = m := by rw [hl2, ← hmch, Nat.mul_div_cancel _ hcp]
  have hd12 : (l₁ ++ l₂).length / ch = 2 * m := by
    rw [hl12, pow_succ', ← hmch, show 2 * (m * ch) = 2 * m * ch by ring, Nat.mul_div_cancel _ hcp]
  dsimp only [ckksBitonicLayerStepResidues]
  rw [layerStep_half_eq hl12 (by omega), layerStep_half_eq hl1 hj.le, layerStep_half_eq hl2 hj.le,
    ite_eq_right hcp.ne', hd12, hd1, hd2, ite_eq_right hcp.ne',
    show min (2 * m * (2 * 2 ^ j')) (l₁ ++ l₂).length = (l₁ ++ l₂).length by
      rw [show 2 * m * (2 * 2 ^ j') = (l₁ ++ l₂).length by rw [mul_assoc, hmch, hl12, pow_succ'],
        min_self],
    show min (m * (2 * 2 ^ j')) l₁.length = l₁.length by rw [hmch, hl1, min_self],
    show min (m * (2 * 2 ^ j')) l₂.length = l₂.length by rw [hmch, hl2, min_self],
    List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le le_rfl,
    List.append_nil, List.append_nil, List.append_nil, range_two_mul, List.flatMap_append,
    List.flatMap_map]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun b hb => ?_) (List.flatMap_congr fun b hb => ?_)
  · have hlt := List.mem_range.mp hb
    have hbc : b * ch + ch ≤ l₁.length :=
      (show b * ch + ch = (b + 1) * ch by ring) ▸ (hl1 ▸ hmch ▸ Nat.mul_le_mul_right ch hlt)
    rw [hdirL b hlt, Nat.min_eq_left (by omega : b * ch ≤ (l₁ ++ l₂).length),
      Nat.min_eq_left (by omega : b * ch ≤ l₁.length), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by exact (List.length_drop ..).symm ▸ by omega)]
  · have hlt := List.mem_range.mp hb
    have hbc : b * (2 * 2 ^ j') ≤ l₂.length := hl2 ▸ hmch ▸ Nat.mul_le_mul_right ch hlt.le
    rw [hdirR b hlt,
      Nat.min_eq_left (by
        rw [add_mul, hmch, List.length_append, hl1]
        omega),
      Nat.min_eq_left hbc,
      show (b + m) * ch = l₁.length + b * ch by rw [add_mul, hmch, hl1, add_comm],
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]

private theorem compareLayer_ctLenM (d ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (hqs : K.qs.length ≠ 0) (sL : List (List (List ℤ))) (cL : List (List ℤ)) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (hcts : ∀ c ∈ cts, ctLenM d c) :
    (∀ c ∈ ckksBitonicCompareLayerResidues d ℓ K sL cL asc cts, ctLenM d c) ∧
      (K.qs.getD ℓ 0 ≤ 1 → ∀ c ∈ ckksBitonicCompareLayerResidues d ℓ K sL cL asc cts,
        c = ctZM d) := by
  have hswap : ∀ ab ∈ (cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2)),
      let r := ckksCompareSwapResidues d ℓ K sL cL ab.1 ab.2
      (ctLenM d r.1 ∧ ctLenM d r.2) ∧ (K.qs.getD ℓ 0 ≤ 1 → r.1 = ctZM d ∧ r.2 = ctZM d) :=
    fun ⟨a, b⟩ hab => by
      have hda := dropLevels_len_q1 d K (1 + 3 * (sL.length + 1)) ℓ a
        (hcts a (List.mem_of_mem_take (List.of_mem_zip hab).1))
      have hdb := dropLevels_len_q1 d K (1 + 3 * (sL.length + 1)) ℓ b
        (hcts b (List.mem_of_mem_drop (List.of_mem_zip hab).2))
      have hrel := ckksReluResidues_len_q1 d ℓ K sL cL
        (ctSubResidues (K.qs.getD (ℓ + (1 + 3 * (sL.length + 1))) 0) a b)
      exact ⟨⟨(ctSubAdd_len_q1 d _ _ _ hda.1 hrel.1).1, (ctSubAdd_len_q1 d _ _ _ hdb.1 hrel.1).2.1⟩,
        fun hq => by
          simp only [ckksCompareSwapResidues, hda.2 (by omega) hqs hq,
            hdb.2 (by omega) hqs hq, hrel.2 hq, ctSubAdd_zero_ct]
          exact ⟨trivial, trivial⟩⟩
  refine ⟨fun c hc => ?_, fun hq c hc => ?_⟩ <;>
    (dsimp only [ckksBitonicCompareLayerResidues] at hc
     cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hc
     all_goals rcases hc with ⟨_, ⟨ab, hab, rfl⟩, rfl⟩ | ⟨_, ⟨ab, hab, rfl⟩, rfl⟩) <;>
    first | exact (hswap ab hab).1.1 | exact (hswap ab hab).1.2
          | exact ((hswap ab hab).2 hq).1 | exact ((hswap ab hab).2 hq).2

private theorem layerStep_ctLenM (d lvl : ℕ) (K : CKKSLeveledKeysResidues)
    (hqs : K.qs.length ≠ 0) (sL : List (List (List ℤ))) (cL : List (List ℤ)) (depth : ℕ)
    (asc : Bool) (cts : List (List ℕ × List ℕ)) (kj : ℕ × ℕ) (hcts : ∀ c ∈ cts, ctLenM d c) :
    (∀ c ∈ ckksBitonicLayerStepResidues d lvl K sL cL depth asc cts kj, ctLenM d c) ∧
      (K.qs.getD lvl 0 ≤ 1 → (2 * min (2 ^ min kj.2 cts.length.size) cts.length) ∣ cts.length →
        ∀ c ∈ ckksBitonicLayerStepResidues d lvl K sL cL depth asc cts kj, c = ctZM d) := by
  dsimp only [ckksBitonicLayerStepResidues]
  set ch := 2 * min (2 ^ min kj.2 cts.length.size) cts.length
  have hsub b : ∀ c ∈ (cts.drop (min (b * ch) cts.length)).take ch, ctLenM d c :=
    fun c hc => hcts c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  refine ⟨fun c hc => (List.mem_append.mp hc).elim
      (fun h => let ⟨b, _, hb⟩ := List.mem_flatMap.mp h
        (compareLayer_ctLenM d lvl K hqs sL cL _ _ (hsub b)).1 c hb)
      (fun h => hcts c (List.mem_of_mem_drop h)), fun hq hdvd c hc => ?_⟩
  rw [show (if ch = 0 then 0 else cts.length / ch) * ch = cts.length by
        split_ifs with h0
        · simpa [h0] using (zero_dvd_iff.mp (h0 ▸ hdvd)).symm
        · exact Nat.div_mul_cancel hdvd,
    Nat.min_self, List.drop_eq_nil_of_le le_rfl, List.append_nil] at hc
  exact let ⟨b, _, hb⟩ := List.mem_flatMap.mp hc
    (compareLayer_ctLenM d lvl K hqs sL cL _ _ (hsub b)).2 hq c hb

private abbrev layerFoldStep (d : ℕ) (K : CKKSLeveledKeysResidues) (depth : ℕ) (asc : Bool)
    (st : List (List ℕ × List ℕ) × ℕ) (p : (ℕ × ℕ) × (List (List (List ℤ)) × List (List ℤ))) :
    List (List ℕ × List ℕ) × ℕ :=
  let stp := 1 + 3 * (p.2.1.length + 1)
  let lv := st.2 - stp
  (ckksBitonicLayerStepResidues d lv K p.2.1 p.2.2 depth asc st.1 p.1, lv)

private theorem runLayers_q1 (d : ℕ) (K : CKKSLeveledKeysResidues) (hqs : K.qs.length ≠ 0)
    (depth : ℕ) (asc : Bool) :
    ∀ (ps : List ((ℕ × ℕ) × (List (List (List ℤ)) × List (List ℤ))))
      (cts : List (List ℕ × List ℕ)) (ℓ : ℕ),
      let out := ps.foldl (layerFoldStep d K depth asc)
        (cts, ℓ + ps.foldl (fun a p => a + (1 + 3 * (p.2.1.length + 1))) 0)
      out.1.length = cts.length ∧ out.2 = ℓ ∧
        ((∀ c ∈ cts, ctLenM d c) → (∀ c ∈ out.1, ctLenM d c) ∧
      (∀ r, cts.length = 2 ^ (r + 1) →
        (∀ p ∈ ps, p.1.2 ≤ r) → ps ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ∀ c ∈ out.1, c = ctZM d)) := by
  intro ps cts ℓ
  induction ps using List.reverseRecOn generalizing ℓ with
  | nil => exact ⟨rfl, by simp, fun hcl => ⟨hcl, fun _ _ _ h => absurd rfl h⟩⟩
  | append_singleton ps' p ih =>
    have hih := ih (ℓ + (1 + 3 * (p.2.1.length + 1)))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_sum_append (fun x : (ℕ × ℕ) × _ => 1 + 3 * (x.2.1.length + 1)) ps' p ℓ]
    generalize ps'.foldl (layerFoldStep d K depth asc) (cts, _) = st at hih ⊢
    obtain ⟨hlen, hlvl, hmem⟩ := hih
    have hsub : st.2 - (1 + 3 * (p.2.1.length + 1)) = ℓ := by omega
    have hhc : (layerFoldStep d K depth asc st p).1 =
        ckksBitonicLayerStepResidues d ℓ K p.2.1 p.2.2 depth asc st.1 p.1 :=
      congrArg (ckksBitonicLayerStepResidues d · K p.2.1 p.2.2 depth asc st.1 p.1) hsub
    have hstep hcl := layerStep_ctLenM d ℓ K hqs p.2.1 p.2.2 depth asc st.1 p.1 (hmem hcl).1
    refine ⟨(ckksBitonicLayerStepResidues_length ..).trans hlen, hsub, fun hcl =>
      ⟨hhc.symm ▸ (hstep hcl).1, fun r hr hbd _ hq c hc => (hstep hcl).2 hq (by
        rw [layerStep_half_eq (hlen.trans hr) (Nat.le_of_lt (Nat.lt_succ_of_le (hbd p (by simp)))),
          hlen, hr, ← pow_succ']
        exact Nat.pow_dvd_pow 2 (Nat.succ_le_succ (hbd p (by simp)))) c (hhc ▸ hc)⟩⟩

private theorem schedule_len : ∀ d,
    ((List.range d).flatMap fun k => (List.range (k + 1)).reverse.map (k, ·)).length =
      BitonicSort.numBitonicLayers d
  | 0 => rfl
  | d + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      schedule_len d, BitonicSort.numBitonicLayers_succ]
    simp

private theorem layerFold_append_pow (d : ℕ) (K : CKKSLeveledKeysResidues)
    (depth depth' : ℕ) (asc ascL ascR : Bool) (r : ℕ) :
    ∀ (ps : List ((ℕ × ℕ) × (List (List (List ℤ)) × List (List ℤ))))
      (l₁ l₂ : List (List ℕ × List ℕ)) (lv : ℕ),
      l₁.length = 2 ^ r → l₂.length = 2 ^ r →
      (∀ p ∈ ps, p.1.2 < r ∧
        (∀ b < 2 ^ (r - 1 - p.1.2),
          (if p.1.1 + 1 = depth then asc else !(b.testBit (p.1.1 - p.1.2))) =
          (if p.1.1 + 1 = depth' then ascL else !(b.testBit (p.1.1 - p.1.2)))) ∧
        (∀ b < 2 ^ (r - 1 - p.1.2),
          (if p.1.1 + 1 = depth then asc
           else !((b + 2 ^ (r - 1 - p.1.2)).testBit (p.1.1 - p.1.2))) =
          (if p.1.1 + 1 = depth' then ascR else !(b.testBit (p.1.1 - p.1.2))))) →
      ps.foldl (layerFoldStep d K depth asc) (l₁ ++ l₂, lv) =
      ((ps.foldl (layerFoldStep d K depth' ascL) (l₁, lv)).1 ++
       (ps.foldl (layerFoldStep d K depth' ascR) (l₂, lv)).1,
       (ps.foldl (layerFoldStep d K depth' ascL) (l₁, lv)).2)
  | [], _, _, _, _, _, _ => rfl
  | p :: ps', l₁, l₂, lv, h1, h2, hbd => by
    obtain ⟨hjr, hL, hR⟩ := hbd p List.mem_cons_self
    simp only [List.foldl_cons, layerFoldStep]
    rw [layerStep_append_pow d (lv - (1 + 3 * (p.2.1.length + 1))) K p.2.1 p.2.2
      depth depth' asc ascL ascR l₁ l₂ r p.1.1 p.1.2 h1 h2 hjr hL hR]
    exact layerFold_append_pow d K depth depth' asc ascL ascR r ps' _ _ _
      ((ckksBitonicLayerStepResidues_length ..).trans h1)
      ((ckksBitonicLayerStepResidues_length ..).trans h2)
      (fun q hq => hbd q (List.mem_cons_of_mem p hq))

private theorem runLayers_q1_of_sum {m k ℓ r top depth : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q ℓ = 1)
    (ascending : Bool) (n : ℕ) (sched : List (ℕ × ℕ)) (hsched : sched.length = n)
    (hpos : 0 < n) (hb : ∀ p ∈ sched, p.2 ≤ r)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + n * (1 + 3 * (k + 1)))))
      (BitonicSort.arity (r + 1))) :
    (sched.zip (stageRoundLeaves P k ℓ n)).foldl
        (layerFoldStep (2 ^ m) (leveledKeysResidues P rlk top) depth ascending)
        (List.ofFn fun p => ctResidues (cts.get p), ℓ + n * (1 + 3 * (k + 1))) =
      (List.ofFn fun _ : Fin (BitonicSort.arity (r + 1)) => ctZM (2 ^ m), ℓ) := by
  have hsum := zip_foldl_sum sched P k ℓ n 0 hsched
  rw [Nat.zero_add] at hsum
  have hf := runLayers_q1 (2 ^ m) (leveledKeysResidues P rlk top)
    (by simp [leveledKeysResidues]) depth ascending
    (sched.zip (stageRoundLeaves P k ℓ n)) (List.ofFn fun p => ctResidues (cts.get p)) ℓ
  rw [hsum] at hf
  rcases hcs : (sched.zip (stageRoundLeaves P k ℓ n)).foldl
      (layerFoldStep (2 ^ m) (leveledKeysResidues P rlk top) depth ascending)
      (List.ofFn fun p => ctResidues (cts.get p), ℓ + n * (1 + 3 * (k + 1))) with ⟨xs, lv⟩
  rw [hcs] at hf
  refine Prod.ext (List.ext_getElem (by rw [hf.1, List.length_ofFn, List.length_ofFn])
    fun i hi _ => ?_) hf.2.1
  rw [List.getElem_ofFn]
  exact (hf.2.2 (ctLenM_ofFn_ctResidues cts)).2 r
    (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow])
    (fun p hp => hb p.1 (List.of_mem_zip hp).1)
    (List.ne_nil_of_length_pos (by
      rw [List.length_zip, hsched, stageRoundLeaves_len, min_self]
      exact hpos))
    (keys_q1 (top := top) P rlk hq).1 xs[i] (List.getElem_mem hi)

private theorem arity_size_sub_one {α : Type*} (l : List α) (r : ℕ)
    (h : l.length = BitonicSort.arity r) : l.length.size - 1 = r := by
  rw [h, BitonicSort.arity_eq_two_pow, Nat.size_pow]
  omega

private theorem mergeFold_eq {m k top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) :
    ∀ (r ℓ kTag : ℕ) (ascending : Bool)
      (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r)),
      (r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top) →
      (((List.range r).reverse.map (kTag, ·)).zip (stageRoundLeaves P k ℓ r)).foldl
        (layerFoldStep (2 ^ m) (leveledKeysResidues P rlk top) (kTag + 1) ascending)
        (List.ofFn fun p => ctResidues (cts.get p), ℓ + r * (1 + 3 * (k + 1))) =
      (List.ofFn fun p => ctResidues ((ckksBitonicMerge P rlk k ℓ r ascending cts).get p), ℓ)
  | 0, ℓ, _, ascending, cts, _ => by
    rw [ckksBitonicMerge_zero]
    simp [stageRoundLeaves, Vector.get_ofFn, ctResidues_cast_eq]
  | r + 1, ℓ, kTag, ascending, cts, ht => by
    let step := 1 + 3 * (k + 1)
    by_cases hq : P.q ℓ = 1
    · rw [show (List.ofFn fun p => ctResidues ((ckksBitonicMerge P rlk k ℓ (r + 1)
          ascending cts).get p)) = _ from
        congrArg List.ofFn <| funext fun _ => ctResidues_q1 P hq _]
      exact runLayers_q1_of_sum P rlk hq ascending (r + 1) _ (by simp) r.succ_pos (fun p hp => by
        obtain ⟨_, hj, rfl⟩ := by simpa [List.mem_map, List.mem_reverse, List.mem_range] using hp
        omega) cts
    · have ht' := ht r.succ_ne_zero hq
      have hlv : ℓ + (r + 1) * step = ℓ + r * step + 1 + 3 * (k + 1) := by ring
      have htop_r : ℓ + r * (1 + 3 * (k + 1)) ≤ top := by
        rw [Nat.succ_mul] at ht'
        omega
      have htopL := layerStep_eq_compareLayer (2 ^ m) (ℓ + r * step) (leveledKeysResidues P rlk top)
        (reluRoundLeaves P k (ℓ + r * step)).1 (reluRoundLeaves P k (ℓ + r * step)).2
        (kTag + 1) ascending (List.ofFn fun p => ctResidues (cts.get p)) r
        (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow])
      rw [Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero _)] at htopL
      let vcast : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * step + 1 + 3 * (k + 1))))
          (BitonicSort.arity (r + 1)) := Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get i
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.singleton_append, stageRoundLeaves, List.zip_cons_cons,
        List.foldl_cons]
      dsimp only [layerFoldStep]
      rw [show ℓ + (r + 1) * step - (1 + 3 * ((reluRoundLeaves P k (ℓ + r * step)).1.length + 1)) =
            ℓ + r * step by
          simp only [reluRoundLeaves, signStepLeafTables_length]
          dsimp only [step] at hlv ⊢
          omega, htopL, show (fun p => ctResidues (cts.get p)) = fun p => ctResidues (vcast.get p)
          from funext fun _ => by simp [vcast, Vector.get_ofFn, ctResidues_cast_eq hlv]]
      rw [show ckksBitonicCompareLayerResidues (2 ^ m) (ℓ + r * step)
            (leveledKeysResidues P rlk top) (reluRoundLeaves P k (ℓ + r * step)).1
            (reluRoundLeaves P k (ℓ + r * step)).2 ascending
            (List.ofFn fun p => ctResidues (vcast.get p)) = List.ofFn fun p => ctResidues
              ((ckksBitonicCompareLayer P rlk k (ℓ + r * step) ascending vcast).get p) from
          ckksBitonicCompareLayerResidues_eq (n := BitonicSort.arity r) (top := top) P rlk
            (fun _ _ => hlv ▸ ht') ascending vcast]
      refine (congrArg (fun xs => List.foldl _ (xs, _) _)
        (splitCast_ctResidues (r := r) rfl _)).trans ?_
      rw [layerFold_append_pow _ _ (kTag + 1) (kTag + 1) ascending ascending ascending r _ _ _ _
          (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow])
          (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow]) (fun p hp => by
            obtain ⟨_, hj, heq⟩ := by
              simpa [List.mem_map, List.mem_reverse, List.mem_range] using (List.of_mem_zip hp).1
            exact ⟨heq ▸ hj, fun _ _ => rfl, fun _ _ => by simp [← heq]⟩),
        mergeFold_eq P rlk r ℓ kTag ascending _ (fun _ _ => htop_r),
        mergeFold_eq P rlk r ℓ kTag ascending _ (fun _ _ => htop_r), ckksBitonicMerge_succ]
      exact Prod.ext (vector_ofFn_append_ctResidues _ _) rfl

/-- `ckksBitonicMergeResidues` agrees with `CKKS.ckksBitonicMerge` mapped to residue lists for all
`m, k, ℓ, r, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem ckksBitonicMergeResidues_eq {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r * (1 + 3 * (k + 1)) ≤ top) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r)) :
    ckksBitonicMergeResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ r) ascending (List.ofFn fun p => ctResidues (cts.get p)) =
      List.ofFn fun p => ctResidues ((ckksBitonicMerge P rlk k ℓ r ascending cts).get p) := by
  dsimp only [ckksBitonicMergeResidues]
  rw [arity_size_sub_one _ r List.length_ofFn, zip_foldl_sum _ P k ℓ r 0 (by simp), Nat.zero_add]
  exact congrArg Prod.fst (mergeFold_eq P rlk r ℓ r ascending cts htop)

private theorem sortStep_split_dirs (r : ℕ) (asc : Bool) {p : (ℕ × ℕ) ×
    (List (List (List ℤ)) × List (List ℤ))} (hi : p.1.1 < r) (hj : p.1.2 < p.1.1 + 1) :
    p.1.2 < r ∧
      (∀ b < 2 ^ (r - 1 - p.1.2),
        (if p.1.1 + 1 = r + 1 then asc else !(b.testBit (p.1.1 - p.1.2))) =
        (if p.1.1 + 1 = r then true else !(b.testBit (p.1.1 - p.1.2)))) ∧
      (∀ b < 2 ^ (r - 1 - p.1.2),
        (if p.1.1 + 1 = r + 1 then asc
         else !((b + 2 ^ (r - 1 - p.1.2)).testBit (p.1.1 - p.1.2))) =
        (if p.1.1 + 1 = r then false else !(b.testBit (p.1.1 - p.1.2)))) := by
  refine ⟨by omega, fun b hb => ?_, fun b hb => ?_⟩
  · rw [ite_eq_right (by omega : p.1.1 + 1 ≠ r + 1)]
    split_ifs with he
    · rw [show p.1.1 - p.1.2 = r - 1 - p.1.2 by omega, Nat.testBit_lt_two_pow hb]
      rfl
    · rfl
  · have ht := Nat.testBit_two_pow_mul_add 1 hb (p.1.1 - p.1.2)
    rw [mul_one, Nat.add_comm] at ht
    rw [ite_eq_right (by omega : p.1.1 + 1 ≠ r + 1), ht]
    by_cases hlt : p.1.1 - p.1.2 < r - 1 - p.1.2
    · rw [ite_eq_left hlt, ite_eq_right (by omega)]
    · rw [ite_eq_right hlt, ite_eq_left (by omega),
        show p.1.1 - p.1.2 = r - 1 - p.1.2 by omega, Nat.sub_self]
      rfl

private theorem sortFold_eq {m k top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) :
    ∀ (r ℓ : ℕ) (ascending : Bool)
      (cts : Vector (Ciphertext (2 ^ m)
        (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))))) (BitonicSort.arity r)),
      (r ≠ 0 → P.q ℓ ≠ 1 → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top) →
      (((List.range r).flatMap fun i => (List.range (i + 1)).reverse.map (i, ·)).zip
          (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers r))).foldl
        (layerFoldStep (2 ^ m) (leveledKeysResidues P rlk top) r ascending)
        (List.ofFn fun p => ctResidues (cts.get p),
          ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) =
      (List.ofFn fun p => ctResidues ((ckksBitonicSort P rlk k ℓ r ascending cts).get p), ℓ)
  | 0, ℓ, ascending, cts, _ => by
    rw [ckksBitonicSort_zero]
    simp [stageRoundLeaves, BitonicSort.numBitonicLayers, Vector.get_ofFn, ctResidues_cast_eq]
  | r + 1, ℓ, ascending, cts, ht => by
    let step := 1 + 3 * (k + 1)
    have hlv : ℓ + BitonicSort.numBitonicLayers (r + 1) * step =
        (ℓ + (r + 1) * step) + BitonicSort.numBitonicLayers r * step := by
      simp only [BitonicSort.numBitonicLayers_succ]
      ring
    by_cases hq : P.q ℓ = 1
    · rw [show (List.ofFn fun p => ctResidues ((ckksBitonicSort P rlk k ℓ (r + 1)
          ascending cts).get p)) = _ from
        congrArg List.ofFn <| funext fun _ => ctResidues_q1 P hq _]
      exact runLayers_q1_of_sum P rlk hq ascending (BitonicSort.numBitonicLayers (r + 1)) _
        (schedule_len (r + 1)) (by rw [BitonicSort.numBitonicLayers_succ]
                                   omega) (fun p hp => by
          obtain ⟨_, _, _, _, rfl⟩ := by
            simpa only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] using hp
          omega) cts
    · rw [show (List.range (r + 1)).flatMap (fun i => (List.range (i + 1)).reverse.map (i, ·)) =
          ((List.range r).flatMap fun i => (List.range (i + 1)).reverse.map (i, ·)) ++
            (List.range (r + 1)).reverse.map (r, ·) by simp [List.range_succ],
        show stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers (r + 1)) =
          stageRoundLeaves P k (ℓ + (r + 1) * step) (BitonicSort.numBitonicLayers r) ++
            stageRoundLeaves P k ℓ (r + 1) by
          rw [BitonicSort.numBitonicLayers_succ, stageRoundLeaves_add],
        List.zip_append (by rw [schedule_len, stageRoundLeaves_len]), List.foldl_append,
        splitCast_ctResidues hlv cts, layerFold_append_pow _ _ (r + 1) r ascending true false r _ _
          _ _ (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow])
          (by rw [List.length_ofFn, BitonicSort.arity_eq_two_pow]) fun p hp => by
            obtain ⟨_, hi, _, hj, heq⟩ := by
              simpa [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] using
                (List.of_mem_zip hp).1
            exact sortStep_split_dirs r ascending (heq ▸ hi) (heq ▸ Nat.lt_succ_of_le hj),
        foldl_pair_lv _ _ _ hlv, foldl_pair_lv _ _ _ hlv,
        sortFold_eq P rlk r (ℓ + (r + 1) * step) true _ (fun _ _ => hlv ▸ ht r.succ_ne_zero hq),
        sortFold_eq P rlk r (ℓ + (r + 1) * step) false _ (fun _ _ => hlv ▸ ht r.succ_ne_zero hq),
        ckksBitonicSort_succ, vector_ofFn_append_ctResidues]
      exact mergeFold_eq P rlk (r + 1) ℓ r ascending _ (fun _ _ =>
        Nat.le_trans (Nat.le_add_right _ _) (hlv ▸ ht r.succ_ne_zero hq))

/-- `ckksBitonicSortResidues` agrees with `CKKS.ckksBitonicSort` mapped to residue lists for all
`m, k, ℓ, r, top : ℕ` with
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem ckksBitonicSortResidues_eq {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top)
    (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))))) (BitonicSort.arity r)) :
    ckksBitonicSortResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers r)) ascending
        (List.ofFn fun p => ctResidues (cts.get p)) =
      List.ofFn fun p => ctResidues ((ckksBitonicSort P rlk k ℓ r ascending cts).get p) := by
  dsimp only [ckksBitonicSortResidues]
  rw [arity_size_sub_one _ r List.length_ofFn,
    zip_foldl_sum _ P k ℓ (BitonicSort.numBitonicLayers r) 0 (schedule_len r), Nat.zero_add]
  exact congrArg Prod.fst (sortFold_eq P rlk r ℓ ascending cts htop)

/-! ### 3. End-to-End Centered-Integer Decryption and Analytic Bridges -/

private theorem decrypt_zero_ct_allZero {m q : ℕ} (s : List ℕ) (ct : List ℕ × List ℕ)
    (hc : ct = ctZM (2 ^ m)) :
    ckksDecryptIntResidues (2 ^ m) q s ct = List.replicate (2 ^ m) 0 := by
  subst hc
  exact ckksDecryptIntResidues_zero_ct (2 ^ m) q s (ctZM (2 ^ m))
    (fun _ h => List.eq_of_mem_replicate h) (fun _ h => List.eq_of_mem_replicate h)

/-- `ckksAbsDecryptResidues` agrees with centered-integer decryption of `CKKS.ckksAbs` for all
`m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top`. -/
theorem ckksAbsDecryptResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * k))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksAbsDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1)) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksAbs P rlk k ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · dsimp only [ckksAbsDecryptResidues, ckksAbsResidues]
    rw [decrypt_zero_ct_allZero _ _
      ((mulRescale_len_q1 _ _ _ _ _ _ _ _).2 (keys_q1 (top := top) P rlk hq).1),
      show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ =>
        @Subsingleton.elim (ZMod (P.q ℓ)) (hq ▸ inferInstance) _ 0)]
    simp [centerLiftPoly]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 1 + 3 * k)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksAbsDecryptResidues]
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'), ckksAbsResidues_eq P rlk htop,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksCompareSwapDecryptResidues` agrees with centered-integer decryptions of both outputs of
`CKKS.ckksCompareSwap` for all `m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`. -/
theorem ckksCompareSwapDecryptResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m))
    (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    let res := ckksCompareSwap P rlk k ℓ
      (encrypt (castPoly s_key) a_a msg_a e_a) (encrypt (castPoly s_key) a_b msg_b e_b)
    ckksCompareSwapDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
        (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
        (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
        (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs) =
      (List.ofFn (centerLiftPoly (res.1.phase (castPoly (q := P.q ℓ) s_key))).coeffs,
       List.ofFn (centerLiftPoly (res.2.phase (castPoly (q := P.q ℓ) s_key))).coeffs) := by
  by_cases hq : P.q ℓ = 1
  · have hq1 := (keys_q1 (top := top) P rlk hq).1
    have hlen : (leveledKeysResidues P rlk top).qs.length ≠ 0 := by simp [leveledKeysResidues]
    dsimp only [ckksCompareSwapDecryptResidues, ckksCompareSwapResidues]
    rw [signStepLeafTables_length]
    let qT := (leveledKeysResidues P rlk top).qs.getD (ℓ + 1 + 3 * (k + 1)) 0
    let sT := (List.ofFn s_key.coeffs).map fun c => (c % (qT : ℤ)).toNat
    let ctA := ckksEncryptResidues (2 ^ m) qT sT (polyResidues a_a.coeffs) (List.ofFn msg_a.coeffs)
      (List.ofFn e_a.coeffs)
    let ctB := ckksEncryptResidues (2 ^ m) qT sT (polyResidues a_b.coeffs) (List.ofFn msg_b.coeffs)
      (List.ofFn e_b.coeffs)
    have hda := (dropLevels_len_q1 (2 ^ m) (leveledKeysResidues P rlk top) (1 + 3 * (k + 1)) ℓ
      ctA (ctLenM_ckksEncrypt ..)).2 (by omega) hlen hq1
    have hdb := (dropLevels_len_q1 (2 ^ m) (leveledKeysResidues P rlk top) (1 + 3 * (k + 1)) ℓ
      ctB (ctLenM_ckksEncrypt ..)).2 (by omega) hlen hq1
    have hrel := (ckksReluResidues_len_q1 (2 ^ m) ℓ (leveledKeysResidues P rlk top)
      (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
      (ctSubResidues qT ctA ctB)).2 hq1
    have hqeq : (leveledKeysResidues P rlk top).qs.getD (ℓ + (1 + 3 * (k + 1))) 0 = qT :=
      congrArg (fun x => (leveledKeysResidues P rlk top).qs.getD x 0)
        (add_assoc ℓ 1 (3 * (k + 1))).symm
    rw [hqeq, hda, hdb, hrel,
      show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ =>
        @Subsingleton.elim (ZMod (P.q ℓ)) (hq ▸ inferInstance) _ 0),
      show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ =>
        @Subsingleton.elim (ZMod (P.q ℓ)) (hq ▸ inferInstance) _ 0),
      (ctSubAdd_zero_ct _ _).1, (ctSubAdd_zero_ct _ _).2, decrypt_zero_ct_allZero _ _ rfl]
    simp [centerLiftPoly]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksCompareSwapDecryptResidues]
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksCompareSwapResidues_eq P rlk htop,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksTournamentMaxDecryptResidues` agrees with centered-integer decryption of
`CKKS.ckksTournamentMax` for all `m, k, ℓ, r, top : ℕ` with
`(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem ckksTournamentMaxDecryptResidues_eq {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m))
    (a : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + r * (1 + 3 * (k + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    let cts := Vector.ofFn fun i => encrypt (castPoly s_key) (a i) (msg i) (e i)
    ckksTournamentMaxDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ r) (List.ofFn s_key.coeffs) inputs =
      List.ofFn (centerLiftPoly ((ckksTournamentMax P rlk k ℓ r cts).phase
        (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · dsimp only
    rw [show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ =>
      @Subsingleton.elim (ZMod (P.q ℓ)) (hq ▸ inferInstance) _ 0)]
    simp only [centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksTournamentMaxDecryptResidues]
    cases r with
    | zero =>
      have h0 : ℓ ≤ top := by simpa using htop (Or.inl rfl)
      have hqout : (leveledKeysResidues P rlk top).qs.getD ℓ 0 = 1 :=
        (leveledKeys_qs_getD P rlk h0).trans hq
      rw [hqout, ckksDecryptInt_q1_eq_zero]
      simp
    | succ r' =>
      dsimp only [ckksTournamentMaxResidues]
      rw [stageRoundLeaves_sum, Nat.zero_add,
        tournFold_q1 (r := r') P rlk hq _ (by simp [BitonicSort.arity_eq_two_pow])
          (ctLenM_map_encrypt (2 ^ m) _ _ _),
        List.getD_cons_zero, decrypt_zero_ct_allZero _ _ rfl]
      simp
  · have htop' := htop (Or.inr hq)
    have : NeZero (P.q (ℓ + r * (1 + 3 * (k + 1)))) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksTournamentMaxDecryptResidues]
    rw [stageRoundLeaves_sum, Nat.zero_add, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      List.map_ofFn]
    have hmap : (List.ofFn ((fun inp => ckksEncryptResidues (2 ^ m)
        (P.q (ℓ + r * (1 + 3 * (k + 1))))
        (polyResidues (castPoly (q := P.q (ℓ + r * (1 + 3 * (k + 1)))) s_key).coeffs)
        inp.a inp.msg inp.e) ∘ fun i =>
          CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
            (List.ofFn (e i).coeffs))) =
        List.ofFn fun p => ctResidues ((Vector.ofFn fun i =>
          encrypt (castPoly s_key) (a i) (msg i) (e i)).get p) := by
      congr 1
      funext i
      simp [Vector.get_ofFn, ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne')]
    rw [hmap, ckksTournamentMaxResidues_eq P rlk (fun _ _ => htop'),
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

private theorem bitonicSortDecrypt_q1 {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q ℓ = 1)
    (htop : (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top)
    (ascending : Bool) (s_key : List ℤ) (inps : List CKKSPlainInput)
    (hlen : inps.length = BitonicSort.arity r) :
    ckksBitonicSortDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers r)) ascending s_key inps =
      List.replicate (BitonicSort.arity r) (List.replicate (2 ^ m) 0) := by
  dsimp only [ckksBitonicSortDecryptResidues, ckksBitonicSortResidues]
  rw [arity_size_sub_one inps r hlen]
  cases r with
  | zero =>
    rcases inps with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [BitonicSort.arity] at hlen
    simp only [BitonicSort.numBitonicLayers, BitonicSort.arity, List.map_cons, List.map_nil,
      List.length_singleton, show (1 : ℕ).size = 1 from rfl, Nat.sub_self, List.range_zero,
      List.flatMap_nil, List.zip_nil_left, List.foldl_nil, Nat.add_zero]
    rw [leveledKeys_qs_getD P rlk (by simpa [BitonicSort.numBitonicLayers] using htop (Or.inl rfl)),
      hq, ckksDecryptInt_q1_eq_zero]
    rfl
  | succ r' =>
    let s := (List.range (r' + 1)).flatMap fun i => (List.range (i + 1)).reverse.map (i, ·)
    have hsum : _ = _ := Nat.zero_add _ ▸
      zip_foldl_sum s P k ℓ (BitonicSort.numBitonicLayers (r' + 1)) 0 (schedule_len (r' + 1))
    rw [hsum, arity_size_sub_one _ (r' + 1) (by rw [List.length_map, hlen]), hsum]
    have hf := runLayers_q1 (2 ^ m) (leveledKeysResidues P rlk top) (by simp [leveledKeysResidues])
      (r' + 1) ascending (s.zip (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers (r' + 1))))
      (inps.map fun i => ckksEncryptResidues (2 ^ m) ((leveledKeysResidues P rlk top).qs.getD
        (ℓ + BitonicSort.numBitonicLayers (r' + 1) * (1 + 3 * (k + 1))) 0) (s_key.map fun c =>
        (c % ((leveledKeysResidues P rlk top).qs.getD
          (ℓ + BitonicSort.numBitonicLayers (r' + 1) * (1 + 3 * (k + 1))) 0 : ℤ)).toNat)
        i.a i.msg i.e) ℓ
    rw [hsum] at hf
    refine List.ext_getElem (by simpa only [List.length_map, List.length_replicate, hlen] using
      hf.1) fun i hi _ => (List.getElem_map ..).trans ((decrypt_zero_ct_allZero _ _
        ((hf.2.2 (ctLenM_map_encrypt (2 ^ m) _ _ inps)).2 r' (by rw [List.length_map, hlen,
          BitonicSort.arity_eq_two_pow]) (fun p hp => (by simpa only [s, List.mem_flatMap,
            List.mem_range, List.mem_map, List.mem_reverse] using (List.of_mem_zip hp).1 :
            ∃ x < r' + 1, ∃ y < x + 1, (x, y) = p.1).elim fun _ hx => hx.2.elim fun _ hy =>
            hy.2.symm ▸ Nat.le_of_lt_succ (hy.1.trans_le hx.1))
          (List.ne_nil_of_length_pos (Nat.add_pos_right _ r'.succ_pos |> fun hp => by
            simpa only [List.length_zip, show s.length = BitonicSort.numBitonicLayers (r' + 1)
              from schedule_len (r' + 1), stageRoundLeaves_len, min_self,
              BitonicSort.numBitonicLayers_succ] using hp))
          (keys_q1 (top := top) P rlk hq).1 _
          (List.getElem_mem (by simpa only [List.length_map] using hi)))).trans
      (List.getElem_replicate ..).symm)

/-- `ckksBitonicSortDecryptResidues` agrees with centered-integer decryptions of all outputs of
`CKKS.ckksBitonicSort` for all `m, k, ℓ, r, top : ℕ` with
`(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem ckksBitonicSortDecryptResidues_eq {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top)
    (ascending : Bool) (s_key : Negacyclic ℤ (2 ^ m))
    (a : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q
      (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    let cts := Vector.ofFn fun i => encrypt (castPoly s_key) (a i) (msg i) (e i)
    ckksBitonicSortDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers r)) ascending
        (List.ofFn s_key.coeffs) inputs =
      List.ofFn fun i => List.ofFn (centerLiftPoly
        (((ckksBitonicSort P rlk k ℓ r ascending cts).get i).phase
          (castPoly (q := P.q ℓ) s_key))).coeffs := by
  dsimp only
  by_cases hq : P.q ℓ = 1
  · rw [bitonicSortDecrypt_q1 P rlk hq htop ascending _ _ List.length_ofFn]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp [show ∀ (c : Ciphertext (2 ^ m) (P.q ℓ))
      s, c.phase s = 0 from fun _ _ => Negacyclic.ext (funext fun _ =>
        @Subsingleton.elim (ZMod (P.q ℓ)) (hq ▸ inferInstance) _ 0), centerLiftPoly]
  · have _ : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    have _ : NeZero (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)))) :=
      ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksBitonicSortDecryptResidues]
    rw [arity_size_sub_one _ r List.length_ofFn, zip_foldl_sum _ P k ℓ
      (BitonicSort.numBitonicLayers r) 0 (schedule_len r), Nat.zero_add,
      leveledKeys_qs_getD P rlk (htop (Or.inr hq)), leveledKeys_qs_getD P rlk
      (Nat.le_of_add_right_le (htop (Or.inr hq))), intResidues_castPoly (fun _ => P.q_pos _),
      intResidues_castPoly (fun _ => P.q_pos _), List.map_ofFn, show (List.ofFn (_ ∘ _)) =
        List.ofFn fun p => ctResidues ((Vector.ofFn fun i => encrypt (castPoly s_key) (a i)
          (msg i) (e i)).get p) from congrArg List.ofFn <| funext fun _ => by
          simp [ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne')],
      ckksBitonicSortResidues_eq P rlk (fun _ _ => htop (Or.inr hq)), List.map_ofFn]
    exact congrArg _ <| funext fun _ => ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne') _ _

end Cslib.Crypto.RLWE.CKKS
