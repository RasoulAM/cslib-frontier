/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative.Core
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApprox
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Sign, Comparison, and ReLU

Native residue-list realizations, exact semantic equivalences, `CKKS.decode` and error-bound
bridges, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the
iterative cubic Newton–Schulz sign, comparison, and ReLU evaluators in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean` (background:
[CheonKimKimSong2017, LeeLeeLeeKimNo2021]). Concrete active, boundary, and input-separation
witnesses live in `CslibFrontierTests.Crypto.CKKS` (`section NativeLeveledWitnesses`).

## Scope

All six `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in unary
(`encUnary`). Level `ℓ`, moduli and keys (`keys : CKKSLeveledKeysResidues`), precomputed step
tables (`stepLeaves : List (List (List ℤ))`), comparison leaf tables (`compLeaves : List (List
ℤ)`), signed secret key `s_key`, masks, messages, errors, and ciphertexts use binary encodings
(`encNat`, `encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`,
`encIntTable`). The iteration count `k = stepLeaves.length` is derived
directly from `stepLeaves`, so there is no unary `k` argument. `leveledKeysResidues`,
`signStepLeafTables`, and `chebBSGSLeafCoeffs` (for `compLeaves`) are `noncomputable`
representation maps passed as precomputed binary inputs, so the PPT bounds are polynomial in
their encoded sizes rather than in binary `k` or real coefficients. Complex-slot `CKKS.decode` is
`noncomputable` and lies outside the PPT theorems (which cover residue evaluation and centered
integer decryption only).

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
with level-table bounds guarded on non-trivial output modulus/size:
`k ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * k ≤ top` (`ckksIterSignResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top` (`ckksCompareResidues_eq`, `ckksCompareDecryptResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top` (`ckksReluResidues_eq`, `ckksReluDecryptResidues_eq`),
`(k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top` (`ckksIterSignDecryptResidues_eq`),
`m ≠ 0 → (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top`
(`decode_ckksIterSignDecryptResidues_eq_decrypt`),
`m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top` (`decode_ckksCompareDecryptResidues_eq_decrypt`),
`m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top` (`decode_ckksReluDecryptResidues_eq_decrypt`), and
unconditional `ℓ + 3 * (k₁ + k₂) ≤ top`, `ℓ + 3 * (k₁ + k₂ + 1) ≤ top`, and
`ℓ + 1 + 3 * (k₁ + k₂ + 1) ≤ top` for the three `decode_*_error_le` bridges (where `j : Fin (2 ^ m /
2)` forces `m ≥ 1`, and the no-wrap budget forces `P.q ℓ ≥ 3` whenever a cubic step executes). All
18 headline theorems are registered in `CslibFrontierResults.Entries.CKKSSignApproxNative`.
Noise bounds and real approximation bounds are chained directly from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`. Minimax polynomial synthesis,
adaptive step counts, lazy rescaling, and IND-CPA security reductions are out of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.signStepLeafTables` (noncomputable): precomputed degree-3 Chebyshev
  leaf-coefficient tables for `k` sign steps from level `ℓ + 3 * k` down to `ℓ`.
* `Cslib.Crypto.RLWE.CKKS.ckksIterSignResidues`, `Cslib.Crypto.RLWE.CKKS.ckksCompareResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksReluResidues`: native residue-list leveled CKKS sign, comparison,
  and ReLU evaluators.
* `Cslib.Crypto.RLWE.CKKS.ckksIterSignDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksReluDecryptResidues`: end-to-end encrypt–evaluate–centered-integer-
  decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksIterSignResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksReluResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksIterSignDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksReluDecryptResidues_eq`: exact semantic equivalences against
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksIterSignDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksCompareDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksReluDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksIterSignDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksCompareDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksReluDecryptResidues_error_le`: `CKKS.decode` equivalences and
  end-to-end error bounds.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksIterSignResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksCompareResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksReluResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksIterSignDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksReluDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary).

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, LNCS, pp. 618–647,
  Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Precomputed Step Tables and Native Operations -/

/-- Precomputed degree-3 Chebyshev leaf-coefficient tables for `k` sign steps in execution order
(top level `ℓ + 3 * (k - 1)` down to `ℓ`). -/
@[expose] noncomputable def signStepLeafTables {m : ℕ} (P : LeveledParams m) :
    (k ℓ : ℕ) → List (List (List ℤ))
  | 0, _ => []
  | k + 1, ℓ =>
      chebBSGSLeafCoeffs P 1 1 (ℓ + 3 * k) signStepCoeffs :: signStepLeafTables P k ℓ

/-- Native leveled CKKS iterative cubic sign evaluator matching `CKKS.ckksIterSign`, deriving the
step count `k = stepLeaves.length` from `stepLeaves` and folding from level `ℓ + 3 * k` down to
level `ℓ` by `3` levels per step. -/
@[expose] def ckksIterSignResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (stepLeaves.foldl (fun st leaves =>
    let lvl := st.2 - 3
    (ckksChebBSGSResidues d 1 1 lvl keys leaves st.1, lvl))
    (ct, ℓ + 3 * stepLeaves.length)).1

/-- Native leveled CKKS comparison indicator matching `CKKS.ckksCompare`: subtracts `ct_b` from
`ct_a` at level `ℓ + 3 * (stepLeaves.length + 1)`, evaluates `ckksIterSignResidues` down to
`ℓ + 3`, and finishes with one `compStepCoeffs` Chebyshev BSGS step to level `ℓ`. -/
@[expose] def ckksCompareResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ))
    (ct_a ct_b : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let q_top := keys.qs.getD (ℓ + 3 * (stepLeaves.length + 1)) 0
  let diff := ctSubResidues q_top ct_a ct_b
  let sgn := ckksIterSignResidues d (ℓ + 3) keys stepLeaves diff
  ckksChebBSGSResidues d 1 1 ℓ keys compLeaves sgn

/-- Native leveled CKKS ReLU evaluator matching `CKKS.ckksRelu`: drops `3 * (stepLeaves.length + 1)`
levels to `ℓ + 1`, computes the comparison indicator against zero at `ℓ + 1`, and multiplies with
relinearization and rescaling down to level `ℓ`. -/
@[expose] def ckksReluResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let dropped := ckksDropLevelsResidues d (3 * (stepLeaves.length + 1)) (ℓ + 1) keys ct
  let zero := (List.replicate d 0, List.replicate d 0)
  let ind := ckksCompareResidues d (ℓ + 1) keys stepLeaves compLeaves ct zero
  ckksMulRescaleResidues d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0) keys.b
    (keys.ksLens.getD (ℓ + 1) 0) (keys.rlks.getD (ℓ + 1) []) dropped ind

/-- End-to-end native CKKS encrypt → iterative sign → centered integer decrypt pipeline, reducing
the signed secret key `s_key` modulo both input and output level moduli. -/
@[expose] def ckksIterSignDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + 3 * stepLeaves.length) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  let out := ckksIterSignResidues d ℓ keys stepLeaves ct
  ckksDecryptIntResidues d q_out s_out out

/-- End-to-end native CKKS encrypt pair → compare → centered integer decrypt pipeline, reducing the
signed secret key `s_key` modulo both input and output level moduli. -/
@[expose] def ckksCompareDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ)) (s_key : List ℤ)
    (a_a a_b : List ℕ) (msg_a e_a msg_b e_b : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + 3 * (stepLeaves.length + 1)) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct_a := ckksEncryptResidues d q_top s_top a_a msg_a e_a
  let ct_b := ckksEncryptResidues d q_top s_top a_b msg_b e_b
  let out := ckksCompareResidues d ℓ keys stepLeaves compLeaves ct_a ct_b
  ckksDecryptIntResidues d q_out s_out out

/-- End-to-end native CKKS encrypt → ReLU → centered integer decrypt pipeline, reducing the signed
secret key `s_key` modulo both input and output level moduli. -/
@[expose] def ckksReluDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (stepLeaves : List (List (List ℤ))) (compLeaves : List (List ℤ)) (s_key : List ℤ)
    (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + 1 + 3 * (stepLeaves.length + 1)) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  let out := ckksReluResidues d ℓ keys stepLeaves compLeaves ct
  ckksDecryptIntResidues d q_out s_out out

/-! ### 2. Exact Semantic Equivalences and Analytic Bridges -/

private theorem signStepLeafTables_length {m : ℕ} (P : LeveledParams m) :
    ∀ k ℓ, (signStepLeafTables P k ℓ).length = k
  | 0, _ => rfl
  | k + 1, ℓ => congrArg (· + 1) (signStepLeafTables_length P k ℓ)

private theorem ckksIterSignResidues_cons (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (leaf : List (List ℤ)) (rest : List (List (List ℤ))) (ct : List ℕ × List ℕ) :
    ckksIterSignResidues d ℓ keys (leaf :: rest) ct =
      ckksIterSignResidues d ℓ keys rest
        (ckksChebBSGSResidues d 1 1 (ℓ + 3 * rest.length) keys leaf ct) := by
  simp only [ckksIterSignResidues, List.length_cons, List.foldl_cons,
    show ℓ + 3 * (rest.length + 1) - 3 = ℓ + 3 * rest.length by omega]

private theorem ckksIterSignResidues_len_q1 (d ℓ : ℕ) (K : CKKSLeveledKeysResidues) :
    ∀ (steps : List (List (List ℤ))) (ct : List ℕ × List ℕ), ctLen d ct →
      ctLen d (ckksIterSignResidues d ℓ K steps ct) ∧
        (steps ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ckksIterSignResidues d ℓ K steps ct = ctZ d)
  | [], _, hct => ⟨hct, fun h => absurd rfl h⟩
  | leaf :: rest, ct, hct => by
    rw [ckksIterSignResidues_cons]
    have hb := ckksChebBSGSResidues_len_q1 d 1 1 (ℓ + 3 * rest.length) K leaf ct
      (fun _ _ => ⟨hct.1.ge, hct.2.ge⟩)
    rcases rest with _ | ⟨l₂, rest'⟩
    · simp only [ckksIterSignResidues, List.length_nil, List.foldl_nil, mul_zero, add_zero] at hb ⊢
      exact ⟨hb.1, fun _ hq => hb.2 hq⟩
    · have ihr := ckksIterSignResidues_len_q1 d ℓ K (l₂ :: rest') _ hb.1
      exact ⟨ihr.1, fun _ hq => ihr.2 (List.cons_ne_nil _ _) hq⟩

/-- `ckksIterSignResidues` agrees with `ctResidues (CKKS.ckksIterSign P rlk k ℓ ct)` for all
`m, k, ℓ, top : ℕ` with `k ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * k ≤ top`. -/
theorem ckksIterSignResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : k ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * k ≤ top)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3 * k))) :
    ckksIterSignResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (signStepLeafTables P k ℓ)
        (ctResidues ct) =
      ctResidues (ckksIterSign P rlk k ℓ ct) := by
  induction k with
  | zero => simp [ckksIterSignResidues, signStepLeafTables, ckksIterSign]
  | succ k ih =>
    by_cases hq : P.q ℓ = 1
    · rw [ctResidues_q1 P hq]
      exact (ckksIterSignResidues_len_q1 (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P (k + 1) ℓ) (ctResidues ct)
        (by simp [ctLen, ctResidues, polyResidues])).2
        (List.cons_ne_nil _ _) (keys_q1 P rlk hq).1
    · have htop' := htop k.succ_ne_zero hq
      dsimp only [signStepLeafTables]
      rw [ckksIterSignResidues_cons, signStepLeafTables_length,
        show ckksChebBSGSResidues (2 ^ m) 1 1 (ℓ + 3 * k) (leveledKeysResidues P rlk top)
            (chebBSGSLeafCoeffs P 1 1 (ℓ + 3 * k) signStepCoeffs) (ctResidues ct) =
          ctResidues (ckksChebBSGS P rlk 1 1 (ℓ + 3 * k) signStepCoeffs ct) from
          ckksChebBSGSResidues_eq (top := top) P rlk (fun _ => by omega) signStepCoeffs ct]
      exact ih (fun _ _ => by omega) _

/-- `ckksCompareResidues` agrees with `ctResidues (CKKS.ckksCompare P rlk k ℓ ct_a ct_b)` for all
`m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top`. -/
theorem ckksCompareResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 3 * (k + 1)))) :
    ckksCompareResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (signStepLeafTables P k (ℓ + 3))
        (chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs) (ctResidues ct_a) (ctResidues ct_b) =
      ctResidues (ckksCompare P rlk k ℓ ct_a ct_b) := by
  by_cases hq : P.q ℓ = 1
  · have hdiff : ctLen (2 ^ m) (ctSubResidues
        ((leveledKeysResidues P rlk top).qs.getD (ℓ + 3 * ((signStepLeafTables P k (ℓ + 3)).length
          + 1)) 0) (ctResidues ct_a) (ctResidues ct_b)) := by
      simp [ctLen, ctSubResidues, subResidues, ctResidues, polyResidues]
    have hsgn := (ckksIterSignResidues_len_q1 (2 ^ m) (ℓ + 3) (leveledKeysResidues P rlk top)
      (signStepLeafTables P k (ℓ + 3)) _ hdiff).1
    rw [ctResidues_q1 P hq]
    exact (ckksChebBSGSResidues_len_q1 (2 ^ m) 1 1 ℓ (leveledKeysResidues P rlk top) _ _
      (fun _ _ => ⟨hsgn.1.ge, hsgn.2.ge⟩)).2 (keys_q1 P rlk hq).1
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    have hcast : ℓ + 3 * (k + 1) = ℓ + 3 + 3 * k := by ring
    dsimp only [ckksCompareResidues, ckksCompare]
    have hcast_eq : ∀ {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂) (c : Ciphertext (2 ^ m) (P.q ℓ₁)),
        ctResidues (congrArg P.q h ▸ c) = ctResidues c := fun h c => by
      subst h
      rfl
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop', ctSubResidues_eq,
      ← hcast_eq hcast (ct_a - ct_b),
      ckksIterSignResidues_eq P rlk (fun _ _ => by omega),
      ckksChebBSGSResidues_eq P rlk (fun _ => by omega)]

/-- `ckksReluResidues` agrees with `ctResidues (CKKS.ckksRelu P rlk k ℓ ct)` for all
`m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`. -/
theorem ckksReluResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) :
    ckksReluResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
        (ctResidues ct) =
      ctResidues (ckksRelu P rlk k ℓ ct) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    exact (mulRescale_len_q1 (2 ^ m) _ _ _ _ _ _ _).2 (keys_q1 P rlk hq).1
  · have htop' := htop hq
    have hz : (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
        ctResidues (0 : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) := by
      simp [ctResidues, polyResidues]
    dsimp only [ckksReluResidues, ckksRelu, mulRescale]
    rw [signStepLeafTables_length, hz,
      ckksDropLevelsResidues_eq P rlk (fun _ _ => by omega) ct,
      ckksCompareResidues_eq P rlk (fun _ => by omega) ct 0,
      leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      leveledKeys_ksLens_getD P rlk (by omega : ℓ + 1 ≤ top),
      leveledKeys_rlks_getD P rlk (by omega : ℓ + 1 ≤ top),
      show (leveledKeysResidues P rlk top).b = P.b from rfl,
      ckksMulRescaleResidues_eq]

private theorem ckksEncryptResidues_len (d q : ℕ) (s a : List ℕ) (m e : List ℤ) :
    ctLen d (ckksEncryptResidues d q s a m e) := by
  simp [ckksEncryptResidues, padResidues, ctLen]

private theorem ckksDecryptInt_q1_eq_zero {m q : ℕ} (hq : q = 1) (s : List ℕ)
    (ct : List ℕ × List ℕ) : ckksDecryptIntResidues (2 ^ m) q s ct = List.replicate (2 ^ m) 0 := by
  subst hq
  simp [ckksDecryptIntResidues, subResidues, padResidues, negacyclicMulResidues,
    valMinAbsResidue]

private theorem phase_q1_eq_zero {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) (s : Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) :
    ct.phase s = 0 := by
  have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
  ext i
  exact Subsingleton.elim _ 0

/-- `ckksIterSignDecryptResidues` agrees with `List.ofFn (centerLiftPoly ((ckksIterSign ...).phase
(castPoly s_key))).coeffs` for all `m, k, ℓ, top : ℕ` with
`(k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top`. -/
theorem ckksIterSignDecryptResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 3 * k))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksIterSignDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k ℓ) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksIterSign P rlk k ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · rw [phase_q1_eq_zero P hq]
    simp only [centerLiftPoly, Negacyclic.coeffs_ofCoeffs,
      ckksIterSignDecryptResidues, signStepLeafTables_length]
    cases k with
    | zero =>
      rw [leveledKeys_qs_getD P rlk (by simpa using htop (Or.inl rfl)), hq,
        ckksDecryptInt_q1_eq_zero rfl]
      simp
    | succ k' =>
      rw [(ckksIterSignResidues_len_q1 (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P (k' + 1) ℓ) _
          (ckksEncryptResidues_len _ _ _ _ _ _)).2 (List.cons_ne_nil _ _)
          (keys_q1 P rlk hq).1,
        ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
          (fun _ h => List.eq_of_mem_replicate h)]
      simp
  · have htop' := htop (Or.inr hq)
    have : NeZero (P.q (ℓ + 3 * k)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksIterSignDecryptResidues]
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _),
      intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksIterSignResidues_eq P rlk (fun _ _ => htop'),
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksCompareDecryptResidues` agrees with `List.ofFn (centerLiftPoly ((ckksCompare ...).phase
(castPoly s_key))).coeffs` for all `m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top`. -/
theorem ckksCompareDecryptResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 3 * (k + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    ckksCompareDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 3)) (chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs)
        (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
        (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
        (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs) =
      List.ofFn (centerLiftPoly ((ckksCompare P rlk k ℓ (encrypt (castPoly s_key) a_a msg_a e_a)
        (encrypt (castPoly s_key) a_b msg_b e_b)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · let q_t := (leveledKeysResidues P rlk top).qs.getD
      (ℓ + 3 * ((signStepLeafTables P k (ℓ + 3)).length + 1)) 0
    let s_t := (List.ofFn s_key.coeffs).map fun c => (c % (q_t : ℤ)).toNat
    have hdiff : ctLen (2 ^ m) (ctSubResidues q_t
        (ckksEncryptResidues (2 ^ m) q_t s_t (polyResidues a_a.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs))
        (ckksEncryptResidues (2 ^ m) q_t s_t (polyResidues a_b.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs))) := by
      simp [ctLen, ctSubResidues, subResidues, ckksEncryptResidues, padResidues]
    have hsgn := (ckksIterSignResidues_len_q1 (2 ^ m) (ℓ + 3) (leveledKeysResidues P rlk top)
      (signStepLeafTables P k (ℓ + 3)) _ hdiff).1
    dsimp only [ckksCompareDecryptResidues, ckksCompareResidues]
    rw [(ckksChebBSGSResidues_len_q1 (2 ^ m) 1 1 ℓ (leveledKeysResidues P rlk top) _ _
          (fun _ _ => ⟨hsgn.1.ge, hsgn.2.ge⟩)).2 (keys_q1 P rlk hq).1,
      ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
        (fun _ h => List.eq_of_mem_replicate h), phase_q1_eq_zero P hq]
    simp [centerLiftPoly]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksCompareDecryptResidues]
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _),
      intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksCompareResidues_eq P rlk htop,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksReluDecryptResidues` agrees with `List.ofFn (centerLiftPoly ((ckksRelu ...).phase
(castPoly s_key))).coeffs` for all `m, k, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`.
-/
theorem ckksReluDecryptResidues_eq {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksReluDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
        (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksRelu P rlk k ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · dsimp only [ckksReluDecryptResidues, ckksReluResidues]
    rw [(mulRescale_len_q1 (2 ^ m) _ _ _ _ _ _ _).2 (keys_q1 P rlk hq).1,
      ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
        (fun _ h => List.eq_of_mem_replicate h), phase_q1_eq_zero P hq]
    simp [centerLiftPoly]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksReluDecryptResidues]
    rw [signStepLeafTables_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _),
      intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksReluResidues_eq P rlk htop,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- Decoding `ckksIterSignDecryptResidues` agrees with `CKKS.decrypt` on `ckksIterSign` for all
`m, k, ℓ, top : ℕ` with `m ≠ 0 → (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top`. -/
theorem decode_ckksIterSignDecryptResidues_eq_decrypt {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 3 * k))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksIterSignDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P k ℓ) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksIterSign P rlk k ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      (ckksIterSignDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding `ckksCompareDecryptResidues` agrees with `CKKS.decrypt` on `ckksCompare` for all
`m, k, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top`. -/
theorem decode_ckksCompareDecryptResidues_eq_decrypt {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 3 * (k + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksCompareDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P k (ℓ + 3)) (chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs)
          (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksCompare P rlk k ℓ (encrypt (castPoly s_key) a_a msg_a e_a)
          (encrypt (castPoly s_key) a_b msg_b e_b)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      (ckksCompareDecryptResidues_eq P rlk (htop hm) s_key a_a a_b msg_a e_a msg_b e_b)

/-- Decoding `ckksReluDecryptResidues` agrees with `CKKS.decrypt` on `ckksRelu` for all
`m, k, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`. -/
theorem decode_ckksReluDecryptResidues_eq_decrypt {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksReluDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRelu P rlk k ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      (ckksReluDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- End-to-end decoding error bound chaining `ckksIterSignDecryptResidues` to
`CKKS.decrypt_ckksIterSign_error_le`. -/
theorem decode_ckksIterSignDecryptResidues_error_le {m k₁ k₂ ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : k₁ + k₂ ≠ 0 → P.ValidRelinKeys s_key rlk) (htop : ℓ + 3 * (k₁ + k₂) ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + 3 * (k₁ + k₂)))) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ} (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ (ℓ + 3 * (k₁ + k₂)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksIterSignErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) (hxj : δ ≤ |x j|) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksIterSignDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P (k₁ + k₂) ℓ) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      ((if 0 < x j then 1 else -1 : ℝ) : ℂ)‖ ≤
      ckksIterSignErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ + (2 / 3) * (3 / 4) ^ (2 ^ k₂) := by
  rw [decode_ckksIterSignDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a msg e]
  exact decrypt_ckksIterSign_error_le P s_key rlk k₁ k₂ ℓ hrlk
    (encrypt (castPoly s_key) a msg e) (msg + e) x (by rw [phase_encrypt, map_add]) hx hE
    hnowrap hk₁ j hxj

/-- End-to-end decoding error bound chaining `ckksCompareDecryptResidues` to
`CKKS.decrypt_ckksCompare_error_le`. -/
theorem decode_ckksCompareDecryptResidues_error_le {m k₁ k₂ ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + 3 * (k₁ + k₂ + 1) ≤ top)
    (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 3 * (k₁ + k₂ + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m))
    (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ : ℝ} (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg_a + e_a) j -
      (P.Δ (ℓ + 3 * (k₁ + k₂ + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg_b + e_b) j -
      (P.Δ (ℓ + 3 * (k₁ + k₂ + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b)
    (hnowrap : P.Δ ℓ + ckksCompareErr P (k₁ + k₂) ℓ (E_a + E_b) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) (hj : δ ≤ |a j - b j|) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksCompareDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P (k₁ + k₂) (ℓ + 3)) (chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs)
          (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)).getD i.val 0) j -
      ((if b j < a j then 1 else 0 : ℝ) : ℂ)‖ ≤
      ckksCompareErr P (k₁ + k₂) ℓ (E_a + E_b) / P.Δ ℓ + (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) := by
  rw [decode_ckksCompareDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a_a a_b
    msg_a e_a msg_b e_b]
  exact decrypt_ckksCompare_error_le P s_key rlk k₁ k₂ ℓ hrlk
    (encrypt (castPoly s_key) a_a msg_a e_a) (encrypt (castPoly s_key) a_b msg_b e_b)
    (msg_a + e_a) (msg_b + e_b) a b (by rw [phase_encrypt, map_add])
    (by rw [phase_encrypt, map_add]) hab hE_a hE_b hnowrap hk₁ j hj

/-- End-to-end decoding error bound chaining `ckksReluDecryptResidues` to
`CKKS.decrypt_ckksRelu_error_le`. -/
theorem decode_ckksReluDecryptResidues_error_le {m k₁ k₂ ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + 1 + 3 * (k₁ + k₂ + 1) ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1)))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ} (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksReluErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksReluDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P (k₁ + k₂) (ℓ + 1 + 3))
          (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      ((max (x j) 0 : ℝ) : ℂ)‖ ≤
      ckksReluErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) := by
  rw [decode_ckksReluDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a msg e]
  exact decrypt_ckksRelu_error_le P s_key rlk k₁ k₂ ℓ hrlk
    (encrypt (castPoly s_key) a msg e) (msg + e) x (by rw [phase_encrypt, map_add]) hx hE
    hnowrap hk₁ j

/-! ### 3. `@[fun_prop]` Polynomial-Time Certificates -/

private theorem computableInPolyTime_compTopQ {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))}
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable)) :
    ComputableInPolyTime
      (fun x => (keys x).qs.getD (ℓ x + 3 * ((stepLeaves x).length + 1)) 0) enc encNat := by
  have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encIntTable).comp hsteps)
  exact ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 3 * ((stepLeaves x).length + 1))
      enc encNat)

/-- `ckksIterSignResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `stepLeaves`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksIterSignResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksIterSignResidues (d x) (ℓ x) (keys x) (stepLeaves x) (ct x))
      enc encCtResidues := by
  let maxLen x := d x + (encCtResidues (ct x)).length
  let maxBits x := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct x)).length
  have htop : ComputableInPolyTime (fun x => ℓ x + 3 * (stepLeaves x).length) enc encNat := by
    have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list _).comp hsteps)
    realize_ppt
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => 2 * (3 * (maxLen x *
      (2 * maxBits x + 1)) + 1) + (encNat (ℓ x + 3 * (stepLeaves x).length)).length + 2) := by
    have := (⟨hd.polyBounded_length, hkeys.polyBounded_length, hct.polyBounded_length,
      htop.polyBounded_length⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  exact (ComputableInPolyTime.foldlWith_inv (encP := encProd encUnary encCKKSLeveledKeysResidues)
    (encA := encIntTable) (encB := encProd encCtResidues encNat)
    (step := fun (par : ℕ × CKKSLeveledKeysResidues) st leaves =>
      (ckksChebBSGSResidues par.1 1 1 (st.2 - 3) par.2 leaves st.1, st.2 - 3))
    (hd.prod hkeys) hsteps (hct.prod htop)
    ((computableInPolyTime_ckksChebBSGSResidues (by polytime) (.const 1) (.const 1)
      (by realize_ppt) (by polytime) (by polytime) (by polytime)).prod (by realize_ppt))
    (fun x st => ctBounded (maxLen x) (maxBits x) st.1 ∧ st.2 ≤ ℓ x + 3 * (stepLeaves x).length)
    (fun x => ⟨ctBounded_input_le (ct x) (Nat.add_le_add_right (Nat.le_add_right _ _) _), le_rfl⟩)
    (fun x st leaves _ hinv =>
      ⟨ckksChebBSGSResidues_ctBounded (d x) 1 1 (st.2 - 3) (maxLen x) (maxBits x) (keys x)
          leaves st.1 (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        (Nat.sub_le _ _).trans hinv.2⟩)
    hsize (fun _ _ ⟨hb, hl⟩ => by
      have := ctBounded_enc_le hb
      have := length_encNat_mono hl
      rw [encProd_apply, List.length_append, length_delimit]
      omega)).fst'

/-- `ckksCompareResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `stepLeaves`, `compLeaves`, `ct_a`, and `ct_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksCompareResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksCompareResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (ct_a x) (ct_b x))
      enc encCtResidues := by
  have hdiff := computableInPolyTime_ctSubResidues
    (computableInPolyTime_compTopQ hℓ hkeys hsteps) ha hb
  have hsgn := computableInPolyTime_ckksIterSignResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 3) enc encNat) hkeys hsteps hdiff
  exact computableInPolyTime_ckksChebBSGSResidues hd (.const 1) (.const 1) hℓ hkeys hcomp hsgn

/-- `ckksReluResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `stepLeaves`, `compLeaves`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksReluResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksReluResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x) (ct x))
      enc encCtResidues := by
  have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encIntTable).comp hsteps)
  have hdrop := computableInPolyTime_ckksDropLevelsResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => 3 * ((stepLeaves x).length + 1)) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
    hkeys hct
  have hzero : ComputableInPolyTime (fun x => ctZ (d x)) enc encCtResidues := by realize_ppt
  have hind := computableInPolyTime_ckksCompareResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hsteps hcomp
    hct hzero
  have ⟨hq1, hq0, _, _, hb_k, hks, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hℓ
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hb_k hks hrlk hdrop hind

/-- `ckksIterSignDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `stepLeaves`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksIterSignDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {s_key : α → List ℤ}
    {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksIterSignDecryptResidues (d x) (ℓ x) (keys x) (stepLeaves x)
        (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encIntTable).comp hsteps)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksIterSignResidues hd hℓ hkeys hsteps hct

/-- `ckksCompareDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `stepLeaves`, `compLeaves`, `s_key`, `a_a`, `a_b`, `msg_a`, `e_a`, `msg_b`, and `e_b`.
-/
@[fun_prop]
theorem computableInPolyTime_ckksCompareDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {s_key : α → List ℤ} {a_a a_b : α → List ℕ} {msg_a e_a msg_b e_b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (haa : ComputableInPolyTime a_a enc (encList encNat))
    (hab : ComputableInPolyTime a_b enc (encList encNat))
    (hma : ComputableInPolyTime msg_a enc (encList encIntBin))
    (hea : ComputableInPolyTime e_a enc (encList encIntBin))
    (hmb : ComputableInPolyTime msg_b enc (encList encIntBin))
    (heb : ComputableInPolyTime e_b enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksCompareDecryptResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (s_key x) (a_a x) (a_b x) (msg_a x) (e_a x) (msg_b x) (e_b x))
      enc (encList encIntBin) := by
  have hqt := computableInPolyTime_compTopQ hℓ hkeys hsteps
  have hstb := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqt.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hctb := computableInPolyTime_ckksEncryptResidues hd hqt hstb hab hmb heb
  have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encIntTable).comp hsteps)
  exact computableInPolyTime_ckksEncDec
    (f := fun x cta => ckksCompareResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x) cta
      (ckksEncryptResidues (d x) ((keys x).qs.getD (ℓ x + 3 * ((stepLeaves x).length + 1)) 0)
        ((s_key x).map fun c =>
          (c % (((keys x).qs.getD (ℓ x + 3 * ((stepLeaves x).length + 1)) 0) : ℤ)).toNat)
        (a_b x) (msg_b x) (e_b x)))
    hd hℓ (by realize_ppt) hkeys hskey haa hma hea
    fun _ hcta => computableInPolyTime_ckksCompareResidues hd hℓ hkeys hsteps hcomp hcta hctb

/-- `ckksReluDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `stepLeaves`, `compLeaves`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksReluDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksReluDecryptResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encIntTable).comp hsteps)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksReluResidues hd hℓ hkeys hsteps hcomp hct

end Cslib.Crypto.RLWE.CKKS
