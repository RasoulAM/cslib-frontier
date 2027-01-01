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
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Sign, Comparison, and ReLU

Native residue-list realizations, exact semantic equivalences, `CKKS.decode` and error-bound
bridges, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates, and concrete
active, boundary, and input-separation witnesses for the iterative cubic Newton–Schulz sign,
comparison, and ReLU evaluators in `CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`,
reusing `CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean` (background:
[CheonKimKimSong2017, LeeLeeLeeKimNo2021]).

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
* `Cslib.Crypto.RLWE.CKKS.signStepLeafTables_length`,
  `Cslib.Crypto.RLWE.CKKS.ckksDecryptInt_q1_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.phase_q1_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.decode_of_eq_centerLift`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMulRescaleAt`: shared CKKS helper lemmas for
  downstream leveled pipelines.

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

private abbrev ctLenS (d : ℕ) (c : List ℕ × List ℕ) := c.1.length = d ∧ c.2.length = d
private abbrev ctZS (d : ℕ) := (List.replicate d 0, List.replicate d 0)

/-- `signStepLeafTables P k ℓ` has length `k`. -/
theorem signStepLeafTables_length {m : ℕ} (P : LeveledParams m) :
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
    ∀ (steps : List (List (List ℤ))) (ct : List ℕ × List ℕ), ctLenS d ct →
      ctLenS d (ckksIterSignResidues d ℓ K steps ct) ∧
        (steps ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ckksIterSignResidues d ℓ K steps ct = ctZS d)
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
        (by simp [ctLenS, ctResidues, polyResidues])).2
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
  · have hdiff : ctLenS (2 ^ m) (ctSubResidues
        ((leveledKeysResidues P rlk top).qs.getD (ℓ + 3 * ((signStepLeafTables P k (ℓ + 3)).length
          + 1)) 0) (ctResidues ct_a) (ctResidues ct_b)) := by
      simp [ctLenS, ctSubResidues, subResidues, ctResidues, polyResidues]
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
      show (leveledKeysResidues P rlk top).ksLens.getD (ℓ + 1) 0 = P.ksLen (ℓ + 1) from
        List.getD_ofFn_of_lt _ (by omega) 0,
      show (leveledKeysResidues P rlk top).rlks.getD (ℓ + 1) [] = kskResidues (rlk (ℓ + 1)) from
        List.getD_ofFn_of_lt _ (by omega) [],
      show (leveledKeysResidues P rlk top).b = P.b from rfl,
      ckksMulRescaleResidues_eq]

private theorem ckksEncryptResidues_len (d q : ℕ) (s a : List ℕ) (m e : List ℤ) :
    ctLenS d (ckksEncryptResidues d q s a m e) := by
  simp [ckksEncryptResidues, padResidues, ctLenS]

/-- Centered integer CKKS decryption at modulus `1` returns all zeros. -/
theorem ckksDecryptInt_q1_eq_zero (d : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) :
    ckksDecryptIntResidues d 1 s ct = List.replicate d 0 := by
  simp [ckksDecryptIntResidues, subResidues, padResidues, negacyclicMulResidues,
    valMinAbsResidue]

/-- Any ciphertext phase modulo `P.q ℓ = 1` is identically zero. -/
theorem phase_q1_eq_zero {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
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
        ckksDecryptInt_q1_eq_zero]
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
    have hdiff : ctLenS (2 ^ m) (ctSubResidues q_t
        (ckksEncryptResidues (2 ^ m) q_t s_t (polyResidues a_a.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs))
        (ckksEncryptResidues (2 ^ m) q_t s_t (polyResidues a_b.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs))) := by
      simp [ctLenS, ctSubResidues, subResidues, ckksEncryptResidues, padResidues]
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

/-- `CKKS.decode` of a coefficient list matching `centerLiftPoly (ct.phase _)` equals
`CKKS.decrypt`. -/
theorem decode_of_eq_centerLift {m ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) (P.q ℓ)) (xs : List ℤ)
    (h : xs = List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q ℓ) s_key))).coeffs) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) ct := by
  have heq : (Negacyclic.ofCoeffs fun i : Fin (2 ^ m) => xs.getD i.val 0) =
      centerLiftPoly (ct.phase (castPoly (q := P.q ℓ) s_key)) := by
    rw [h]
    ext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [heq]
  exact funext fun j => (decrypt_apply _ _ _ _ j).symm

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
  · exact decode_of_eq_centerLift P s_key _ _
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
  · exact decode_of_eq_centerLift P s_key _ _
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
  · exact decode_of_eq_centerLift P s_key _ _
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

/-- Adjacent-level `ckksMulRescaleResidues` lookup at `(ℓ + 1, ℓ)` is computable in uniform
polynomial time with unary `d` and binary `ℓ`, `keys`, `c₁`, and `c₂`. -/
@[fun_prop]
theorem computableInPolyTime_ckksMulRescaleAt {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {c₁ c₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hc₁ : ComputableInPolyTime c₁ enc encCtResidues)
    (hc₂ : ComputableInPolyTime c₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksMulRescaleResidues (d x) ((keys x).qs.getD (ℓ x + 1) 0)
        ((keys x).qs.getD (ℓ x) 0) (keys x).b ((keys x).ksLens.getD (ℓ x + 1) 0)
        ((keys x).rlks.getD (ℓ x + 1) []) (c₁ x) (c₂ x))
      enc encCtResidues := by
  have hqs : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hq1 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
  have hq0 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hℓ
  have hks := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
  have hrlk := ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) []
    (by polytime : ComputableInPolyTime (fun x => (keys x).rlks) enc
      (encList encKeySwitchKeyResidues))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 (by polytime) hks hrlk hc₁ hc₂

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
  have hzero : ComputableInPolyTime (fun x => ctZS (d x)) enc encCtResidues :=
    (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)).prod
      (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0))
  have hind := computableInPolyTime_ckksCompareResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hsteps hcomp
    hct hzero
  exact computableInPolyTime_ckksMulRescaleAt hd hℓ hkeys hdrop hind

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

/-! ### 4. Concrete Active, Boundary, and Input-Separation Witnesses -/

private def witRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (2 * k + 3) =>
    ([(2 * k + 3 * j.val + 5) % 2 ^ (5 + 4 * k), (3 * k + 5 * j.val + 7) % 2 ^ (5 + 4 * k)],
     [(5 * k + 7 * j.val + 11) % 2 ^ (5 + 4 * k), (7 * k + 11 * j.val + 13) % 2 ^ (5 + 4 * k)])

private def sgnWitKeys : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin 8 => 2 ^ (5 + 4 * k.val)
  deltas := List.replicate 8 16
  b := 2
  ksLens := List.ofFn fun k : Fin 8 => 2 * k.val + 3
  rlks := List.ofFn fun k : Fin 8 => witRlk k.val

private def witSignStep : List (List ℤ) := [[0, -4], [0, 20]]
private def witCompLeaf : List (List ℤ) := [[0, -2], [8, 10]]
private def witCtA : List ℕ × List ℕ := ([12, 5], [27, 3])
private def witCtB : List ℕ × List ℕ := ([7, 9], [20, 14])
private def witKeyS : List ℤ := [-1, 1]
private def witMaskA : List ℕ := [17, 29]
private def witMaskB : List ℕ := [11, 23]
private def witMsgA : List ℤ := [48, -12]
private def witMsgB : List ℤ := [16, 4]
private def witErrA : List ℤ := [1, -1]
private def witErrB : List ℤ := [-1, 2]

private def witCtR (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) : List ℕ × List ℕ :=
  let q := 2 ^ (5 + 4 * lvl)
  ckksEncryptResidues 2 q (witKeyS.map fun c => (c % (q : ℤ)).toNat) aL mL eL

private def sgnWitSKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witKeyS.getD i.val 0

private theorem witStepEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    signStepLeafTables P 1 ℓ = [witSignStep] := by
  simp only [signStepLeafTables, chebBSGSLeafCoeffs, hΔ,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, witSignStep,
    signStepCoeffs, List.ofFn_succ, List.ofFn_zero]
  norm_num

private theorem witCompEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs = witCompLeaf := by
  simp only [chebBSGSLeafCoeffs, hΔ, Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, witCompLeaf, compStepCoeffs,
    List.ofFn_succ, List.ofFn_zero]
  norm_num

private theorem witKeysEq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 2) (hks : ∀ j, P.ksLen j = 2 * j + 3)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = witRlk k) :
    leveledKeysResidues P rlk 7 = sgnWitKeys := by
  simp only [leveledKeysResidues, sgnWitKeys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, List.replicate_succ, List.replicate_zero]

private theorem witOfFn2 {α : Type} (l : List α) (d : α) (hl : l.length = 2) :
    List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val d) = l := by
  match l, hl with
  | [x, y], _ => simp [List.ofFn_succ, List.ofFn_zero]

private theorem witPolyRes2 (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbound : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    polyResidues
        (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => (aL.getD i.val 0 : ZMod (P.q lvl))).coeffs =
      aL := by
  match aL, ha with
  | [x, y], _ =>
    have hx : x < 2 ^ (5 + 4 * lvl) := hbound x List.mem_cons_self
    have hy : y < 2 ^ (5 + 4 * lvl) := hbound y (.tail _ List.mem_cons_self)
    simp [polyResidues, hQ, List.ofFn_succ, List.ofFn_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem witMkCtR_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ)
    (hm : mL.length = 2) (he : eL.length = 2) (ha : aL.length = 2)
    (hbound : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (encrypt (castPoly (q := P.q lvl) sgnWitSKey)
      (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)) = witCtR lvl mL eL aL := by
  have : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
  dsimp only [witCtR]
  rw [← ckksEncryptResidues_eq (fun _ => (P.q_pos lvl).ne'),
    ← intResidues_castPoly (fun _ => P.q_pos lvl),
    witPolyRes2 P hQ lvl aL ha hbound]
  simp only [sgnWitSKey, Negacyclic.coeffs_ofCoeffs, hQ, witOfFn2 _ _ hm, witOfFn2 _ _ he,
    witOfFn2 _ _ (show witKeyS.length = 2 by rfl)]
  rfl

-- Active evaluations on `witCtR` matching `wit_params_exists` (`q ℓ = 2 ^ (5 + 4 * ℓ), Δ ℓ = 16,
-- b = 2, ksLen ℓ = 2 * ℓ + 3`) for `k = 0` and `k = 1` across Sign, Compare, ReLU, and decrypt.
private example :
    witCtR 0 witMsgA witErrA witMaskA = ([17, 29], [3, 7]) ∧
    witCtR 3 witMsgA witErrA witMaskA = ([17, 29], [3, 131047]) ∧
    witCtR 3 witMsgB witErrB witMaskB = ([11, 23], [131053, 131066]) ∧
    witCtR 4 witMsgA witErrA witMaskA = ([17, 29], [3, 2097127]) ∧
    witCtR 6 witMsgA witErrA witMaskA = ([17, 29], [3, 536870887]) ∧
    witCtR 6 witMsgB witErrB witMaskB = ([11, 23], [536870893, 536870906]) ∧
    witCtR 7 witMsgA witErrA witMaskA = ([17, 29], [3, 8589934567]) ∧
    ckksIterSignResidues 2 0 sgnWitKeys [] (witCtR 0 witMsgA witErrA witMaskA) =
      ([17, 29], [3, 7]) ∧
    ckksIterSignResidues 2 0 sgnWitKeys [witSignStep] (witCtR 3 witMsgA witErrA witMaskA) =
      ([5, 29], [8, 29]) ∧
    ckksCompareResidues 2 0 sgnWitKeys [] witCompLeaf (witCtR 3 witMsgA witErrA witMaskA)
      (witCtR 3 witMsgB witErrB witMaskB) = ([19, 31], [4, 3]) ∧
    ckksCompareResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf
      (witCtR 6 witMsgA witErrA witMaskA) (witCtR 6 witMsgB witErrB witMaskB) =
      ([19, 24], [23, 28]) ∧
    ckksReluResidues 2 0 sgnWitKeys [] witCompLeaf (witCtR 4 witMsgA witErrA witMaskA) =
      ([30, 14], [15, 19]) ∧
    ckksReluResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf (witCtR 7 witMsgA witErrA witMaskA) =
      ([13, 27], [23, 26]) ∧
    ckksIterSignDecryptResidues 2 0 sgnWitKeys [] witKeyS witMaskA witMsgA witErrA = [-15, -13] ∧
    ckksIterSignDecryptResidues 2 0 sgnWitKeys [witSignStep] witKeyS witMaskA witMsgA witErrA =
      [10, -11] ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
      witErrA witMsgB witErrB = [-10, 15] ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
      witMsgA witErrA witMsgB witErrB = [2, 1] ∧
    ckksReluDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMsgA witErrA =
      [-5, 3] ∧
    ckksReluDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA witMsgA
      witErrA = [-1, 8] := by
  decide +kernel

-- Boundary witnesses: `d = 0`, `q ℓ = 1` collapse (`top = 7 ≥ 0`), genuine `top = 0 < ℓ = 1`
-- collapse with `P.q ℓ = 1`, and `k = 0` identity decrypt failure when `top < ℓ` linked to
-- `centerLiftPoly`.
private example :
    let q1Keys : CKKSLeveledKeysResidues := { sgnWitKeys with qs := List.replicate 8 1 }
    ckksIterSignResidues 0 0 sgnWitKeys [witSignStep] ([], []) = ([], []) ∧
    ckksIterSignResidues 2 0 q1Keys [witSignStep] witCtA = ([0, 0], [0, 0]) ∧
    ckksCompareResidues 2 0 q1Keys [witSignStep] witCompLeaf witCtA witCtB = ([0, 0], [0, 0]) ∧
    ckksReluResidues 2 0 q1Keys [witSignStep] witCompLeaf witCtA = ([0, 0], [0, 0]) ∧
    ckksIterSignDecryptResidues 2 0 q1Keys [witSignStep] witKeyS witMaskA witMsgA witErrA =
      [0, 0] ∧
    ckksCompareDecryptResidues 2 0 q1Keys [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
      witMsgA witErrA witMsgB witErrB = [0, 0] ∧
    ckksReluDecryptResidues 2 0 q1Keys [witSignStep] witCompLeaf witKeyS witMaskA witMsgA witErrA =
      [0, 0] := by
  decide +kernel

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let ct0 : Ciphertext (2 ^ 1) (P.q 4) := 0
    let ctR : Ciphertext (2 ^ 1) (P.q 5) := 0
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    ckksIterSignResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 1 1)
        (ctResidues ct0) = ctResidues (ckksIterSign P rlk1 1 1 ct0) ∧
    ckksCompareResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 4)
        (chebBSGSLeafCoeffs P 1 1 1 compStepCoeffs) (ctResidues ct0) (ctResidues ct0) =
      ctResidues (ckksCompare P rlk1 0 1 ct0 ct0) ∧
    ckksReluResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 5)
        (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) (ctResidues ctR) =
      ctResidues (ckksRelu P rlk1 0 1 ctR) ∧
    ckksIterSignDecryptResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 1)
        (List.ofFn s0.coeffs) (polyResidues (0 : Negacyclic (ZMod (P.q 1)) (2 ^ 1)).coeffs)
        (List.ofFn m5.coeffs) (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksIterSign P rlk1 0 1
        (encrypt (castPoly s0) 0 m5 0)).phase (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 ct0 ctR s0 m5
  refine ⟨ckksIterSignResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) ct0,
    ckksCompareResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct0 ct0,
    ckksReluResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ctR, ?_⟩
  rw [phase_q1_eq_zero P rfl]
  simp only [ckksIterSignDecryptResidues, signStepLeafTables, List.length_nil, mul_zero, add_zero,
    leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero,
    List.getD_cons_succ, List.getD_nil, centerLiftPoly, Negacyclic.coeffs_ofCoeffs,
    ckksIterSignResidues, List.foldl_nil, ckksEncryptResidues, ckksDecryptIntResidues,
    polyResidues, subResidues, padResidues, negacyclicMulResidues, s0, m5]
  decide +kernel

-- Isolated `≠` separations for `stepLeaves`, `compLeaves`, `rlks`, exact `top - 1` (`take 3/6/7`)
-- on both non-decrypt and decrypt pipelines, and `s_key`, `a_a`, `a_b`, `msg_a`, `msg_b`, `e_a`,
-- `e_b`.
private example :
    let ctS := witCtR 3 witMsgA witErrA witMaskA
    let ctCA := witCtR 6 witMsgA witErrA witMaskA
    let ctCB := witCtR 6 witMsgB witErrB witMaskB
    let ctR := witCtR 7 witMsgA witErrA witMaskA
    ckksIterSignResidues 2 0 sgnWitKeys [[[0, -4], [0, 21]]] ctS ≠
      ckksIterSignResidues 2 0 sgnWitKeys [witSignStep] ctS ∧
    ckksCompareResidues 2 0 sgnWitKeys [witSignStep] [[0, -2], [8, 11]] ctCA ctCB ≠
      ckksCompareResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf ctCA ctCB ∧
    ckksIterSignResidues 2 0
        { sgnWitKeys with rlks := sgnWitKeys.rlks.set 1 [([1, 2], [3, 4])] } [witSignStep] ctS ≠
      ckksIterSignResidues 2 0 sgnWitKeys [witSignStep] ctS ∧
    ckksIterSignResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 3 } [witSignStep] ctS ≠
      ckksIterSignResidues 2 0 sgnWitKeys [witSignStep] ctS ∧
    ckksCompareResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 6 } [witSignStep]
        witCompLeaf ctCA ctCB ≠
      ckksCompareResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf ctCA ctCB ∧
    ckksReluResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 7 } [witSignStep]
        witCompLeaf ctR ≠
      ckksReluResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf ctR ∧
    ckksIterSignDecryptResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 3 } [witSignStep]
        witKeyS witMaskA witMsgA witErrA ≠
      ckksIterSignDecryptResidues 2 0 sgnWitKeys [witSignStep] witKeyS witMaskA witMsgA witErrA ∧
    ckksCompareDecryptResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 6 } [witSignStep]
        witCompLeaf witKeyS witMaskA witMaskB witMsgA witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
        witMsgA witErrA witMsgB witErrB ∧
    ckksReluDecryptResidues 2 0 { sgnWitKeys with qs := sgnWitKeys.qs.take 7 } [witSignStep]
        witCompLeaf witKeyS witMaskA witMsgA witErrA ≠
      ckksReluDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA witMsgA
        witErrA := by
  decide +kernel

private example :
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf [1, 1] witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS [18, 29] witMaskB witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA [12, 23] witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB [49, -12]
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA [17, 4] witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        [2, -1] witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB [0, 2] ≠
      ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB := by
  decide +kernel

-- Genuine `LeveledParams 1` link witnesses tying `*_eq`, `*DecryptResidues_eq`, and
-- `decode_*DecryptResidues_eq_decrypt` at `k = 0` and `k = 1` to the concrete outputs above.
private theorem wit_params_exists :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      (∀ j, P.q j = 2 ^ (5 + 4 * j)) ∧ (∀ j, P.Δ j = 16) ∧ P.b = 2 ∧
      (∀ j, P.ksLen j = 2 * j + 3) ∧ (∀ k, kskResidues (rlk k) = witRlk k) := by
  let P : LeveledParams 1 :=
    ⟨fun ℓ => 2 ^ (5 + 4 * ℓ), fun _ => Nat.pow_pos (by decide),
     fun _ => 16, fun _ => by norm_num,
     fun ℓ => by
       have : (2 : ℝ) ^ (5 + 4 * (ℓ + 1)) = (2 : ℝ) ^ (5 + 4 * ℓ) * 16 := by
         rw [show 5 + 4 * (ℓ + 1) = (5 + 4 * ℓ) + 4 by omega, pow_add]
         norm_num
       have hpos : (2 : ℝ) ^ (5 + 4 * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
       rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
       field_simp,
     2, fun ℓ => 2 * ℓ + 3, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
  let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
    ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => (((witRlk k).getD j.val ([], [])).1.getD i.val 0),
      Negacyclic.ofCoeffs fun i => (((witRlk k).getD j.val ([], [])).2.getD i.val 0)⟩⟩
  refine ⟨P, rlk, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun k => ?_⟩
  simp only [kskResidues, ctResidues, polyResidues, rlk, witRlk, P, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
    ZMod.val_natCast]
  have hmod (n : ℕ) : n % 2 ^ (5 + 4 * k) % 2 ^ (5 + 4 * k) = n % 2 ^ (5 + 4 * k) :=
    Nat.mod_mod _ _
  simp [hmod]

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) sgnWitSKey) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      ctResidues (ckksIterSign P rlk 0 0 (mkCt 0 witMsgA witErrA witMaskA)) = ([17, 29], [3, 7]) ∧
      ctResidues (ckksIterSign P rlk 1 0 (mkCt 3 witMsgA witErrA witMaskA)) = ([5, 29], [8, 29]) ∧
      ctResidues (ckksCompare P rlk 0 0 (mkCt 3 witMsgA witErrA witMaskA)
          (mkCt 3 witMsgB witErrB witMaskB)) = ([19, 31], [4, 3]) ∧
      ctResidues (ckksCompare P rlk 1 0 (mkCt 6 witMsgA witErrA witMaskA)
          (mkCt 6 witMsgB witErrB witMaskB)) = ([19, 24], [23, 28]) ∧
      ctResidues (ckksRelu P rlk 0 0 (mkCt 4 witMsgA witErrA witMaskA)) = ([30, 14], [15, 19]) ∧
      ctResidues (ckksRelu P rlk 1 0 (mkCt 7 witMsgA witErrA witMaskA)) = ([13, 27], [23, 26]) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := wit_params_exists
  have hk := witKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hm := fun lvl mL eL aL hm he ha hb' => witMkCtR_eq_of P hQ lvl mL eL aL hm he ha hb'
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksIterSignResidues_eq (top := 7) P rlk (fun h => absurd rfl h),
      hk, show signStepLeafTables P 0 0 = [] from rfl, hm 0 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksIterSignResidues_eq (top := 7) P rlk (fun _ _ => by omega),
      hk, witStepEq_of P hΔ 0, hm 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksCompareResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, show signStepLeafTables P 0 (0 + 3) = [] from rfl, witCompEq_of P hΔ 0,
      hm 3 _ _ _ rfl rfl rfl (by decide), hm 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksCompareResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, witStepEq_of P hΔ 3, witCompEq_of P hΔ 0, hm 6 _ _ _ rfl rfl rfl (by decide),
      hm 6 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksReluResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, show signStepLeafTables P 0 (0 + 1 + 3) = [] from rfl, witCompEq_of P hΔ 1,
      hm 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksReluResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, witStepEq_of P hΔ 4, witCompEq_of P hΔ 1, hm 7 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) sgnWitSKey) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) sgnWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) sgnWitSKey))).coeffs
      let cS (k : ℕ) := ckksIterSign P rlk k 0 (mkCt (0 + 3 * k) witMsgA witErrA witMaskA)
      (pC (cS 0) = [-15, -13] ∧ dec [-15, -13] = dC (cS 0)) ∧
      (pC (cS 1) = [10, -11] ∧ dec [10, -11] = dC (cS 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := wit_params_exists
  have hk := witKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn sgnWitSKey.coeffs = witKeyS := witOfFn2 witKeyS 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := witOfFn2 l 0 hl
  have hp := fun lvl aL ha hb' => witPolyRes2 P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksIterSignDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 0 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksIterSignDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 0 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, show signStepLeafTables P 0 0 = [] from rfl, hs, hp 0 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksIterSignDecryptResidues 2 0 sgnWitKeys [] witKeyS witMaskA witMsgA witErrA =
        [-15, -13] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksIterSignDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 3 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksIterSignDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 3 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, witStepEq_of P hΔ 0, hs, hp 3 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksIterSignDecryptResidues 2 0 sgnWitKeys [witSignStep] witKeyS witMaskA
        witMsgA witErrA = [10, -11] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) sgnWitSKey) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) sgnWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) sgnWitSKey))).coeffs
      let cC (k : ℕ) := ckksCompare P rlk k 0 (mkCt (0 + 3 * (k + 1)) witMsgA witErrA witMaskA)
        (mkCt (0 + 3 * (k + 1)) witMsgB witErrB witMaskB)
      (pC (cC 0) = [-10, 15] ∧ dec [-10, 15] = dC (cC 0)) ∧
      (pC (cC 1) = [2, 1] ∧ dec [2, 1] = dC (cC 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := wit_params_exists
  have hk := witKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn sgnWitSKey.coeffs = witKeyS := witOfFn2 witKeyS 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := witOfFn2 l 0 hl
  have hp := fun lvl aL ha hb' => witPolyRes2 P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksCompareDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 3 witMaskA) (aN 3 witMaskB) (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    have h := decode_ckksCompareDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 3 witMaskA) (aN 3 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    rw [hk, show signStepLeafTables P 0 (0 + 3) = [] from rfl, witCompEq_of P hΔ 0, hs,
      hp 3 _ rfl (by decide), hp 3 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl, hz witMsgB rfl, hz witErrB rfl] at e h
    have r : ckksCompareDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMaskB
        witMsgA witErrA witMsgB witErrB = [-10, 15] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksCompareDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 6 witMaskA) (aN 6 witMaskB) (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    have h := decode_ckksCompareDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 6 witMaskA) (aN 6 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    rw [hk, witStepEq_of P hΔ 3, witCompEq_of P hΔ 0, hs, hp 6 _ rfl (by decide),
      hp 6 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl, hz witMsgB rfl, hz witErrB rfl] at e h
    have r : ckksCompareDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA
        witMaskB witMsgA witErrA witMsgB witErrB = [2, 1] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) sgnWitSKey) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) sgnWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) sgnWitSKey))).coeffs
      let cR (k : ℕ) := ckksRelu P rlk k 0 (mkCt (0 + 1 + 3 * (k + 1)) witMsgA witErrA witMaskA)
      (pC (cR 0) = [-5, 3] ∧ dec [-5, 3] = dC (cR 0)) ∧
      (pC (cR 1) = [-1, 8] ∧ dec [-1, 8] = dC (cR 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := wit_params_exists
  have hk := witKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn sgnWitSKey.coeffs = witKeyS := witOfFn2 witKeyS 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := witOfFn2 l 0 hl
  have hp := fun lvl aL ha hb' => witPolyRes2 P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksReluDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 4 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksReluDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 4 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, show signStepLeafTables P 0 (0 + 1 + 3) = [] from rfl, witCompEq_of P hΔ 1, hs,
      hp 4 _ rfl (by decide), hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksReluDecryptResidues 2 0 sgnWitKeys [] witCompLeaf witKeyS witMaskA witMsgA
        witErrA = [-5, 3] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksReluDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      sgnWitSKey (aN 7 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksReluDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) sgnWitSKey (aN 7 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, witStepEq_of P hΔ 4, witCompEq_of P hΔ 1, hs, hp 7 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksReluDecryptResidues 2 0 sgnWitKeys [witSignStep] witCompLeaf witKeyS witMaskA
        witMsgA witErrA = [-1, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

end Cslib.Crypto.RLWE.CKKS
