/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapFFT
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaiseNative

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for CKKS FFT `SlotToCoeff` and `CoeffToSlot`

Full-input native residue-list realizations, exact semantic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the radix-2 butterfly FFT stages of CKKS
bootstrapping in `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapFFT.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` (`ctMonomialMulResidues`,
`ctAddResidues`), `CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`
(`ckksSparseDiagLinearResidues`), and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaiseNative.lean` (`conjugateResidues`):

1. **Stage diagonal offset enumeration** (`fftStageOffsetsResidues`): computes the cyclic-diagonal
   offsets `{0, step, d / 2 - step}` with `step = d >>> (s + 2)` in binary `encNat`, returning `[]`
   when `step = 0` and deduplicating `[0, step]` when `d / 2 - step = step` (stage `s = 0`).
2. **Stage-list sparse FFT evaluation** (`fftStageEvalResidues`): folds
   `ckksSparseDiagLinearResidues` over `stages` and fails closed to `([], [])` when `stages ≠ []`
   and `q = 0`, matching `CKKS.fftStageEval` whenever `stages ≠ [] → q ≠ 0` (holding
   unconditionally for `stages = []`, including `q = 0`).
3. **Homomorphic `SlotToCoeff` FFT** (`slotToCoeffFFTResidues`): evaluates the reversed `d.size - 2`
   stages on `ctLo` and `ctHi`, multiplies the upper branch by `negacyclicMonomial (d / 2)` via
   `ctMonomialMulResidues d q (d / 2)`, and adds modulo `q`, matching `CKKS.slotToCoeffFFT` for
   every `q ≠ 0`.
4. **Homomorphic `CoeffToSlot` FFT (one half)** (`coeffToSlotHalfFFTResidues`): evaluates the
   forward `d.size - 2` stages, multiplies by `-negacyclicMonomial (d / 2)` via
   `ctMonomialMulResidues d q (d / 2 + d)` when `hi = true`, and adds `conjugateResidues` modulo
   `q`, matching `CKKS.coeffToSlotHalfFFT` for every `q ≠ 0`.
5. **Uniform polynomial-time certificates and boundary examples**: `@[fun_prop]`
   `ComputableInPolyTime` witnesses with unary `d` only (and binary `d, s` on
   `fftStageOffsetsResidues`), keeping `q, b, ℓ`, `stages`, keys, diagonals, and ciphertexts in
   binary encodings, plus closed active and boundary `private example` checks (no asymptotic runtime
   claim is proved).

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
certificates for `CKKS.fftStageDiags`, `CKKS.fftStageEval`, `CKKS.slotToCoeffFFT`, and
`CKKS.coeffToSlotHalfFFT`. Post-stage rescaling, BSGS hoisting, polynomial `EvalMod`, probabilistic
noise sampling, error bounds, and security claims live in separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.encFFTStageDiags`: reducible binary encoding abbreviation for
  stage-indexed signed diagonal polynomial tables (`List (List (List ℤ))`).
* `Cslib.Crypto.RLWE.CKKS.fftStageOffsetsResidues`: native cyclic-diagonal offset list
  enumerating `fftStageDiags`.
* `Cslib.Crypto.RLWE.CKKS.fftStageEvalResidues`: native fold of `ckksSparseDiagLinearResidues`
  over butterfly stages.
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFTResidues`: native residue-list realization of
  `CKKS.slotToCoeffFFT`.
* `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFTResidues`: native residue-list realization of
  `CKKS.coeffToSlotHalfFFT`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.fftStageOffsetsResidues_spec`: duplicate-free exact enumeration of
  `fftStageDiags m s` for every `m` and `s : Fin (m - 1)`.
* `Cslib.Crypto.RLWE.CKKS.fftStageEvalResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFTResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFTResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFTResidues_zero_Q0`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFTResidues_zero_Q0`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFT_zero_Q0`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFT_zero_Q0`: exact semantic agreement and `q = 0`
  collapse lemmas on canonical residue projections (with `stages ≠ [] → q ≠ 0` on
  `fftStageEvalResidues_eq` and `q ≠ 0` on `slotToCoeffFFTResidues_eq` and
  `coeffToSlotHalfFFTResidues_eq`).
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_fftStageOffsetsResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_fftStageEvalResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_slotToCoeffFFTResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_coeffToSlotHalfFFTResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates.

## References

Background references only.

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping for
  Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], Advances in Cryptology – EUROCRYPT 2021,
  Part I, Lecture Notes in Computer Science, vol. 12696, pp. 587–617, Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965], Mathematics of Computation 19(90), pp. 297–301, 1965.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Butterfly FFT Operations -/

/-- Reducible binary encoding for stage-indexed signed diagonal polynomial tables
(`List (List (List ℤ))`). -/
abbrev encFFTStageDiags : List (List (List ℤ)) ↪ List Bool :=
  encList (encList (encList encIntBin))

/-- Native cyclic-diagonal offset list `[0, step, d / 2 - step]` with `step = d >>> (s + 2)`,
returning `[]` when `step = 0` and deduplicating `[0, step]` when `d / 2 - step = step`. -/
@[expose] def fftStageOffsetsResidues (d s : ℕ) : List ℕ :=
  let h := d / 2
  let step := d >>> (s + 2)
  if step = 0 then []
  else if h - step = step then [0, step]
  else [0, step, h - step]

/-- Native sparse butterfly stage fold matching `CKKS.fftStageEval`, failing closed to `([], [])`
when `stages` is nonempty and `q = 0`. -/
@[expose] def fftStageEvalResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (stages : List ℕ)
    (diagPts : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if stages.isEmpty then ct
  else if q = 0 then ([], [])
  else stages.foldl
    (fun acc s => ckksSparseDiagLinearResidues d q b ℓ (fftStageOffsetsResidues d s)
      rotPows (diagPts.getD s []) acc) ct

/-- Native residue-list realization of `CKKS.slotToCoeffFFT` over `d.size - 2` reversed stages and
rotate-and-negate multiplication by `negacyclicMonomial (d / 2)`. -/
@[expose] def slotToCoeffFFTResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagPts : List (List (List ℤ)))
    (ctLo ctHi : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let stages := (List.range (d.size - 2)).reverse
  ctAddResidues q
    (fftStageEvalResidues d q b ℓ rotPows stages diagPts ctLo)
    (ctMonomialMulResidues d q (d / 2)
      (fftStageEvalResidues d q b ℓ rotPows stages diagPts ctHi))

/-- Native residue-list realization of `CKKS.coeffToSlotHalfFFT` over `d.size - 2` forward stages,
multiplying by `-negacyclicMonomial (d / 2)` via `ctMonomialMulResidues d q (d / 2 + d)` when
`hi = true` and adding `conjugateResidues`. -/
@[expose] def coeffToSlotHalfFFTResidues (hi : Bool) (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagPts : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let stages := List.range (d.size - 2)
  let u0 := fftStageEvalResidues d q b ℓ rotPows stages diagPts ct
  let u := if hi then ctMonomialMulResidues d q (d / 2 + d) u0 else u0
  ctAddResidues q u (conjugateResidues d q b ℓ ck u)

/-! ### 2. Exact Semantic Equivalences -/

/-- `fftStageOffsetsResidues (2 ^ m) s.val` is duplicate-free and enumerates `fftStageDiags m s`
exactly for every `m : ℕ` and `s : Fin (m - 1)`. -/
theorem fftStageOffsetsResidues_spec {m : ℕ} (s : Fin (m - 1)) :
    (fftStageOffsetsResidues (2 ^ m) s.val).Nodup ∧
      ∀ k, k ∈ fftStageOffsetsResidues (2 ^ m) s.val ↔
        ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ fftStageDiags m s := by
  have hs := s.isLt
  have hh : 0 < 2 ^ m / 2 := halfDim_pos (by omega)
  have hstep_eq : 2 ^ m >>> (s.val + 2) = 2 ^ (m - 2 - s.val) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) two_pos]
    congr 1
    omega
  have hstep_pos : 0 < 2 ^ (m - 2 - s.val) := pow_pos two_pos _
  have hstep_lt : 2 ^ (m - 2 - s.val) < 2 ^ m / 2 :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_right one_lt_two (show m - 2 - s.val < m - 1 by omega))
      (Nat.div_eq_of_eq_mul_right two_pos (by
        rw [← pow_succ', show m - 1 + 1 = m by omega])).symm
  have hsub_pos : 0 < 2 ^ m / 2 - 2 ^ (m - 2 - s.val) := Nat.sub_pos_of_lt hstep_lt
  have hsub_lt : 2 ^ m / 2 - 2 ^ (m - 2 - s.val) < 2 ^ m / 2 := Nat.sub_lt hh hstep_pos
  have hmem_diags (k : ℕ) : (∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ fftStageDiags m s) ↔
      k = 0 ∨ k = 2 ^ (m - 2 - s.val) ∨ k = 2 ^ m / 2 - 2 ^ (m - 2 - s.val) := by
    simp only [fftStageDiags, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro (rfl | rfl | rfl)
      · exact ⟨hh, Or.inl rfl⟩
      · exact ⟨hstep_lt, Or.inr (Or.inl rfl)⟩
      · exact ⟨hsub_lt, Or.inr (Or.inr rfl)⟩
  dsimp only [fftStageOffsetsResidues]
  rw [hstep_eq, ite_eq_right hstep_pos.ne']
  by_cases heq : 2 ^ m / 2 - 2 ^ (m - 2 - s.val) = 2 ^ (m - 2 - s.val)
  · rw [ite_eq_left heq]
    refine ⟨by simp [hstep_pos.ne], fun k => ?_⟩
    rw [hmem_diags, heq]
    simp
  · rw [ite_eq_right heq]
    refine ⟨by simp [hstep_pos.ne, hsub_pos.ne, Ne.symm heq], fun k => ?_⟩
    rw [hmem_diags]
    simp

private theorem fftStageFold_eq {m q ℓ : ℕ} (hq : q ≠ 0) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    ∀ (stages : List (Fin (m - 1))) (ct : Ciphertext (2 ^ m) q),
      (stages.map Fin.val).foldl
          (fun acc s => ckksSparseDiagLinearResidues (2 ^ m) q b ℓ
            (fftStageOffsetsResidues (2 ^ m) s)
            (List.ofFn fun j => kskResidues (rotPow j))
            ((List.ofFn fun s' => List.ofFn fun j => List.ofFn (diagPt s' j).coeffs).getD s [])
            acc)
          (ctResidues ct) =
        ctResidues (fftStageEval b rotPow stages diagPt ct)
  | [], _ => rfl
  | s :: rest, ct => by
    have ⟨hnd, hmem⟩ := fftStageOffsetsResidues_spec s
    have hdiag : (List.ofFn fun s' => List.ofFn fun j => List.ofFn (diagPt s' j).coeffs).getD
        s.val [] = List.ofFn fun j => List.ofFn (diagPt s j).coeffs := by
      simp [List.getD_eq_getElem?_getD, s.isLt]
    have hstep := ckksSparseDiagLinearResidues_eq b (fftStageDiags m s) (fun _ => hq)
      (fftStageOffsetsResidues (2 ^ m) s.val) (fun _ => hnd) (fun _ => hmem) rotPow (diagPt s) ct
    simp only [List.map_cons, List.foldl_cons, hdiag, hstep, fftStageEval,
      materializeCiphertext_eq]
    simpa only [fftStageEval, materializeCiphertext_eq] using
      fftStageFold_eq hq b rotPow diagPt rest (sparseDiagLinear b (fftStageDiags m s) rotPow
        (diagPt s) ct)

/-- `fftStageEvalResidues` computes `ctResidues (CKKS.fftStageEval b rotPow stages diagPt ct)`
whenever `stages ≠ [] → q ≠ 0` (holding unconditionally when `stages = []`, including `q = 0`). -/
theorem fftStageEvalResidues_eq {m q ℓ : ℕ} (stages : List (Fin (m - 1)))
    (hq : stages ≠ [] → q ≠ 0) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    fftStageEvalResidues (2 ^ m) q b ℓ
        (List.ofFn fun j => kskResidues (rotPow j))
        (stages.map Fin.val)
        (List.ofFn fun s => List.ofFn fun j => List.ofFn (diagPt s j).coeffs)
        (ctResidues ct) =
      ctResidues (fftStageEval b rotPow stages diagPt ct) := by
  cases stages with
  | nil => simp [fftStageEvalResidues, fftStageEval]
  | cons s rest =>
    have hq' : q ≠ 0 := hq (List.cons_ne_nil _ _)
    rw [fftStageEvalResidues, ite_eq_right (by simp), ite_eq_right hq']
    exact fftStageFold_eq hq' b rotPow diagPt (s :: rest) ct

/-- `slotToCoeffFFTResidues` computes `ctResidues (CKKS.slotToCoeffFFT b rotPow diagPt ctLo ctHi)`
for every nonzero modulus `q ≠ 0` and every `m : ℕ`. -/
theorem slotToCoeffFFTResidues_eq {m q ℓ : ℕ} (hq : q ≠ 0) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    slotToCoeffFFTResidues (2 ^ m) q b ℓ
        (List.ofFn fun j => kskResidues (rotPow j))
        (List.ofFn fun s => List.ofFn fun j => List.ofFn (diagPt s j).coeffs)
        (ctResidues ctLo) (ctResidues ctHi) =
      ctResidues (slotToCoeffFFT b rotPow diagPt ctLo ctHi) := by
  have : NeZero q := ⟨hq⟩
  have hst : (List.range ((2 ^ m).size - 2)).reverse =
      (List.finRange (m - 1)).reverse.map Fin.val := by
    rw [Nat.size_pow, show m + 1 - 2 = m - 1 by omega, List.map_reverse,
      List.map_coe_finRange_eq_range]
  rw [slotToCoeffFFTResidues, slotToCoeffFFT, materializeCiphertext_eq]
  dsimp only
  rw [hst,
    fftStageEvalResidues_eq _ (fun _ => hq) b rotPow diagPt ctLo,
    fftStageEvalResidues_eq _ (fun _ => hq) b rotPow diagPt ctHi,
    ctMonomialMulResidues_eq, ctAddResidues_eq]

/-- `coeffToSlotHalfFFTResidues` computes
`ctResidues (CKKS.coeffToSlotHalfFFT hi b rotPow ck diagPt ct)` for every nonzero modulus `q ≠ 0`,
every `m : ℕ`, and both halves `hi : Bool`. -/
theorem coeffToSlotHalfFFTResidues_eq {m q ℓ : ℕ} (hq : q ≠ 0) (hi : Bool) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (ck : KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    coeffToSlotHalfFFTResidues hi (2 ^ m) q b ℓ
        (List.ofFn fun j => kskResidues (rotPow j))
        (kskResidues ck)
        (List.ofFn fun s => List.ofFn fun j => List.ofFn (diagPt s j).coeffs)
        (ctResidues ct) =
      ctResidues (coeffToSlotHalfFFT hi b rotPow ck diagPt ct) := by
  have : NeZero q := ⟨hq⟩
  rw [coeffToSlotHalfFFTResidues, coeffToSlotHalfFFT, materializeCiphertext_eq]
  dsimp only
  rw [Nat.size_pow, show m + 1 - 2 = m - 1 by omega, ← List.map_coe_finRange_eq_range,
    fftStageEvalResidues_eq _ (fun _ => hq) b rotPow diagPt ct]
  cases hi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [conjugateResidues_eq (pow_ne_zero m two_ne_zero) hq b ck, ctAddResidues_eq]
  · simp only [↓reduceIte, materializeCiphertext_eq, ctMonomialMulResidues_eq,
      negacyclicMonomial_add_d]
    rw [conjugateResidues_eq (pow_ne_zero m two_ne_zero) hq b ck, ctAddResidues_eq]

private theorem conjugateResidues_zero_Q0 (d b ℓ : ℕ) (ck : List (List ℕ × List ℕ))
    (u : List ℕ × List ℕ) (hu1 : ∀ x ∈ u.1, x = 0) (hu2 : ∀ x ∈ u.2, x = 0) :
    (∀ x ∈ (conjugateResidues d 0 b ℓ ck u).1, x = 0) ∧
    (∀ x ∈ (conjugateResidues d 0 b ℓ ck u).2, x = 0) := by
  set k' := if d = 0 then 0 else (2 * d - 1) % (2 * d)
  have hdec : ∀ p ∈ polyDecompResidues d 0 b (min ck.length ℓ)
      (galoisAutomorphResidues d 0 k' u.1), ∀ x ∈ p, x = 0 := fun p hp x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hgi := congrArg (fun xs : List ℕ => xs[i]?.getD 0)
      (padResidues_eq_replicate_zero (i + 1) 0 (galoisAutomorphResidues d 0 k' u.1)
        (galoisAutomorphResidues_zero d 0 k' u.1 hu1))
    rw [show (padResidues (i + 1) 0 (galoisAutomorphResidues d 0 k' u.1))[i]?.getD 0 =
        (galoisAutomorphResidues d 0 k' u.1)[i]?.getD 0 % 0 from by simp [padResidues],
      List.getElem?_replicate] at hgi
    simp only [Nat.lt_succ_self, ↓reduceIte, Option.getD_some, Nat.mod_zero] at hgi
    simp [List.getD_eq_getElem?_getD, hgi]
  have hinner (r : List (List ℕ)) : negacyclicInnerResidues d 0
      (polyDecompResidues d 0 b (min ck.length ℓ) (galoisAutomorphResidues d 0 k' u.1)) r =
      List.replicate d 0 :=
    negacyclicInnerResidues_zero_left d 0 _ r hdec
  have hsub : ∀ {a c : List ℕ}, (∀ y ∈ a, y = 0) → (∀ y ∈ c, y = 0) →
      ∀ y ∈ subResidues 0 a c, y = 0 := fun ha hc y hy => by
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.mp hy
    simp [ha v (List.of_mem_zip hvw).1, hc w (List.of_mem_zip hvw).2]
  refine ⟨?_, ?_⟩
  · change ∀ y ∈ subResidues 0 (List.replicate d 0) (negacyclicInnerResidues d 0 _ _), y = 0
    rw [hinner]
    exact hsub (fun _ hy => List.eq_of_mem_replicate hy) (fun _ hy => List.eq_of_mem_replicate hy)
  · change ∀ y ∈ subResidues 0 (padResidues d 0 (galoisAutomorphResidues d 0 k' u.2))
      (negacyclicInnerResidues d 0 _ _), y = 0
    rw [padResidues_eq_replicate_zero d 0 _ (galoisAutomorphResidues_zero d 0 k' u.2 hu2), hinner]
    exact hsub (fun _ hy => List.eq_of_mem_replicate hy) (fun _ hy => List.eq_of_mem_replicate hy)

private theorem fftStageEvalResidues_zero_Q0 (d b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (st : List ℕ) (ds : List (List (List ℤ)))
    (u : List ℕ × List ℕ) (h1 : ∀ x ∈ u.1, x = 0) (h2 : ∀ x ∈ u.2, x = 0) :
    (∀ x ∈ (fftStageEvalResidues d 0 b ℓ rotPows st ds u).1, x = 0) ∧
    (∀ x ∈ (fftStageEvalResidues d 0 b ℓ rotPows st ds u).2, x = 0) := by
  by_cases hst : st.isEmpty = true
  · simpa [fftStageEvalResidues, hst] using ⟨h1, h2⟩
  · simp [fftStageEvalResidues, hst]

private theorem ctAddResidues_zero_Q0 (u v : List ℕ × List ℕ)
    (hu : (∀ x ∈ u.1, x = 0) ∧ (∀ x ∈ u.2, x = 0))
    (hv : (∀ x ∈ v.1, x = 0) ∧ (∀ x ∈ v.2, x = 0)) :
    (∀ x ∈ (ctAddResidues 0 u v).1, x = 0) ∧ (∀ x ∈ (ctAddResidues 0 u v).2, x = 0) := by
  constructor <;> intro x hx <;> obtain ⟨⟨a, c⟩, hm, rfl⟩ := List.mem_map.mp hx
  · simp [hu.1 a (List.of_mem_zip hm).1, hv.1 c (List.of_mem_zip hm).2]
  · simp [hu.2 a (List.of_mem_zip hm).1, hv.2 c (List.of_mem_zip hm).2]

private theorem ctMonomialMulResidues_zero_Q0 (d e : ℕ) (u : List ℕ × List ℕ)
    (hu : (∀ x ∈ u.1, x = 0) ∧ (∀ x ∈ u.2, x = 0)) :
    (∀ x ∈ (ctMonomialMulResidues d 0 e u).1, x = 0) ∧
    (∀ x ∈ (ctMonomialMulResidues d 0 e u).2, x = 0) := by
  have hget : ∀ {l : List ℕ}, (∀ x ∈ l, x = 0) → ∀ i : ℕ, l.getD i 0 = 0 := fun {l} hl i => by
    simpa [padResidues] using congrArg (fun xs : List ℕ => xs[i]?.getD 0)
      (padResidues_eq_replicate_zero (i + 1) 0 l hl)
  constructor <;> intro x hx <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx <;>
    simp only [hget hu.1, hget hu.2, Nat.mod_zero] <;> simp

/-- At `Q = 0`, `coeffToSlotHalfFFTResidues` preserves the all-zero entry invariant on both
components. -/
theorem coeffToSlotHalfFFTResidues_zero_Q0 (hi : Bool) (d b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagC2S : List (List (List ℤ))) (ct : List ℕ × List ℕ)
    (h1 : ∀ x ∈ ct.1, x = 0) (h2 : ∀ x ∈ ct.2, x = 0) :
    (∀ x ∈ (coeffToSlotHalfFFTResidues hi d 0 b ℓ rotPows ck diagC2S ct).1, x = 0) ∧
    (∀ x ∈ (coeffToSlotHalfFFTResidues hi d 0 b ℓ rotPows ck diagC2S ct).2, x = 0) := by
  have hu0 := fftStageEvalResidues_zero_Q0 d b ℓ rotPows (List.range (d.size - 2)) diagC2S ct h1 h2
  cases hi
  · exact ctAddResidues_zero_Q0 _ _ hu0 (conjugateResidues_zero_Q0 d b ℓ ck _ hu0.1 hu0.2)
  · have hm := ctMonomialMulResidues_zero_Q0 d (d / 2 + d) _ hu0
    exact ctAddResidues_zero_Q0 _ _ hm (conjugateResidues_zero_Q0 d b ℓ ck _ hm.1 hm.2)

/-- At `Q = 0`, `slotToCoeffFFTResidues` preserves the all-zero entry invariant on both
components. -/
theorem slotToCoeffFFTResidues_zero_Q0 (d b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagS2C : List (List (List ℤ)))
    (ctLo ctHi : List ℕ × List ℕ)
    (hlo : (∀ x ∈ ctLo.1, x = 0) ∧ (∀ x ∈ ctLo.2, x = 0))
    (hhi : (∀ x ∈ ctHi.1, x = 0) ∧ (∀ x ∈ ctHi.2, x = 0)) :
    (∀ x ∈ (slotToCoeffFFTResidues d 0 b ℓ rotPows diagS2C ctLo ctHi).1, x = 0) ∧
    (∀ x ∈ (slotToCoeffFFTResidues d 0 b ℓ rotPows diagS2C ctLo ctHi).2, x = 0) := by
  have h1 := fftStageEvalResidues_zero_Q0 d b ℓ rotPows (List.range (d.size - 2)).reverse
    diagS2C ctLo hlo.1 hlo.2
  have h2 := fftStageEvalResidues_zero_Q0 d b ℓ rotPows (List.range (d.size - 2)).reverse
    diagS2C ctHi hhi.1 hhi.2
  exact ctAddResidues_zero_Q0 _ _ h1 (ctMonomialMulResidues_zero_Q0 d (d / 2) _ h2)

private theorem fftStageEval_zero_Q0 {m ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) 0 ℓ)
    (st : List (Fin (m - 1))) (ds : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    fftStageEval b rotPow st ds (0 : Ciphertext (2 ^ m) 0) = 0 := by
  induction st with
  | nil => rfl
  | cons s tl ih =>
    rw [fftStageEval, List.foldl_cons, show sparseDiagLinear b (fftStageDiags m s) rotPow (ds s)
        (0 : Ciphertext (2 ^ m) 0) = 0 from by
      ext i <;> simp [sparseDiagLinear_mask, sparseDiagLinear_body,
        automorphKeySwitch_zero_mask _ _ _ _ (0 : Ciphertext (2 ^ m) 0) rfl,
        Ciphertext.mapAut, Ciphertext.mulConst], materializeCiphertext_eq]
    exact ih

private theorem mulConst_zero_Q0 {m : ℕ} (p : Negacyclic (ZMod 0) (2 ^ m)) :
    Ciphertext.mulConst p (0 : Ciphertext (2 ^ m) 0) = 0 := by
  ext r <;> simp [Ciphertext.mulConst]

private theorem add_zero_Q0 {m : ℕ} :
    (0 : Ciphertext (2 ^ m) 0) + 0 = 0 := by
  ext r <;> simp

/-- At `Q = 0`, `coeffToSlotHalfFFT` fixes `0`. -/
theorem coeffToSlotHalfFFT_zero_Q0 {m ℓ : ℕ} (hi : Bool) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) 0 ℓ) (ck : KeySwitchKey (2 ^ m) 0 ℓ)
    (diagC2S : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    coeffToSlotHalfFFT hi b rotPow ck diagC2S (0 : Ciphertext (2 ^ m) 0) = 0 := by
  have hck : conjugate (pow_ne_zero m two_ne_zero) b ℓ ck (0 : Ciphertext (2 ^ m) 0) = 0 := by
    rw [conjugate, automorphKeySwitch_zero_mask _ _ _ _ _ rfl]
    ext r <;> simp [Ciphertext.mapAut]
  cases hi <;> simp [coeffToSlotHalfFFT, fftStageEval_zero_Q0, mulConst_zero_Q0, hck, add_zero_Q0,
    materializeCiphertext_eq]

/-- At `Q = 0`, `slotToCoeffFFT` maps `(0, 0)` to `0`. -/
theorem slotToCoeffFFT_zero_Q0 {m ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) 0 ℓ)
    (diagS2C : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    slotToCoeffFFT b rotPow diagS2C (0 : Ciphertext (2 ^ m) 0) 0 = 0 := by
  simp [slotToCoeffFFT, fftStageEval_zero_Q0, mulConst_zero_Q0, add_zero_Q0,
    materializeCiphertext_eq]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `fftStageOffsetsResidues` is computable in uniform polynomial time with binary `d` and `s`
(`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_fftStageOffsetsResidues {α : Type} {enc : α ↪ List Bool}
    {d s : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun x => fftStageOffsetsResidues (d x) (s x))
      enc (encList encNat) := by
  have hh : ComputableInPolyTime (fun x => d x / 2) enc encNat := by
    have h1 := ComputableInPolyTime.binary_shiftRight' hd (ComputableInPolyTime.const 1)
    exact h1.of_enc_eq fun x => by simp [Nat.shiftRight_eq_div_pow]
  have hstep : ComputableInPolyTime (fun x => d x >>> (s x + 2)) enc encNat :=
    ComputableInPolyTime.binary_shiftRight' hd (by realize_ppt)
  have hdiff : ComputableInPolyTime (fun x => d x / 2 - d x >>> (s x + 2)) enc encNat := by
    realize_ppt
  have hzero : ComputableInPolyTime (fun _ : α => ([] : List ℕ)) enc (encList encNat) :=
    ComputableInPolyTime.const []
  have hpair : ComputableInPolyTime (fun x => [0, d x >>> (s x + 2)]) enc (encList encNat) := by
    realize_ppt
  have htriple : ComputableInPolyTime
      (fun x => [0, d x >>> (s x + 2), d x / 2 - d x >>> (s x + 2)]) enc (encList encNat) := by
    realize_ppt
  have hinner := ComputableInPolyTime.ite
    (by realize_ppt :
      ComputableInPolyTime (fun x => decide (d x / 2 - d x >>> (s x + 2) = d x >>> (s x + 2)))
        enc encBool)
    hpair htriple
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (d x >>> (s x + 2) = 0)) enc encBool)
    hzero hinner).of_enc_eq fun x => ?_
  by_cases h0 : d x >>> (s x + 2) = 0 <;>
    by_cases h1 : d x / 2 - d x >>> (s x + 2) = d x >>> (s x + 2) <;>
    simp [fftStageOffsetsResidues, h0, h1]

private theorem sparseDiag_bounds {d q b ℓ : ℕ} (hq : q ≠ 0) (offsets : List ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagPts : List (List (List ℤ)))
    (acc : List ℕ × List ℕ) (s : ℕ) :
    let out := ckksSparseDiagLinearResidues d q b ℓ offsets rotPows (diagPts.getD s []) acc
    out.1.length = d ∧ out.2.length = d ∧ ∀ v ∈ out.1 ++ out.2, v < q := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  refine ⟨by simp [ckksSparseDiagLinearResidues], by simp [ckksSparseDiagLinearResidues], ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv1 | hv2
  · exact (List.mem_map.mp hv1).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ hpos
  · exact (List.mem_map.mp hv2).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ hpos

/-- `fftStageEvalResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `stages`, rotation keys, signed diagonal polynomials, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_fftStageEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {stages : α → List ℕ} {diagPts : α → List (List (List ℤ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hstages : ComputableInPolyTime stages enc (encList encNat))
    (hdiag : ComputableInPolyTime diagPts enc encFFTStageDiags)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => fftStageEvalResidues (d x) (q x) (b x) (ℓ x) (rotPows x) (stages x)
        (diagPts x) (ct x))
      enc encCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  let L (x : α) := max (d x) (encCtResidues (ct x)).length
  let C (x : α) := max (encNat (qp x)).length (encCtResidues (ct x)).length
  let par (x : α) := ((d x, qp x), ((b x, ℓ x), (rotPows x, diagPts x)))
  let encZ := encProd (encProd (encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat)
      (encProd (encList encKeySwitchKeyResidues) encFFTStageDiags))) encCtResidues) encNat
  let step (p : (ℕ × ℕ) × (ℕ × ℕ) × List (List (List ℕ × List ℕ)) × List (List (List ℤ)))
      (acc : List ℕ × List ℕ) (s : ℕ) := ckksSparseDiagLinearResidues p.1.1 p.1.2 p.2.1.1 p.2.1.2
    (fftStageOffsetsResidues p.1.1 s) p.2.2.1 (p.2.2.2.getD s []) acc
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hstep_ppt : ComputableInPolyTime (fun z => step z.1.1 z.1.2 z.2) encZ encCtResidues := by
    have hoff := computableInPolyTime_fftStageOffsetsResidues
      (ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun z => z.1.1.1.1) encZ encUnary)) (ComputableInPolyTime.snd _ encNat)
    have hdp := ComputableInPolyTime.listGetD_binary (encA := encList (encList encIntBin)) []
      (by polytime : ComputableInPolyTime (fun z => z.1.1.2.2.2) encZ _)
      (ComputableInPolyTime.snd _ encNat)
    exact computableInPolyTime_ckksSparseDiagLinearResidues
      (by polytime) (by polytime) (by polytime) (by polytime) hoff (by polytime) hdp (by polytime)
  have hfold := ComputableInPolyTime.foldlWith_inv (par := par) (list := stages) (init := ct)
    (step := step) ((hd.prod hqp).prod ((hb.prod hℓ).prod (hrot.prod hdiag))) hstages hct hstep_ppt
    (fun x acc => acc.1.length ≤ L x ∧ acc.2.length ≤ L x ∧
      ∀ v ∈ acc.1 ++ acc.2, (encNat v).length ≤ C x)
    (fun x => by
      have h1 : (encList encNat (ct x).1).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      have h2 : (encList encNat (ct x).2).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      exact ⟨((length_le_length_encList encNat _).trans h1).trans (le_max_right _ _),
        ((length_le_length_encList encNat _).trans h2).trans (le_max_right _ _), fun _ hv =>
          (List.mem_append.mp hv).elim (fun h => (length_le_encList_of_mem encNat h).trans
            (h1.trans (le_max_right _ _))) (fun h => (length_le_encList_of_mem encNat h).trans
            (h2.trans (le_max_right _ _)))⟩)
    (fun x acc s _ _ => by
      have hne : qp x ≠ 0 := if h0 : q x = 0 then by simp [qp, h0] else by simp [qp, h0]
      obtain ⟨hl1, hl2, hbd⟩ := sparseDiag_bounds hne _ (rotPows x) (diagPts x) acc s
      exact ⟨hl1.symm ▸ le_max_left _ _, hl2.symm ▸ le_max_left _ _, fun v hv =>
        (length_encNat_mono (hbd v hv).le).trans (le_max_left _ _)⟩)
    (by
      have hL : PolyBounded (fun x => (enc x).length) L :=
        (hd.polyBounded_length.add hct.polyBounded_length).mono fun _ => by
          simpa only [L, encUnary_apply, List.length_replicate] using
            max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hC : PolyBounded (fun x => (enc x).length) C := (hqp.polyBounded_length.add
        hct.polyBounded_length).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact (show PolyBounded _ (fun x => 6 * (L x * (2 * C x + 1)) + 3) by growth_poly [hL, hC]))
    (fun x acc ⟨hl1, hl2, hbd⟩ => by
      have h1 := length_encList_le_mul encNat hl1 fun _ hv => hbd _ (List.mem_append_left _ hv)
      have h2 := length_encList_le_mul encNat hl2 fun _ hv => hbd _ (List.mem_append_right _ hv)
      enc_len [encCtResidues])
  refine (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (stages x).isEmpty) enc encBool) hct
    (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (q x = 0)) enc encBool) (ComputableInPolyTime.const ([], [])) hfold))
    |>.of_enc_eq fun x => by by_cases he : (stages x).isEmpty = true <;> by_cases hqz : q x = 0 <;>
      simp [fftStageEvalResidues, he, hqz, qp, par, step]

private theorem computableInPolyTime_fftStages {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => List.range ((d x).size - 2)) enc (encList encNat) := by
  have hdb : ComputableInPolyTime d enc encNat := ComputableInPolyTime.unary_to_binary.comp hd
  have hsz : ComputableInPolyTime (fun x => (d x).size - 2) enc encUnary := by
    have hs : ComputableInPolyTime (fun x => (d x).size) enc encUnary :=
      ComputableInPolyTime.binary_size.comp hdb
    realize_ppt
  exact ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    (ComputableInPolyTime.range.comp hsz)).of_enc_eq fun _ => by simp

/-- `slotToCoeffFFTResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, rotation keys, signed diagonal polynomials, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_slotToCoeffFFTResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List (List ℤ))} {ctLo ctHi : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc encFFTStageDiags)
    (hctLo : ComputableInPolyTime ctLo enc encCtResidues)
    (hctHi : ComputableInPolyTime ctHi enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotToCoeffFFTResidues (d x) (q x) (b x) (ℓ x) (rotPows x)
        (diagPts x) (ctLo x) (ctHi x))
      enc encCtResidues := by
  have hst := (ComputableInPolyTime.listReverse encNat).comp (computableInPolyTime_fftStages hd)
  have hlo := computableInPolyTime_fftStageEvalResidues hd hq hb hℓ hrot hst hdiag hctLo
  have hhi := computableInPolyTime_fftStageEvalResidues hd hq hb hℓ hrot hst hdiag hctHi
  have hdb : ComputableInPolyTime d enc encNat := ComputableInPolyTime.unary_to_binary.comp hd
  have he : ComputableInPolyTime (fun x => d x / 2) enc encNat := by realize_ppt
  exact computableInPolyTime_ctAddResidues hq hlo
    (computableInPolyTime_ctMonomialMulResidues hd hq he hhi)

/-- `coeffToSlotHalfFFTResidues` is computable in uniform polynomial time with `encBool` for `hi`,
unary `d`, and binary `q`, `b`, `ℓ`, rotation keys, conjugation key, signed diagonal polynomials,
and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_coeffToSlotHalfFFTResidues {α : Type} {enc : α ↪ List Bool}
    {hi : α → Bool} {d q b ℓ : α → ℕ}
    {rotPows : α → List (List (List ℕ × List ℕ))} {ck : α → List (List ℕ × List ℕ)}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hhi : ComputableInPolyTime hi enc encBool)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hdiag : ComputableInPolyTime diagPts enc encFFTStageDiags)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => coeffToSlotHalfFFTResidues (hi x) (d x) (q x) (b x) (ℓ x) (rotPows x)
        (ck x) (diagPts x) (ct x))
      enc encCtResidues := by
  have hst := computableInPolyTime_fftStages hd
  have hu0 := computableInPolyTime_fftStageEvalResidues hd hq hb hℓ hrot hst hdiag hct
  have hdb : ComputableInPolyTime d enc encNat := ComputableInPolyTime.unary_to_binary.comp hd
  have he : ComputableInPolyTime (fun x => d x / 2 + d x) enc encNat := by realize_ppt
  have hu := ComputableInPolyTime.ite hhi
    (computableInPolyTime_ctMonomialMulResidues hd hq he hu0) hu0
  exact computableInPolyTime_ctAddResidues hq hu
    (computableInPolyTime_conjugateResidues hd hq hb hℓ hck hu)

/-! ### 4. Closed Active and Boundary Examples -/

private def witFFTRotR : List (List (List ℕ × List ℕ)) :=
  (List.range 4).map fun k =>
    (List.range 2).map fun j =>
      ([(k + 1) % 17, (j + 2) % 17, 1, 0, 3, 1, 0, 2],
       [3, (k + 2) % 17, (j + 1) % 17, 4, 0, 2, 1, 1])

private def witFFTCkR : List (List ℕ × List ℕ) :=
  [([2, 1, 3, 0, 1, 2, 4, 1], [1, 3, 0, 2, 5, 1, 2, 3]),
   ([1, 2, 0, 3, 2, 1, 3, 0], [4, 0, 2, 1, 3, 2, 0, 1])]

private def witFFTDiag (s : Fin 2) (k : Fin 4) : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs
    ![(s.val + 1 : ℤ), -(k.val : ℤ), 2, -1, 0, 1, -(s.val : ℤ), (k.val + 1 : ℤ)]

private def witFFTLo : Ciphertext (2 ^ 3) 17 :=
  ⟨Negacyclic.ofCoeffs ![1, 4, 7, 2, 5, 8, 3, 6],
   Negacyclic.ofCoeffs ![9, 3, 11, 1, 14, 2, 6, 4]⟩

private def witFFTHi : Ciphertext (2 ^ 3) 17 :=
  ⟨Negacyclic.ofCoeffs ![2, 5, 1, 10, 3, 12, 4, 8],
   Negacyclic.ofCoeffs ![6, 13, 2, 9, 1, 7, 15, 3]⟩

private def witFFTDiagR : List (List (List ℤ)) :=
  List.ofFn fun s => List.ofFn fun j => List.ofFn (witFFTDiag s j).coeffs

private theorem witFFT_gal (k : ℕ) (hk : Odd k) (p : Negacyclic (ZMod 17) 8) :
    galoisAutomorphResidues 8 17 k (polyResidues p.coeffs) =
      List.ofFn fun i : Fin 8 =>
        (∑ j : Fin 8,
          if (j.val * k) % 8 = i.val then
            ((-1 : ZMod 17) ^ (j.val * k / 8)) * p.coeffs j
          else 0).val := by
  rw [galoisAutomorphResidues_polyResidues k hk p, polyResidues]
  exact congrArg List.ofFn <| funext fun i =>
    congrArg ZMod.val (coeffs_galoisAutomorph_eq_sum k hk p i)

private theorem witFFT_stage_eq (s : ℕ) (offs : List ℕ) (hs : fftStageOffsetsResidues 8 s = offs)
    (m b : Fin 8 → ZMod 17) (out : List ℕ × List ℕ)
    (h : ckksSparseDiagLinearResidues 8 17 3 2 offs witFFTRotR (witFFTDiagR.getD s [])
      (polyResidues m, polyResidues b) = out) :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [s] witFFTDiagR (polyResidues m, polyResidues b) =
      out := by
  simpa only [fftStageEvalResidues, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    OfNat.ofNat_ne_zero, List.foldl_cons, List.foldl_nil, hs] using h

private theorem witFFT_rotr_eval (s : ℕ) (offs : List ℕ) (hs : fftStageOffsetsResidues 8 s = offs)
    (ct : Ciphertext (2 ^ 3) 17) (out : List ℕ × List ℕ)
    (h : (let terms := offs.map fun k =>
            let c := (List.range 8).map fun i =>
              ((((witFFTDiagR.getD s []).getD k []).getD i 0) % (17 : ℤ)).toNat
            ctMulConstResidues 8 17 c
              (keySwitchResidues 8 17 3 2 (witFFTRotR.getD k [])
                (galoisAutomorphResidues 8 17 (powMod 16 5 k % 16) (polyResidues ct.mask.coeffs),
                 galoisAutomorphResidues 8 17 (powMod 16 5 k % 16) (polyResidues ct.body.coeffs)))
          ((List.range 8).map fun i => (terms.map fun t => t.1.getD i 0).sum % 17,
           (List.range 8).map fun i => (terms.map fun t => t.2.getD i 0).sum % 17)) = out) :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [s] witFFTDiagR (ctResidues ct) = out :=
  witFFT_stage_eq s offs hs ct.mask.coeffs ct.body.coeffs out h

private theorem witFFT_s0 (ct : Ciphertext (2 ^ 3) 17) (out : List ℕ × List ℕ)
    (h : (let terms := ([0, 2] : List ℕ).map fun k =>
            let c := (List.range 8).map fun i =>
              ((((witFFTDiagR.getD 0 []).getD k []).getD i 0) % (17 : ℤ)).toNat
            ctMulConstResidues 8 17 c
              (keySwitchResidues 8 17 3 2 (witFFTRotR.getD k [])
                (List.ofFn fun i : Fin 8 =>
                  (∑ j : Fin 8, if (j.val * (powMod 16 5 k % 16)) % 8 = i.val then
                    ((-1 : ZMod 17) ^ (j.val * (powMod 16 5 k % 16) / 8)) * ct.mask.coeffs j
                  else 0).val,
                 List.ofFn fun i : Fin 8 =>
                  (∑ j : Fin 8, if (j.val * (powMod 16 5 k % 16)) % 8 = i.val then
                    ((-1 : ZMod 17) ^ (j.val * (powMod 16 5 k % 16) / 8)) * ct.body.coeffs j
                  else 0).val))
          ((List.range 8).map fun i => (terms.map fun t => t.1.getD i 0).sum % 17,
           (List.range 8).map fun i => (terms.map fun t => t.2.getD i 0).sum % 17)) = out) :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [0] witFFTDiagR (ctResidues ct) = out := by
  refine witFFT_rotr_eval 0 [0, 2] (by decide) ct out ?_
  simpa only [List.map_cons, List.map_nil,
    show powMod 16 5 0 % 16 = 1 by decide, show powMod 16 5 2 % 16 = 9 by decide,
    witFFT_gal 1 (by decide), witFFT_gal 9 (by decide)] using h

private theorem witFFT_s1 (ct : Ciphertext (2 ^ 3) 17) (out : List ℕ × List ℕ)
    (h : (let terms := ([0, 1, 3] : List ℕ).map fun k =>
            let c := (List.range 8).map fun i =>
              ((((witFFTDiagR.getD 1 []).getD k []).getD i 0) % (17 : ℤ)).toNat
            ctMulConstResidues 8 17 c
              (keySwitchResidues 8 17 3 2 (witFFTRotR.getD k [])
                (List.ofFn fun i : Fin 8 =>
                  (∑ j : Fin 8, if (j.val * (powMod 16 5 k % 16)) % 8 = i.val then
                    ((-1 : ZMod 17) ^ (j.val * (powMod 16 5 k % 16) / 8)) * ct.mask.coeffs j
                  else 0).val,
                 List.ofFn fun i : Fin 8 =>
                  (∑ j : Fin 8, if (j.val * (powMod 16 5 k % 16)) % 8 = i.val then
                    ((-1 : ZMod 17) ^ (j.val * (powMod 16 5 k % 16) / 8)) * ct.body.coeffs j
                  else 0).val))
          ((List.range 8).map fun i => (terms.map fun t => t.1.getD i 0).sum % 17,
           (List.range 8).map fun i => (terms.map fun t => t.2.getD i 0).sum % 17)) = out) :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [1] witFFTDiagR (ctResidues ct) = out := by
  refine witFFT_rotr_eval 1 [0, 1, 3] (by decide) ct out ?_
  simpa only [List.map_cons, List.map_nil,
    show powMod 16 5 0 % 16 = 1 by decide, show powMod 16 5 1 % 16 = 5 by decide,
    show powMod 16 5 3 % 16 = 13 by decide,
    witFFT_gal 1 (by decide), witFFT_gal 5 (by decide), witFFT_gal 13 (by decide)] using h

private theorem witFFT_lo01 :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [0, 1] witFFTDiagR (ctResidues witFFTLo) =
      ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) := by
  have h0 : fftStageEvalResidues 8 17 3 2 witFFTRotR [0] witFFTDiagR (ctResidues witFFTLo) =
      ([3, 12, 7, 9, 1, 5, 12, 2], [9, 9, 5, 12, 10, 5, 13, 9]) :=
    witFFT_s0 witFFTLo _ (by decide +kernel)
  have h1 : fftStageEvalResidues 8 17 3 2 witFFTRotR [1] witFFTDiagR
      (ctResidues (⟨Negacyclic.ofCoeffs ![3, 12, 7, 9, 1, 5, 12, 2],
                    Negacyclic.ofCoeffs ![9, 9, 5, 12, 10, 5, 13, 9]⟩ : Ciphertext (2 ^ 3) 17)) =
      ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) :=
    witFFT_s1 _ _ (by decide +kernel)
  have hct : ctResidues (⟨Negacyclic.ofCoeffs ![3, 12, 7, 9, 1, 5, 12, 2],
      Negacyclic.ofCoeffs ![9, 9, 5, 12, 10, 5, 13, 9]⟩ : Ciphertext (2 ^ 3) 17) =
      ([3, 12, 7, 9, 1, 5, 12, 2], [9, 9, 5, 12, 10, 5, 13, 9]) := by decide
  rw [show ([0, 1] : List ℕ) = [0] ++ [1] from rfl]
  simp only [fftStageEvalResidues, List.isEmpty_append, List.isEmpty_cons, Bool.false_eq_true,
    Bool.false_and, ↓reduceIte, OfNat.ofNat_ne_zero, List.foldl_append] at h0 h1 ⊢
  rw [h0, ← hct]
  exact h1

private theorem witFFT_rev_eval (ct mid : Ciphertext (2 ^ 3) 17) (out : List ℕ × List ℕ)
    (hmid : fftStageEvalResidues 8 17 3 2 witFFTRotR [1] witFFTDiagR (ctResidues ct) =
      ctResidues mid)
    (h0 : fftStageEvalResidues 8 17 3 2 witFFTRotR [0] witFFTDiagR (ctResidues mid) = out) :
    fftStageEvalResidues 8 17 3 2 witFFTRotR [1, 0] witFFTDiagR (ctResidues ct) = out := by
  rw [show ([1, 0] : List ℕ) = [1] ++ [0] from rfl]
  simp only [fftStageEvalResidues, List.isEmpty_append, List.isEmpty_cons, Bool.false_eq_true,
    Bool.false_and, ↓reduceIte, OfNat.ofNat_ne_zero, List.foldl_append] at hmid h0 ⊢
  rw [hmid]
  exact h0

private theorem witFFT_conj_eval (m b : Fin 8 → ZMod 17) (out : List ℕ × List ℕ)
    (h : ctAddResidues 17 (polyResidues m, polyResidues b)
      (keySwitchResidues 8 17 3 2 witFFTCkR
        (galoisAutomorphResidues 8 17 15 (polyResidues m),
         galoisAutomorphResidues 8 17 15 (polyResidues b))) = out) :
    ctAddResidues 17 (polyResidues m, polyResidues b)
      (conjugateResidues 8 17 3 2 witFFTCkR (polyResidues m, polyResidues b)) = out := h

private theorem witFFTDiagR_eq :
    witFFTDiagR = List.ofFn fun s : Fin (3 - 1) =>
      List.ofFn fun j : Fin (2 ^ 3 / 2) => List.ofFn (witFFTDiag s j).coeffs := rfl

-- Active `m = 3` (`d = 8`), `q = 17`, `b = 3`, `ℓ = 2` examples split per operation, exercising
-- both the 2-offset stage `s = 0` (`[0, 2]`) and the 3-offset stage `s = 1` (`[0, 1, 3]`),
-- signed diagonal polynomials, and both `hi = false` and `hi = true` with pinned residue outputs.
private example :
    let rotPow : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) 17 2 := fun k =>
      ⟨fun j =>
        ⟨Negacyclic.ofCoeffs
            ![((k.val + 1 : ℕ) : ZMod 17), ((j.val + 2 : ℕ) : ZMod 17), 1, 0, 3, 1, 0, 2],
         Negacyclic.ofCoeffs
            ![3, ((k.val + 2 : ℕ) : ZMod 17), ((j.val + 1 : ℕ) : ZMod 17), 4, 0, 2, 1, 1]⟩⟩
    fftStageOffsetsResidues 8 0 = [0, 2] ∧
      fftStageOffsetsResidues 8 1 = [0, 1, 3] ∧
      (∀ k, k ∈ fftStageOffsetsResidues (2 ^ 3) 0 ↔
        ∃ hk : k < 2 ^ 3 / 2, ⟨k, hk⟩ ∈ fftStageDiags 3 ⟨0, by decide⟩) ∧
      (∀ k, k ∈ fftStageOffsetsResidues (2 ^ 3) 1 ↔
        ∃ hk : k < 2 ^ 3 / 2, ⟨k, hk⟩ ∈ fftStageDiags 3 ⟨1, by decide⟩) ∧
      fftStageEvalResidues (2 ^ 3) 17 3 2 witFFTRotR [0, 1] witFFTDiagR (ctResidues witFFTLo) =
        ctResidues (fftStageEval 3 rotPow [⟨0, by decide⟩, ⟨1, by decide⟩] witFFTDiag
          witFFTLo) ∧
      fftStageEvalResidues (2 ^ 3) 17 3 2 witFFTRotR [0, 1] witFFTDiagR (ctResidues witFFTLo) =
        ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) := by
  intro rotPow
  have hrotR : witFFTRotR = List.ofFn fun j : Fin (2 ^ 3 / 2) => kskResidues (rotPow j) := by
    decide +kernel
  refine ⟨by decide, by decide,
    (fftStageOffsetsResidues_spec (m := 3) ⟨0, by decide⟩).2,
    (fftStageOffsetsResidues_spec (m := 3) ⟨1, by decide⟩).2, ?_, witFFT_lo01⟩
  rw [hrotR, witFFTDiagR_eq]
  have h := fftStageEvalResidues_eq (m := 3) (q := 17) (ℓ := 2)
    [⟨0, by decide⟩, ⟨1, by decide⟩] (fun _ => by decide) 3 rotPow witFFTDiag witFFTLo
  simpa only [List.map_cons, List.map_nil] using h

private example :
    let rotPow : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) 17 2 := fun k =>
      ⟨fun j =>
        ⟨Negacyclic.ofCoeffs
            ![((k.val + 1 : ℕ) : ZMod 17), ((j.val + 2 : ℕ) : ZMod 17), 1, 0, 3, 1, 0, 2],
         Negacyclic.ofCoeffs
            ![3, ((k.val + 2 : ℕ) : ZMod 17), ((j.val + 1 : ℕ) : ZMod 17), 4, 0, 2, 1, 1]⟩⟩
    slotToCoeffFFTResidues (2 ^ 3) 17 3 2 witFFTRotR witFFTDiagR
        (ctResidues witFFTLo) (ctResidues witFFTHi) =
        ctResidues (slotToCoeffFFT 3 rotPow witFFTDiag witFFTLo witFFTHi) ∧
      slotToCoeffFFTResidues (2 ^ 3) 17 3 2 witFFTRotR witFFTDiagR
        (ctResidues witFFTLo) (ctResidues witFFTHi) =
        ([15, 2, 3, 4, 11, 7, 0, 13], [10, 6, 13, 5, 16, 9, 11, 0]) := by
  intro rotPow
  have hrotR : witFFTRotR = List.ofFn fun j : Fin (2 ^ 3 / 2) => kskResidues (rotPow j) := by
    decide +kernel
  have hlo := witFFT_rev_eval witFFTLo
    ⟨Negacyclic.ofCoeffs ![3, 10, 3, 7, 5, 0, 5, 9],
     Negacyclic.ofCoeffs ![10, 5, 5, 15, 0, 14, 16, 13]⟩
    ([0, 14, 0, 1, 16, 10, 1, 2], [10, 0, 16, 7, 13, 3, 7, 7])
    ((witFFT_s1 witFFTLo ([3, 10, 3, 7, 5, 0, 5, 9], [10, 5, 5, 15, 0, 14, 16, 13])
      (by decide +kernel)).trans (by decide))
    (witFFT_s0 _ _ (by decide +kernel))
  have hhi := witFFT_rev_eval witFFTHi
    ⟨Negacyclic.ofCoeffs ![14, 15, 6, 4, 11, 4, 14, 8],
     Negacyclic.ofCoeffs ![0, 15, 5, 8, 2, 3, 5, 5]⟩
    ([12, 14, 16, 11, 2, 12, 14, 14], [3, 6, 4, 10, 0, 11, 3, 2])
    ((witFFT_s1 witFFTHi ([14, 15, 6, 4, 11, 4, 14, 8], [0, 15, 5, 8, 2, 3, 5, 5])
      (by decide +kernel)).trans (by decide))
    (witFFT_s0 _ _ (by decide +kernel))
  refine ⟨by
      rw [hrotR, witFFTDiagR_eq]
      exact slotToCoeffFFTResidues_eq (m := 3) (q := 17) (ℓ := 2) (by decide) 3
        rotPow witFFTDiag witFFTLo witFFTHi, ?_⟩
  rw [slotToCoeffFFTResidues]
  have hrev : (List.range ((2 ^ 3).size - 2)).reverse = [1, 0] := by decide
  change ctAddResidues 17
    (fftStageEvalResidues 8 17 3 2 witFFTRotR (List.range ((2 ^ 3).size - 2)).reverse
      witFFTDiagR (ctResidues witFFTLo))
    (ctMonomialMulResidues 8 17 (8 / 2)
      (fftStageEvalResidues 8 17 3 2 witFFTRotR (List.range ((2 ^ 3).size - 2)).reverse
        witFFTDiagR (ctResidues witFFTHi))) = _
  rw [hrev, hlo, hhi]
  decide +kernel

private example :
    let rotPow : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) 17 2 := fun k =>
      ⟨fun j =>
        ⟨Negacyclic.ofCoeffs
            ![((k.val + 1 : ℕ) : ZMod 17), ((j.val + 2 : ℕ) : ZMod 17), 1, 0, 3, 1, 0, 2],
         Negacyclic.ofCoeffs
            ![3, ((k.val + 2 : ℕ) : ZMod 17), ((j.val + 1 : ℕ) : ZMod 17), 4, 0, 2, 1, 1]⟩⟩
    let ck : KeySwitchKey (2 ^ 3) 17 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![2, 1, 3, 0, 1, 2, 4, 1],
          Negacyclic.ofCoeffs ![1, 3, 0, 2, 5, 1, 2, 3]⟩,
         ⟨Negacyclic.ofCoeffs ![1, 2, 0, 3, 2, 1, 3, 0],
          Negacyclic.ofCoeffs ![4, 0, 2, 1, 3, 2, 0, 1]⟩]⟩
    coeffToSlotHalfFFTResidues false (2 ^ 3) 17 3 2 witFFTRotR witFFTCkR witFFTDiagR
        (ctResidues witFFTLo) =
        ctResidues (coeffToSlotHalfFFT false 3 rotPow ck witFFTDiag witFFTLo) ∧
      coeffToSlotHalfFFTResidues false (2 ^ 3) 17 3 2 witFFTRotR witFFTCkR witFFTDiagR
        (ctResidues witFFTLo) =
        ([10, 0, 9, 15, 4, 8, 5, 13], [5, 0, 7, 11, 2, 10, 16, 7]) ∧
      coeffToSlotHalfFFTResidues true (2 ^ 3) 17 3 2 witFFTRotR witFFTCkR witFFTDiagR
        (ctResidues witFFTLo) =
        ctResidues (coeffToSlotHalfFFT true 3 rotPow ck witFFTDiag witFFTLo) ∧
      coeffToSlotHalfFFTResidues true (2 ^ 3) 17 3 2 witFFTRotR witFFTCkR witFFTDiagR
        (ctResidues witFFTLo) =
        ([16, 13, 4, 10, 15, 4, 16, 15], [7, 15, 5, 5, 16, 5, 4, 7]) := by
  intro rotPow ck
  have hrotR : witFFTRotR = List.ofFn fun j : Fin (2 ^ 3 / 2) => kskResidues (rotPow j) := by
    decide +kernel
  have hckR : witFFTCkR = kskResidues ck := by decide +kernel
  have hst : List.range ((2 ^ 3).size - 2) = [0, 1] := by decide
  have hlo' : fftStageEvalResidues (2 ^ 3) 17 3 2 witFFTRotR [0, 1] witFFTDiagR
      (ctResidues witFFTLo) = ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) :=
    witFFT_lo01
  refine ⟨by
      rw [hrotR, hckR, witFFTDiagR_eq]
      exact coeffToSlotHalfFFTResidues_eq (m := 3) (q := 17) (ℓ := 2) (by decide) false 3
        rotPow ck witFFTDiag witFFTLo, ?_, by
      rw [hrotR, hckR, witFFTDiagR_eq]
      exact coeffToSlotHalfFFTResidues_eq (m := 3) (q := 17) (ℓ := 2) (by decide) true 3
        rotPow ck witFFTDiag witFFTLo, ?_⟩
  · unfold coeffToSlotHalfFFTResidues
    dsimp only
    rw [hst, hlo']
    simp only [Bool.false_eq_true, ↓reduceIte, show (2 ^ 3 : ℕ) = 8 from rfl]
    rw [show ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) =
        (polyResidues (![14, 2, 3, 12, 3, 10, 3, 16] : Fin 8 → ZMod 17),
         polyResidues (![6, 0, 13, 9, 8, 1, 9, 11] : Fin 8 → ZMod 17)) by decide]
    refine witFFT_conj_eval _ _ _ ?_
    simp only [witFFT_gal 15 (by decide)]
    decide +kernel
  · unfold coeffToSlotHalfFFTResidues
    dsimp only
    rw [hst, hlo']
    simp only [↓reduceIte, show (2 ^ 3 : ℕ) = 8 from rfl]
    rw [show ctMonomialMulResidues 8 17 (8 / 2 + 8)
        ([14, 2, 3, 12, 3, 10, 3, 16], [6, 0, 13, 9, 8, 1, 9, 11]) =
        (polyResidues (![3, 10, 3, 16, 3, 15, 14, 5] : Fin 8 → ZMod 17),
         polyResidues (![8, 1, 9, 11, 11, 0, 4, 8] : Fin 8 → ZMod 17)) by decide +kernel]
    refine witFFT_conj_eval _ _ _ ?_
    simp only [witFFT_gal 15 (by decide)]
    decide +kernel

-- Boundary examples (`m = 0`, `m = 1`, `m = 2` offsets, empty stage list at `q = 0`, `q = 1`).
private example :
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 1 0 := fun _ => ⟨Fin.elim0⟩
    let diag0 : Fin (0 - 1) → Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun s => s.elim0
    let rot2 : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 0 0 := fun _ => ⟨Fin.elim0⟩
    let diag2 : Fin (2 - 1) → Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2) := fun _ _ => 0
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]⟩
    let ct1 : Ciphertext (2 ^ 0) 1 := ⟨0, 0⟩
    let ct2 : Ciphertext (2 ^ 2) 0 := ⟨0, 0⟩
    fftStageOffsetsResidues 1 0 = [] ∧
      fftStageOffsetsResidues 2 0 = [] ∧
      fftStageOffsetsResidues 4 0 = [0, 1] ∧
      fftStageEvalResidues (2 ^ 2) 0 3 0
          (List.ofFn fun j => kskResidues (rot2 j)) []
          (List.ofFn fun s => List.ofFn fun j => List.ofFn (diag2 s j).coeffs)
          (ctResidues ct2) =
        ctResidues (fftStageEval 3 rot2 [] diag2 ct2) ∧
      slotToCoeffFFTResidues (2 ^ 0) 1 0 0 [] [] (ctResidues ct1) (ctResidues ct1) =
        ctResidues (slotToCoeffFFT 0 rot0 diag0 ct1 ct1) ∧
      coeffToSlotHalfFFTResidues true (2 ^ 0) 1 0 0 [] [] [] (ctResidues ct1) =
        ctResidues (coeffToSlotHalfFFT true 0 rot0 ⟨Fin.elim0⟩ diag0 ct1) ∧
      fftStageEvalResidues (2 ^ 2) 0 3 0
          (List.ofFn fun j => kskResidues (rot2 j)) [0]
          (List.ofFn fun s => List.ofFn fun j => List.ofFn (diag2 s j).coeffs)
          (ctResidues ct2) ≠
        ctResidues (fftStageEval 3 rot2 [⟨0, by decide⟩] diag2 ct2) ∧
      ctResidues ct0 = ([1], [2]) := by
  intro rot0 diag0 rot2 diag2 ct0 ct1 ct2
  refine ⟨by decide, by decide, by decide,
    fftStageEvalResidues_eq [] (fun h => absurd rfl h) 3 rot2 diag2 ct2,
    slotToCoeffFFTResidues_eq (by decide) 0 rot0 diag0 ct1 ct1,
    coeffToSlotHalfFFTResidues_eq (by decide) true 0 rot0 ⟨Fin.elim0⟩ diag0 ct1,
    by
      intro h
      have hlen := congrArg (fun x => x.1.length) h
      simp [fftStageEvalResidues, fftStageEval, ctResidues, polyResidues] at hlen,
    by decide⟩

-- Concrete `q = 0` separations backing `hq : q ≠ 0` on `slotToCoeffFFTResidues_eq` and
-- `coeffToSlotHalfFFTResidues_eq` (at `m = 0`, for both `hi = false` and `hi = true`).
private example :
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let diag0 : Fin (0 - 1) → Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun s => s.elim0
    ∃ ctLo ctHi : Ciphertext (2 ^ 0) 0,
      slotToCoeffFFTResidues (2 ^ 0) 0 0 0 [] [] (ctResidues ctLo) (ctResidues ctHi) ≠
        ctResidues (slotToCoeffFFT 0 rot0 diag0 ctLo ctHi) := by
  intro rot0 diag0
  let p : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
  let m : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![-1]⟩
  by_contra h
  push Not at h
  have heq : ctResidues p = ctResidues m := by decide +kernel
  have hsep : ctResidues (slotToCoeffFFT 0 rot0 diag0 p p) ≠
      ctResidues (slotToCoeffFFT 0 rot0 diag0 p m) := by
    intro hc
    have hb := congrArg (fun x => x.2.getD 0 0) hc
    simp only [slotToCoeffFFT, materializeCiphertext_eq, fftStageEval,
      show List.finRange (0 - 1) = [] from rfl, List.reverse_nil, List.foldl_nil,
      Ciphertext.mulConst, Ciphertext.body_add, ctResidues, polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_mul, negacyclicMul] at hb
    norm_num [p, m] at hb
  exact hsep ((h p p).symm.trans ((congrArg _ heq).trans (h p m)))

private example :
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 0 1 := fun i => i.elim0
    let diag0 : Fin (0 - 1) → Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun s => s.elim0
    let ck : KeySwitchKey (2 ^ 0) 0 1 := ⟨![⟨0, Negacyclic.ofCoeffs ![1]⟩]⟩
    ∃ ct : Ciphertext (2 ^ 0) 0,
      coeffToSlotHalfFFTResidues false (2 ^ 0) 0 1 1 [] (kskResidues ck) [] (ctResidues ct) ≠
        ctResidues (coeffToSlotHalfFFT false 1 rot0 ck diag0 ct) := by
  intro rot0 diag0 ck
  let p : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![1]⟩
  let m : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![-1]⟩
  by_contra h
  push Not at h
  have heq : ctResidues p = ctResidues m := by decide +kernel
  have hsep : ctResidues (coeffToSlotHalfFFT false 1 rot0 ck diag0 p) ≠
      ctResidues (coeffToSlotHalfFFT false 1 rot0 ck diag0 m) := by
    intro hc
    have hb := congrArg (fun x => x.2.getD 0 0) hc
    simp only [coeffToSlotHalfFFT, materializeCiphertext_eq, fftStageEval,
      show List.finRange (0 - 1) = [] from rfl, List.foldl_nil, Bool.false_eq_true, ↓reduceIte,
      conjugate, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      Ciphertext.body_add, ctResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply,
      coeffs_galoisAutomorph_eq_sum, Fin.sum_univ_one, castPoly] at hb
    norm_num [p, m, ck] at hb
    change ((1 : ℤ).natAbs = (-3 : ℤ).natAbs) at hb
    omega
  exact hsep ((h p).symm.trans ((congrArg _ heq).trans (h m)))

private example :
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let diag0 : Fin (0 - 1) → Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun s => s.elim0
    let ck : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let ct : Ciphertext (2 ^ 0) 0 := ⟨0, Negacyclic.ofCoeffs ![1]⟩
    coeffToSlotHalfFFTResidues true (2 ^ 0) 0 0 0 [] (kskResidues ck) [] (ctResidues ct) ≠
      ctResidues (coeffToSlotHalfFFT true 0 rot0 ck diag0 ct) := by
  intro rot0 diag0 ck ct hc
  have hL : coeffToSlotHalfFFTResidues true (2 ^ 0) 0 0 0 [] (kskResidues ck) []
      (ctResidues ct) = ([0], [0]) := by decide +kernel
  rw [hL] at hc
  have hb := congrArg (fun x => x.2.getD 0 0) hc
  simp only [coeffToSlotHalfFFT, materializeCiphertext_eq, fftStageEval,
    show List.finRange (0 - 1) = [] from rfl, List.foldl_nil, ↓reduceIte,
    conjugate, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
    Ciphertext.mulConst, Ciphertext.body_add, ctResidues, polyResidues,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, Negacyclic.coeffs_add, Negacyclic.coeffs_sub,
    Negacyclic.coeffs_neg, Negacyclic.coeffs_mul, Pi.add_apply, Pi.sub_apply,
    coeffs_galoisAutomorph_eq_sum, negacyclicMul, castPoly] at hb
  norm_num [ct, ck] at hb
  exact absurd hb (by decide)

end Cslib.Crypto.RLWE.CKKS
