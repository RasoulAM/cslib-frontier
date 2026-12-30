/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Ring

/-!
# Materialized Affine Linear Combinations of LWE Ciphertexts

Provides a streaming, materialized integer-weighted affine accumulator over `LWECiphertext n q`
shared by TFHE application modules (`TFHE.QuantizedNN`, `TFHE.DecisionTree`; background:
[ChillottiGamaGeorgievaIzabachene2016]):

1. **`lweAffineComb`:** initializes `⟨0, bias * ⌊q / P_tot⌋⟩`, folds over `j : Fin k` skipping
   zero weights `w j = 0` without evaluating `cts j`, binds each nonzero `cts j` once, and wraps
   every accumulator step and the final output in `materializeLWECt`.
2. **`phase_lweAffineComb`:** proves the exact per-term error phase identity assuming the input
   phase hypothesis only for nonzero weights `w j ≠ 0`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions) and all theorems are
  deterministic algebraic phase identities over `LWECiphertext n q`. No probabilistic noise
  distribution, security reduction, or asymptotic runtime claim is proved.
* Zero-weight entries (`w j = 0`) are skipped before calling `cts j` and omitted from the
  input-phase hypothesis of `phase_lweAffineComb`.
* Witness `W1` checks a `k = 3` combination with nonzero positive/negative weights and a skipped
  zero-weight entry carrying a mismatched message/error. Witness `W2` checks `k = 0, q = 0` via
  `phase_lweAffineComb`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweAffineComb`: streaming materialized integer-weighted affine
  accumulator over `LWECiphertext n q`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.phase_lweAffineComb`: exact phase identity for `lweAffineComb` with
  per-term additive errors, guarded on `w j ≠ 0 →`.
* `Cslib.Crypto.RLWE.TFHE.lweAffineComb_eq_add_lweLinComb`: exact equality expressing
  `lweAffineComb` as the scaled bias added to the body of `lweLinComb`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open scoped BigOperators _root_.Matrix

/-- Streaming materialized integer-weighted affine combination
`bias * ⌊q / P_tot⌋ + ∑ j, w j * cts j` of `LWECiphertext n q` values. Zero-weight entries skip
`cts j`, nonzero entries are bound once, and every step wraps its result in `materializeLWECt`. -/
@[expose] def lweAffineComb {k n q : ℕ} (P_tot : ℕ) (w : Fin k → ℤ) (bias : ℤ)
    (cts : Fin k → LWECiphertext n q) : LWECiphertext n q :=
  materializeLWECt <| Fin.foldl k
    (fun acc j =>
      if w j = 0 then acc
      else
        let cj := cts j
        let wj : ZMod q := (w j : ZMod q)
        materializeLWECt ⟨fun i => acc.mask i + wj * cj.mask i, acc.body + wj * cj.body⟩)
    ⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩

private theorem phase_lweAffineComb_foldl {k n q : ℕ} (P_tot : ℕ) (s : Fin n → ZMod q)
    (w : Fin k → ℤ) (bias : ℤ) (cts : Fin k → LWECiphertext n q) (x e : Fin k → ℤ)
    (hcts : ∀ j : Fin k, w j ≠ 0 →
      (cts j).phase s = ((x j * (q / P_tot : ℕ) + e j : ℤ) : ZMod q))
    (r : ℕ) (hr : r ≤ k) :
    (Fin.foldl r
        (fun acc (j : Fin r) =>
          let j' : Fin k := ⟨j.val, j.isLt.trans_le hr⟩
          if w j' = 0 then acc
          else
            let cj := cts j'
            let wj : ZMod q := (w j' : ZMod q)
            materializeLWECt ⟨fun i => acc.mask i + wj * cj.mask i, acc.body + wj * cj.body⟩)
        (⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩ : LWECiphertext n q)).phase s =
      (((bias + ∑ j : Fin r, w ⟨j.val, j.isLt.trans_le hr⟩ * x ⟨j.val, j.isLt.trans_le hr⟩) *
            (q / P_tot : ℕ) +
          ∑ j : Fin r, w ⟨j.val, j.isLt.trans_le hr⟩ * e ⟨j.val, j.isLt.trans_le hr⟩ : ℤ) :
        ZMod q) := by
  induction r with
  | zero => simp [LWECiphertext.phase]
  | succ r ih =>
    let j0 : Fin k := ⟨r, hr⟩
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := ih (Nat.le_of_succ_le hr)
    by_cases hw : w j0 = 0
    · simp only [show (⟨r, hr⟩ : Fin k) = j0 from rfl, hw, ↓reduceIte, zero_mul, add_zero]
      exact hprev
    · simp only [show (⟨r, hr⟩ : Fin k) = j0 from rfl, hw, ↓reduceIte, materializeLWECt_eq,
        LWECiphertext.phase, dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
      have hcur := hcts j0 hw
      simp only [LWECiphertext.phase, dotProduct, materializeLWECt_eq] at hprev hcur
      rw [eq_add_of_sub_eq hprev, eq_add_of_sub_eq hcur]
      simp only [j0, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring

/-- **Exact phase identity for `lweAffineComb`**: computes the affine combination with exact
per-term additive errors `∑ j, w j * e j`, requiring `hcts` only on nonzero weights `w j ≠ 0`. -/
theorem phase_lweAffineComb {k n q : ℕ} (P_tot : ℕ) (s : Fin n → ZMod q)
    (w : Fin k → ℤ) (bias : ℤ) (cts : Fin k → LWECiphertext n q) (x e : Fin k → ℤ)
    (hcts : ∀ j : Fin k, w j ≠ 0 →
      (cts j).phase s = ((x j * (q / P_tot : ℕ) + e j : ℤ) : ZMod q)) :
    (lweAffineComb P_tot w bias cts).phase s =
      (((bias + ∑ j : Fin k, w j * x j) * (q / P_tot : ℕ) +
          ∑ j : Fin k, w j * e j : ℤ) : ZMod q) := by
  simpa only [lweAffineComb, materializeLWECt_eq] using
    phase_lweAffineComb_foldl P_tot s w bias cts x e hcts k le_rfl

/-- Expresses `lweAffineComb` as the modulo-`q` scaled bias added to the body of `lweLinComb`. -/
theorem lweAffineComb_eq_add_lweLinComb {k n q : ℕ} (P_tot : ℕ) (w : Fin k → ℤ)
    (bias : ℤ) (cts : Fin k → LWECiphertext n q) :
    lweAffineComb P_tot w bias cts =
      ⟨(lweLinComb w cts).mask,
        ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q) + (lweLinComb w cts).body⟩ := by
  let step (acc : LWECiphertext n q) (j : Fin k) : LWECiphertext n q :=
    if w j = 0 then acc
    else
      let cj := cts j
      let wj : ZMod q := (w j : ZMod q)
      materializeLWECt ⟨fun i => acc.mask i + wj * cj.mask i, acc.body + wj * cj.body⟩
  have hfold (r : ℕ) (hr : r ≤ k) :
      Fin.foldl r (fun acc (j : Fin r) => step acc ⟨j.val, j.isLt.trans_le hr⟩)
        (⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩ : LWECiphertext n q) =
      ⟨fun i => ∑ j : Fin r, (w ⟨j.val, j.isLt.trans_le hr⟩ : ZMod q) *
          (cts ⟨j.val, j.isLt.trans_le hr⟩).mask i,
        ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q) +
          ∑ j : Fin r, (w ⟨j.val, j.isLt.trans_le hr⟩ : ZMod q) *
            (cts ⟨j.val, j.isLt.trans_le hr⟩).body⟩ := by
    induction r with
    | zero =>
      exact LWECiphertext.ext (funext fun _ => by simp) (by simp)
    | succ r ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      have hprev := ih (Nat.le_of_succ_le hr)
      have heq : (Fin.foldl r (fun x1 x2 => step x1 ⟨↑x2.castSucc, x2.castSucc.isLt.trans_le hr⟩)
          ⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩) =
          ⟨fun i => ∑ j : Fin r, (w ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr)⟩ : ZMod q) *
              (cts ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr)⟩).mask i,
            ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q) +
              ∑ j : Fin r, (w ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr)⟩ : ZMod q) *
                (cts ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr)⟩).body⟩ := hprev
      rw [heq]
      dsimp only [step, Fin.val_castSucc, Fin.val_last]
      by_cases hw : w ⟨r, hr⟩ = 0
      · simp [hw, Fin.sum_univ_castSucc]
      · simp only [hw, ↓reduceIte, materializeLWECt_eq]
        refine LWECiphertext.ext (funext fun i => ?_) (add_assoc _ _ _)
        simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hk := hfold k le_rfl
  rw [lweAffineComb, materializeLWECt_eq, lweLinComb]
  refine hk.trans (LWECiphertext.ext (funext fun i => ?_) rfl)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Closed Witnesses -/

-- Witness 1: `k = 3, q = 17, P_tot = 4` with nonzero weights `2, -1` and skipped zero-weight entry
-- carrying a mismatched message/error.
private example :
    let s : Fin 1 → ZMod 17 := ![1]
    let w : Fin 3 → ℤ := ![2, 0, -1]
    let x : Fin 3 → ℤ := ![3, 100, 1]
    let e : Fin 3 → ℤ := ![1, 99, -1]
    let cts : Fin 3 → LWECiphertext 1 17 := fun j =>
      if j = 1 then ⟨![7], 5⟩
      else ⟨![1], 1 + ((x j * (17 / 4 : ℕ) + e j : ℤ) : ZMod 17)⟩
    (lweAffineComb 4 w 1 cts).phase s =
      (((1 + (2 * 3 + 0 * 100 + (-1) * 1)) * (17 / 4 : ℕ) +
          (2 * 1 + 0 * 99 + (-1) * (-1)) : ℤ) : ZMod 17) := by
  intro s w x e cts
  have h := phase_lweAffineComb 4 s w 1 cts x e (fun j hj => by
    fin_cases j
    · simp [cts, s, LWECiphertext.phase, dotProduct]
    · exact (hj rfl).elim
    · simp [cts, s, LWECiphertext.phase, dotProduct])
  simpa only [Fin.sum_univ_three, w, x, e, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_assoc] using h

-- Witness 2: Closed `k = 0, n = 0, q = 0` boundary invoking `phase_lweAffineComb`.
private example :
    (lweAffineComb (k := 0) (n := 0) (q := 0) 0 Fin.elim0 5 Fin.elim0).phase Fin.elim0 =
      ((5 * (0 / 0 : ℕ) : ℤ) : ZMod 0) := by
  have h := phase_lweAffineComb (k := 0) (n := 0) (q := 0) 0 Fin.elim0 Fin.elim0 5
    Fin.elim0 Fin.elim0 Fin.elim0 (fun j => j.elim0)
  simp only [Fin.sum_univ_zero, add_zero] at h
  exact h.trans (by norm_cast)

end Cslib.Crypto.RLWE.TFHE
