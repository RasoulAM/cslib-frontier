/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AffineComb
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Affine Combinations

Provides the full-input polynomial-time native `List ℕ` realization, exact semantic equivalence,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witness for
`Cslib.Crypto.RLWE.TFHE.lweAffineComb` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/AffineComb.lean`, reusing `lweLinCombResidues` and
`encLWECtResidues` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean` (background:
[ChillottiGamaGeorgievaIzabachene2016]):

* `lweAffineCombResidues`: fails closed to the length-`n` zero ciphertext at `q = 0`, and
  otherwise delegates to `lweLinCombResidues` plus the modulo-`q` scaled bias.
* `lweAffineCombResidues_eq`: agrees with `lweAffineComb` under `(∃ j, w j ≠ 0) → 0 < q`
  (including `q = 0` when all weights are zero).

## Scope

Reuses `encLWECtResidues` with no new encoding abbreviations; only `n` is encoded in unary
`encUnary`, while `q`, `P_tot`, `ws`, `bias`, and `cts` use binary encodings. All definitions are
computable.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweAffineCombResidues`: native affine combination of LWE ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweAffineCombResidues_eq`: agreement under `(∃ j, w j ≠ 0) → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweAffineCombResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witness.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-- Native residue-list realization of `lweAffineComb`. Fails closed to the length-`n` zero
ciphertext when `q = 0`, and otherwise delegates to `lweLinCombResidues` plus the modulo-`q` scaled
bias. -/
@[expose] def lweAffineCombResidues (n q P_tot : ℕ) (ws : List ℤ) (bias : ℤ)
    (cts : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  if q = 0 then (List.replicate n 0, 0)
  else
    let lc := lweLinCombResidues n q ws cts
    let bTerm := ((bias * ((q / P_tot : ℕ) : ℤ)) % (q : ℤ)).toNat
    (lc.1, (bTerm + lc.2) % q)

/-- `lweAffineCombResidues` agrees with `lweAffineComb` on canonical residue pairs whenever
`(∃ j, w j ≠ 0) → 0 < q` (at `q = 0` with all-zero weights, both sides equal the length-`n` zero
ciphertext). -/
theorem lweAffineCombResidues_eq {k n q : ℕ} (P_tot : ℕ) (w : Fin k → ℤ) (bias : ℤ)
    (cts : Fin k → LWECiphertext n q) (hq : (∃ j, w j ≠ 0) → 0 < q) :
    lweAffineCombResidues n q P_tot (List.ofFn w) bias (List.ofFn fun j => lweCtResidues (cts j)) =
      lweCtResidues (lweAffineComb P_tot w bias cts) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hw0 : ∀ j : Fin k, w j = 0 := fun j =>
      by_contra fun hne => Nat.not_lt_zero 0 (hq ⟨j, hne⟩)
    simp [lweAffineCombResidues, lweAffineComb_eq_add_lweLinComb, lweLinComb, hw0,
      lweCtResidues, polyResidues_zero]
  · let : NeZero q := ⟨hq0⟩
    rw [lweAffineCombResidues, ite_eq_right hq0]
    dsimp only
    rw [lweLinCombResidues_eq w cts, lweAffineComb_eq_add_lweLinComb]
    simp only [lweCtResidues, ZMod.toNat_emod_eq_val, ZMod.val_add]

/-- `lweAffineCombResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
`P_tot`, `ws`, `bias`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_lweAffineCombResidues {α : Type} {enc : α ↪ List Bool}
    {n q P_tot : α → ℕ} {ws : α → List ℤ} {bias : α → ℤ} {cts : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hP : ComputableInPolyTime P_tot enc encNat)
    (hws : ComputableInPolyTime ws enc (encList encIntBin))
    (hbias : ComputableInPolyTime bias enc encIntBin)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweAffineCombResidues (n x) (q x) (P_tot x) (ws x) (bias x) (cts x))
      enc encLWECtResidues := by
  unfold lweAffineCombResidues
  realize_ppt

/-! ### Closed Witnesses -/

-- Active witness (`k = 2, n = 2, q = 17, P_tot = 6`, nonzero signed weights and bias) plus
-- zero-weight `q = 0` boundary and concrete `≠` separation for the `0 < q` guard.
private example :
    let r2 (a b : ℕ) : Fin 2 → ZMod 17 := ![a, b]
    let cts : Fin 2 → LWECiphertext 2 17 := ![⟨r2 3 5, 7⟩, ⟨r2 2 4, 9⟩]
    let ctsL : List (List ℕ × ℕ) := [([3, 5], 7), ([2, 4], 9)]
    let cts0 : Fin 1 → LWECiphertext 1 0 := ![⟨0, 1⟩]
    lweAffineCombResidues 2 17 6 [1, -1] 1 ctsL = ([1, 1], 0) ∧
    lweAffineCombResidues 2 17 6 [1, -1] 1 ctsL =
      lweCtResidues (lweAffineComb 6 ![1, -1] 1 cts) ∧
    lweAffineCombResidues 1 0 6 [0] 5 [([0], 1)] =
      lweCtResidues (lweAffineComb 6 ![0] 5 cts0) ∧
    lweAffineCombResidues 1 0 6 [-1] 0 [([0], 1)] ≠
      lweCtResidues (lweAffineComb 6 ![-1] 0 cts0) := by
  intro r2 cts ctsL cts0
  have hcts : (List.ofFn fun j => lweCtResidues (cts j)) = ctsL := by decide +kernel
  have hct0 : lweCtResidues (cts0 0) = ([0], 1) := by decide
  have h1 := lweAffineCombResidues_eq 6 ![1, -1] 1 cts (fun _ => by decide)
  rw [hcts, show List.ofFn (![1, -1] : Fin 2 → ℤ) = [1, -1] by decide] at h1
  have hsep : (lweCtResidues (lweAffineComb 6 ![-1] 0 cts0)).2 = 1 := by
    simp only [lweAffineComb_eq_add_lweLinComb, lweLinComb, lweCtResidues, Fin.sum_univ_one,
      Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, Nat.zero_div,
      Nat.cast_zero, mul_zero, cts0]
    decide
  exact ⟨by decide +kernel, h1,
    by simpa [hct0] using lweAffineCombResidues_eq 6 ![0] 5 cts0 (by simp),
    fun h => absurd (hsep.symm.trans (congrArg Prod.snd h).symm) (by decide)⟩

end Cslib.Crypto.RLWE.TFHE
