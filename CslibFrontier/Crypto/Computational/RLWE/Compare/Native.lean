/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Foundations.Data.Polynomial.FiniteFieldCompare
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Native Residue Arithmetic for Homomorphic Finite-Field Comparison

Provides scheme-agnostic polynomial-time native `List ℕ` and `List ℤ` realizations, exact
agreement lemmas, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses
shared by BGV and BFV homomorphic equality, sign, less-than, and selection over
`R_q = ℤ_q[X] / (X^d + 1)` (background: [Brakerski2012], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012]):

1. **Modular scalar helpers (`inv2Residue`, `signPolyCoeffResidues`)**: `inv2Residue` computes
   `((2 : ZMod t)⁻¹).val` unconditionally in binary `t` (note `ZMod.inv` yields `1` at `t = 0` and
   even `t ≥ 4`, and `0` at `t ∈ {1, 2}`); `signPolyCoeffResidues` computes
   `(signPolyCoeff t k).val` via `Nat.choose`, `(t - 1) / 2` power-sum terms, and
   `Turing.MultiTapeTM.powMod` (unary `t` and binary `k`).
2. **Generic comparison pipeline (`ctPowWithResidues`, `ctEqWithResidues`, `ctSelectWithResidues`,
   `ctOddSumWithResidues`, `ctSignWithResidues`, `ctLtWithResidues`)**: parameterized by the unit
   ciphertext `oneCt`, ciphertext multiplier `mulRes`, and coefficient scaling map `scaleOf`.
   `ctPowWithResidues` runs most-significant-first binary square-and-multiply over `n.bits.reverse`
   so `n` and `t` stay binary in `Pow`, `Eq`, and `Select`; `ctOddSumWithResidues` skips zero
   terms and folds over `List.range n` (`n` unary, `t` binary).
3. **Reusable recursion bridges (`ctPowWithResidues_eq_of_rec`,
   `ctOddSumWithResidues_eq_of_rec`)**: prove exact agreement with any recursive `powOp`/`oddSumOp`
   matching the BGV/BFV recurrence equations, eliminating duplicated induction proofs across scheme
   modules.

## Scope

All ciphertext operations reuse `encCtResidues`, `ctAddResidues`, `ctSubResidues`,
`ctScalarMulResidues`, and `encCtResidues_length_le_of_bounds` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, and bundle the parameterized
binary-ciphertext input as `CtBinOpArgs α` with `encCtBinOpArgs` via `enc_structure`. `d` is unary
in ciphertext operations; `n` is binary in `ctPowWithResidues` and
unary in `ctOddSumWithResidues` (because `ctOddSumWithResidues` folds over `n` terms); `t` is
binary in `inv2Residue`, `ctPowWithResidues`, `ctEqWithResidues`, `ctSelectWithResidues`, and
`ctOddSumWithResidues`, and unary in `signPolyCoeffResidues`, `ctSignWithResidues`, and
`ctLtWithResidues`. At `q = 0`, `ctPowWithResidues` returns `oneCt` at `n = 0`, `ct` at `n = 1`,
and `(List.replicate d 0, List.replicate d 0)` for `n ≥ 2`. Noise bounds and decryption correctness
live in `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean`.

No `CslibFrontierResults/` entry is claimed by this module alone; its combinators are consumed via
`CslibFrontier/Crypto/Computational/RLWE/BGV/CompareNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNative.lean` in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/EndToEndNative.lean` and registered in
`CslibFrontierResults.Entries.PackedFHEEndToEndNative` (`packed-fhe-end-to-end-native`).

## Main definitions

* `Cslib.Crypto.RLWE.CtBinOpArgs`, `Cslib.Crypto.RLWE.encCtBinOpArgs`: input record and
  `enc_structure` encoding for parameterized binary ciphertext ops.
* `Cslib.Crypto.RLWE.inv2Residue`: native residue of `(2 : ZMod t)⁻¹`.
* `Cslib.Crypto.RLWE.signPolyCoeffResidues`: native residue of `signPolyCoeff t k`.
* `Cslib.Crypto.RLWE.ctPowWithResidues`, `Cslib.Crypto.RLWE.ctEqWithResidues`,
  `Cslib.Crypto.RLWE.ctSelectWithResidues`, `Cslib.Crypto.RLWE.ctOddSumWithResidues`,
  `Cslib.Crypto.RLWE.ctSignWithResidues`, `Cslib.Crypto.RLWE.ctLtWithResidues`: generic native
  comparison combinators parameterized by `oneCt`, `mulRes`, and `scaleOf`.

## Main results

* `Cslib.Crypto.RLWE.inv2Residue_eq`, `Cslib.Crypto.RLWE.signPolyCoeffResidues_eq`: unconditional
  agreement with `((2 : ZMod t)⁻¹).val` and `(signPolyCoeff t k).val`.
* `Cslib.Crypto.RLWE.ctPowWithResidues_d0`, `Cslib.Crypto.RLWE.ctOddSumWithResidues_d0`:
  `d = 0` collapse lemmas reused by BGV and BFV comparison modules.
* `Cslib.Crypto.RLWE.ctPowWithResidues_eq_of_rec`,
  `Cslib.Crypto.RLWE.ctOddSumWithResidues_eq_of_rec`: reusable recursion agreement bridges for BGV
  and BFV comparison instantiations.
* `Cslib.Crypto.RLWE.computableInPolyTime_inv2Residue`,
  `Cslib.Crypto.RLWE.computableInPolyTime_signPolyCoeffResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctPowWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctEqWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctSelectWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctOddSumWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctSignWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctLtWithResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS 7417, pp. 868–886, Springer, 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.ForMathlib.Polynomial.FiniteFieldCompare Turing.MultiTapeTM

/-- Input record `(params, lhs, rhs)` for parameterized binary ciphertext operations. -/
@[ext] structure CtBinOpArgs (α : Type) where
  /-- Outer parameter value passed to the ciphertext multiplier. -/
  params : α
  /-- Left-hand ciphertext residue pair. -/
  lhs : List ℕ × List ℕ
  /-- Right-hand ciphertext residue pair. -/
  rhs : List ℕ × List ℕ

/-- Binary encoding of `CtBinOpArgs α` via `enc_structure`. -/
enc_structure encCtBinOpArgs (α : Type) (enc : α ↪ List Bool) : CtBinOpArgs α where
  params : enc, lhs : encCtResidues, rhs : encCtResidues

/-! ### 1. Native Modular Scalar Helpers -/

/-- Native canonical residue of `(2 : ZMod t)⁻¹` (`0` for `t ∈ {1, 2}`, `1` for `t = 0` and even
`t ≥ 4`, and `((t + 1) / 2) % t` for odd `t`). -/
@[expose] def inv2Residue (t : ℕ) : ℕ :=
  if t % 2 = 1 then ((t + 1) / 2) % t else if t = 2 then 0 else 1

/-- Native canonical residue of `signPolyCoeff t k` computed via `Nat.choose`, `(t - 1) / 2`
power-sum terms, and `Turing.MultiTapeTM.powMod`. -/
@[expose] def signPolyCoeffResidues (t k : ℕ) : ℕ :=
  let ch := (t - 1).choose (2 * k + 1) % t
  let e := t - 2 - 2 * k
  let s := (List.range ((t - 1) / 2)).foldl (fun acc j => (acc + powMod t (j + 1) e) % t) 0
  2 * s * ch % t

/-! ### 2. Generic Native Comparison Combinators -/

/-- Generic native binary square-and-multiply over `n.bits.reverse`, returning `oneCt` at `n = 0`,
`ct` at `n = 1`, and `(List.replicate d 0, List.replicate d 0)` when `q = 0` and `2 ≤ n`. -/
@[expose] def ctPowWithResidues (d q : ℕ) (oneCt : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  if q = 0 then
    if n = 0 then oneCt else if n = 1 then ct else (List.replicate d 0, List.replicate d 0)
  else
    match n.bits.reverse with
    | [] => oneCt
    | _ :: rest =>
      rest.foldl (fun acc bit =>
        let sq := mulRes acc acc
        if bit then mulRes sq ct else sq) ct

/-- Generic native homomorphic equality `oneCt - (ctA - ctB) ^ (t - 1)`. -/
@[expose] def ctEqWithResidues (d q : ℕ) (oneCt : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (t : ℕ) (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctSubResidues q oneCt (ctPowWithResidues d q oneCt mulRes (ctSubResidues q ctA ctB) (t - 1))

/-- Generic native homomorphic selection `ctY + ctC * (ctX - ctY)`. -/
@[expose] def ctSelectWithResidues (q : ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (ctC ctX ctY : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctAddResidues q ctY (mulRes ctC (ctSubResidues q ctX ctY))

/-- Generic native odd-power polynomial sum `∑ k < n, scale k • ct ^ (2 * k + 1)`, skipping terms
with `scale k = 0`. -/
@[expose] def ctOddSumWithResidues (d q : ℕ) (oneCt : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  (List.range n).foldl (fun acc k =>
    let sk := scale k
    if sk = 0 then acc
    else
      ctAddResidues q acc
        (ctScalarMulResidues q sk (ctPowWithResidues d q oneCt mulRes ct (2 * k + 1))))
    (List.replicate d 0, List.replicate d 0)

/-- Generic native homomorphic sign polynomial evaluation via `ctOddSumWithResidues` and
`signPolyCoeffResidues`. -/
@[expose] def ctSignWithResidues (d q : ℕ) (oneCt : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (t : ℕ) (scaleOf : ℕ → ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctOddSumWithResidues d q oneCt mulRes (fun k => scaleOf (signPolyCoeffResidues t k)) ct
    ((t - 1) / 2)

/-- Generic native homomorphic half-range strict less-than evaluation on `ctB - ctA`. -/
@[expose] def ctLtWithResidues (d q : ℕ) (oneCt : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (t : ℕ) (scaleOf : ℕ → ℤ) (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let diff := ctSubResidues q ctB ctA
  let sum := ctAddResidues q (ctSignWithResidues d q oneCt mulRes t scaleOf diff)
    (ctPowWithResidues d q oneCt mulRes diff (t - 1))
  ctScalarMulResidues q (scaleOf (inv2Residue t)) sum

/-! ### 3. Semantic Agreement Lemmas -/

/-- `inv2Residue t` equals `((2 : ZMod t)⁻¹).val` for every `t : ℕ`. -/
theorem inv2Residue_eq (t : ℕ) : inv2Residue t = ((2 : ZMod t)⁻¹).val := by
  by_cases ht : t % 2 = 1
  · have ht0 : t ≠ 0 := by omega
    let : NeZero t := ⟨ht0⟩
    have hmul : (2 : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t) = 1 := by
      have heq : 2 * ((t + 1) / 2) = t + 1 := by omega
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, heq, Nat.cast_add, ZMod.natCast_self,
        zero_add, Nat.cast_one]
    have hinv : (2 : ZMod t)⁻¹ = (((t + 1) / 2 : ℕ) : ZMod t) := by
      have hunit : IsUnit (2 : ZMod t) := IsUnit.of_mul_eq_one _ hmul
      calc (2 : ZMod t)⁻¹ = (2 : ZMod t)⁻¹ * ((2 : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t)) := by
            rw [hmul, mul_one]
        _ = ((2 : ZMod t)⁻¹ * (2 : ZMod t)) * (((t + 1) / 2 : ℕ) : ZMod t) := by ring
        _ = (((t + 1) / 2 : ℕ) : ZMod t) := by rw [ZMod.inv_mul_of_unit _ hunit, one_mul]
    rw [inv2Residue, ite_eq_left ht, hinv, ZMod.val_natCast]
  · rw [inv2Residue, ite_eq_right ht]
    rcases t with _ | _ | _ | k
    · rfl
    · omega
    · simp [show (2 : ZMod 2) = 0 from rfl, ZMod.inv_zero]
    · have hmod : (k + 3) % 2 = 0 := by omega
      have hgcd : Nat.gcdA 2 (k + 3) = 1 := by
        rw [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec (by omega), hmod, Nat.xgcd_zero_left]
      have hinv : ((2 : ZMod (k + 3))⁻¹ : ZMod (k + 3)) = 1 := by
        change (Nat.gcdA (2 : ZMod (k + 3)).val (k + 3) : ZMod (k + 3)) = 1
        have hlt2 : 2 < k + 3 := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 k)
        rw [show (2 : ZMod (k + 3)).val = 2 from ZMod.val_natCast_of_lt hlt2, hgcd]
        simp
      rw [ite_eq_right (by omega), hinv, ZMod.val_one'' (by omega)]

/-- `signPolyCoeffResidues t k` equals `(signPolyCoeff t k).val` for all `t, k : ℕ`. -/
theorem signPolyCoeffResidues_eq (t k : ℕ) :
    signPolyCoeffResidues t k = (signPolyCoeff t k).val := by
  by_cases ht : t = 0
  · subst ht
    simp [signPolyCoeffResidues, signPolyCoeff]
  · let : NeZero t := ⟨ht⟩
    have hsum : ∀ n, ((List.range n).foldl
        (fun acc j => (acc + powMod t (j + 1) (t - 2 - 2 * k)) % t) 0 : ℕ) =
        (∑ c ∈ Finset.Icc 1 n, (c : ZMod t) ^ (t - 2 - 2 * k)).val := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_Icc_succ_top (by omega), ZMod.val_add, powMod_of_ne_zero ht,
          ← Nat.cast_pow, ZMod.val_natCast]
    have hfac : signPolyCoeff t k =
        2 * (∑ c ∈ Finset.Icc 1 ((t - 1) / 2), (c : ZMod t) ^ (t - 2 - 2 * k)) *
          ((t - 1).choose (2 * k + 1) : ZMod t) := by
      simp only [signPolyCoeff, Finset.mul_sum, Finset.sum_mul]
    dsimp only [signPolyCoeffResidues]
    rw [hsum, hfac]
    have hc := congrArg ZMod.val (show ((2 * (∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
        (c : ZMod t) ^ (t - 2 - 2 * k)).val * ((t - 1).choose (2 * k + 1) % t) : ℕ) : ZMod t) =
        2 * (∑ c ∈ Finset.Icc 1 ((t - 1) / 2), (c : ZMod t) ^ (t - 2 - 2 * k)) *
          ((t - 1).choose (2 * k + 1) : ZMod t) by
      simp [ZMod.natCast_mod])
    simpa only [ZMod.val_natCast] using hc

private theorem bits_reverse_foldl_eq {d q : ℕ}
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (mulOp : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (powOp : ℕ → Ciphertext d q) (ct : Ciphertext d q)
    (hmul : ∀ c₁ c₂, mulRes (ctResidues c₁) (ctResidues c₂) = ctResidues (mulOp c₁ c₂))
    (h1 : powOp 1 = ct)
    (hstep : ∀ k, 2 ≤ k → powOp k =
      if k % 2 = 0 then mulOp (powOp (k / 2)) (powOp (k / 2))
      else mulOp (mulOp (powOp (k / 2)) (powOp (k / 2))) ct) :
    ∀ k, 1 ≤ k →
      k.bits.reverse.tail.foldl (fun acc bit =>
        let sq := mulRes acc acc
        if bit then mulRes sq (ctResidues ct) else sq) (ctResidues ct) =
        ctResidues (powOp k) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simp [h1]
    · have hk2 : 2 ≤ k := by omega
      have hdiv : 1 ≤ k / 2 := by omega
      have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
      have hbits : k.bits = decide (k % 2 = 1) :: (k / 2).bits := by
        have hbit : Nat.bit (decide (k % 2 = 1)) (k / 2) = k := by
          cases hmod : k % 2 with
          | zero =>
            simp
            omega
          | succ r =>
            have hr : r = 0 := by omega
            subst hr
            simp
            omega
        conv_lhs => rw [← hbit]
        exact Nat.bits_append_bit (k / 2) (decide (k % 2 = 1)) fun h => by
          simp
          omega
      have htail : k.bits.reverse.tail = (k / 2).bits.reverse.tail ++ [decide (k % 2 = 1)] := by
        have hne : (k / 2).bits.reverse ≠ [] := by
          rw [ne_eq, List.reverse_eq_nil_iff, Nat.bits_eq_nil]
          omega
        rw [hbits, List.reverse_cons]
        exact List.tail_append_of_ne_nil hne
      rw [htail, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (k / 2) hlt hdiv,
        hstep k hk2]
      by_cases he : k % 2 = 0
      · simp [he, hmul]
      · have he1 : k % 2 = 1 := by omega
        simp [he1, hmul]

/-- Reusable binary square-and-multiply agreement bridge for any `powOp` satisfying the BGV/BFV
recurrence (used by both `BGV/CompareNative` and `BFV/CompareNative`). -/
theorem ctPowWithResidues_eq_of_rec {d q : ℕ}
    (oneCtRes : List ℕ × List ℕ) (oneCt : Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (mulOp : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (powOp : ℕ → Ciphertext d q) (ct : Ciphertext d q) (n : ℕ)
    (hone : oneCtRes = ctResidues oneCt)
    (hmul : 2 ≤ n → q ≠ 0 → ∀ c₁ c₂,
      mulRes (ctResidues c₁) (ctResidues c₂) = ctResidues (mulOp c₁ c₂))
    (hzero : 2 ≤ n → q = 0 → ∀ c₁ c₂, mulOp c₁ c₂ = 0)
    (h0 : powOp 0 = oneCt) (h1 : powOp 1 = ct)
    (hstep : ∀ k, 2 ≤ k → powOp k =
      if k % 2 = 0 then mulOp (powOp (k / 2)) (powOp (k / 2))
      else mulOp (mulOp (powOp (k / 2)) (powOp (k / 2))) ct) :
    ctPowWithResidues d q oneCtRes mulRes (ctResidues ct) n = ctResidues (powOp n) := by
  by_cases hqz : q = 0
  · subst hqz
    by_cases hn0 : n = 0
    · subst hn0
      simp [ctPowWithResidues, h0, hone]
    · by_cases hn1 : n = 1
      · subst hn1
        simp [ctPowWithResidues, h1]
      · have hn2 : 2 ≤ n := by omega
        simp only [ctPowWithResidues, ↓reduceIte, hn0, hn1, hstep n hn2]
        split_ifs <;> rw [hzero hn2 rfl, ctResidues_zero]
  · by_cases hn0 : n = 0
    · subst hn0
      simp [ctPowWithResidues, hqz, h0, hone]
    · have hn1 : 1 ≤ n := by omega
      have hne : n.bits.reverse ≠ [] := by
        rw [ne_eq, List.reverse_eq_nil_iff, Nat.bits_eq_nil]
        exact hn0
      cases hbr : n.bits.reverse with
      | nil => exact absurd hbr hne
      | cons _ rest =>
        have htail : n.bits.reverse.tail = rest := by
          rw [hbr]
          rfl
        have hn2 : 2 ≤ n ∨ n = 1 := by omega
        rcases hn2 with hn2 | rfl
        · rw [ctPowWithResidues, ite_eq_right hqz, hbr, ← htail]
          exact bits_reverse_foldl_eq mulRes mulOp powOp ct (hmul hn2 hqz) h1 hstep n hn1
        · simp [ctPowWithResidues, hqz, h1]

private theorem ctAdd_zero_rep_right {d : ℕ} {acc : List ℕ × List ℕ}
    (h1 : acc.1.length ≤ d) (h2 : acc.2.length ≤ d) :
    ctAddResidues 0 acc (List.replicate d 0, List.replicate d 0) = acc := by
  have haux (l : List ℕ) (hl : l.length ≤ d) :
      addResidues 0 l (List.replicate d 0) = l :=
    List.ext_getElem (by simp [addResidues, Nat.min_eq_left hl]) fun i hi _ => by
      simp [addResidues]
  exact Prod.ext (haux acc.1 h1) (haux acc.2 h2)

private theorem ctOddSum_q0_tail {d : ℕ} (oneCtRes : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (ct : List ℕ × List ℕ) (k : ℕ) (init : List ℕ × List ℕ)
    (h1 : init.1.length ≤ d) (h2 : init.2.length ≤ d) :
    (List.range k).foldl (fun acc j =>
      if scale (j + 1) = 0 then acc
      else ctAddResidues 0 acc (ctScalarMulResidues 0 (scale (j + 1))
        (ctPowWithResidues d 0 oneCtRes mulRes ct (2 * (j + 1) + 1)))) init = init := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    by_cases hs : scale (k + 1) = 0
    · simp [hs]
    · have h0 : ctPowWithResidues d 0 oneCtRes mulRes ct (2 * (k + 1) + 1) =
          (List.replicate d 0, List.replicate d 0) := by
        simp [ctPowWithResidues]
      have hsc : ctScalarMulResidues 0 (scale (k + 1))
          (List.replicate d 0, List.replicate d 0) =
          (List.replicate d 0, List.replicate d 0) := by
        simp [ctScalarMulResidues]
      rw [ite_eq_right hs, h0, hsc, ctAdd_zero_rep_right h1 h2]

/-- `ctPowWithResidues` collapses to `([], [])` at `d = 0` whenever `oneCt = ([], [])` and `mulRes`
always returns `([], [])`. -/
theorem ctPowWithResidues_d0 (q : ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : ∀ a c, mulRes a c = ([], [])) (n : ℕ) :
    ctPowWithResidues 0 q ([], []) mulRes ([], []) n = ([], []) := by
  dsimp only [ctPowWithResidues]
  by_cases hqz : q = 0
  · simp [hqz]
  · simp only [hqz, ↓reduceIte]
    cases n.bits.reverse with
    | nil => rfl
    | cons _ rest =>
      induction rest with
      | nil => rfl
      | cons bit _ ih =>
        simp only [List.foldl_cons, hmul]
        split_ifs <;> simpa [hmul] using ih

/-- `ctOddSumWithResidues` collapses to `([], [])` at `d = 0`. -/
theorem ctOddSumWithResidues_d0 (q : ℕ) (oneCtRes : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (ct : List ℕ × List ℕ) (n : ℕ) :
    ctOddSumWithResidues 0 q oneCtRes mulRes scale ct n = ([], []) := by
  suffices ∀ (l : List ℕ) acc, acc = ([], []) →
      l.foldl (fun a k => if scale k = 0 then a
        else ctAddResidues q a (ctScalarMulResidues q (scale k)
          (ctPowWithResidues 0 q oneCtRes mulRes ct (2 * k + 1)))) acc = ([], []) from
    this (List.range n) ([], []) rfl
  intro l
  induction l with
  | nil => exact fun _ ha => ha
  | cons _ _ ih =>
    exact fun _ ha => ih _ (by
      subst ha
      dsimp only
      split_ifs <;> simp [ctAddResidues, addResidues])

private theorem ctOddSum_q0_succ {d : ℕ} (oneCtRes : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (ct : List ℕ × List ℕ) (m : ℕ) :
    ctOddSumWithResidues d 0 oneCtRes mulRes scale ct (m + 1) =
      if scale 0 = 0 then (List.replicate d 0, List.replicate d 0)
      else ctAddResidues 0 (List.replicate d 0, List.replicate d 0)
        (ctScalarMulResidues 0 (scale 0) ct) := by
  rw [ctOddSumWithResidues, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hl : (if scale 0 = 0 then (List.replicate d 0, List.replicate d 0)
      else ctAddResidues 0 (List.replicate d 0, List.replicate d 0)
        (ctScalarMulResidues 0 (scale 0)
          (ctPowWithResidues d 0 oneCtRes mulRes ct 1))).1.length ≤ d ∧
      (if scale 0 = 0 then (List.replicate d 0, List.replicate d 0)
      else ctAddResidues 0 (List.replicate d 0, List.replicate d 0)
        (ctScalarMulResidues 0 (scale 0)
          (ctPowWithResidues d 0 oneCtRes mulRes ct 1))).2.length ≤ d := by
    split_ifs <;> simp [ctAddResidues, addResidues]
  rw [ctOddSum_q0_tail oneCtRes mulRes scale ct m _ hl.1 hl.2]
  simp [ctPowWithResidues]

private theorem ctOddSum_q0_eq {d q : ℕ} (hqz : q = 0) (oneCtRes : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (powOp oddSumOp : ℕ → Ciphertext d q) (ct : Ciphertext d q) (n : ℕ)
    (hq0 : ∀ k < n, scale k ≠ 0 → (k = 0 ∧ 0 ≤ scale 0) ∨ (1 ≤ k ∧ powOp (2 * k + 1) = 0))
    (hpow : ∀ k < n, scale k ≠ 0 →
      ctPowWithResidues d q oneCtRes mulRes (ctResidues ct) (2 * k + 1) =
        ctResidues (powOp (2 * k + 1)))
    (h0 : oddSumOp 0 = 0)
    (hsucc : ∀ k, oddSumOp (k + 1) =
      if scale k = 0 then oddSumOp k
      else materializeCiphertext (oddSumOp k + (scale k : ZMod q) • powOp (2 * k + 1))) :
    ctOddSumWithResidues d q oneCtRes mulRes scale (ctResidues ct) n =
      ctResidues (oddSumOp n) := by
  subst hqz
  cases n with
  | zero => simp [ctOddSumWithResidues, h0, ctResidues_zero]
  | succ m =>
    have hodd : ∀ k ≤ m, oddSumOp (k + 1) = oddSumOp 1 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [hsucc (k + 1), ih (Nat.le_of_succ_le hk)]
        by_cases hs : scale (k + 1) = 0
        · simp [hs]
        · rcases hq0 (k + 1) (by omega) hs with ⟨h, _⟩ | ⟨_, hpz⟩
          · omega
          · rw [ite_eq_right hs, hpz, materializeCiphertext_eq]
            exact Ciphertext.ext (by simp [Ciphertext.mask_add, Ciphertext.mask_smul])
              (by simp [Ciphertext.body_add, Ciphertext.body_smul])
    rw [hodd m (le_refl m), ctOddSum_q0_succ, hsucc 0, h0]
    by_cases hs : scale 0 = 0
    · simp [hs, ctResidues_zero]
    · have hsn : 0 ≤ scale 0 := (hq0 0 (by omega) hs).elim And.right (fun h => by omega)
      have hp1 : ctResidues ct = ctResidues (powOp 1) := by
        simpa [ctPowWithResidues] using hpow 0 (by omega) hs
      have haux (p : Negacyclic (ZMod 0) d) :
          addResidues 0 (List.replicate d 0)
            ((polyResidues p.coeffs).map fun r : ℕ => (scale 0 * (r : ℤ) % (0 : ℤ)).toNat) =
            polyResidues (((scale 0 : ZMod 0) • p) : Negacyclic (ZMod 0) d).coeffs :=
        List.ext_getElem (by simp [addResidues, polyResidues]) fun i hi _ => by
          have hid : i < d := by simpa [addResidues, polyResidues] using hi
          simp only [addResidues, polyResidues, List.getElem_map, List.getElem_ofFn,
            Negacyclic.coeffs_smul, Pi.smul_apply, List.getElem_zip, List.getElem_replicate]
          let z : ℤ := p.coeffs ⟨i, hid⟩
          change (0 + (scale 0 * ((p.coeffs ⟨i, hid⟩).val : ℤ) % 0).toNat) % 0 =
            Int.natAbs (scale 0 * z)
          rw [zero_add, Nat.mod_zero, Int.emod_zero,
            show (p.coeffs ⟨i, hid⟩).val = Int.natAbs z from rfl]
          cases hsc : scale 0 with
          | ofNat k =>
            rw [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]
            exact (Int.natAbs_mul (k : ℤ) z).symm
          | negSucc k => omega
      have hza : ∀ c : Ciphertext d 0, (0 : Ciphertext d 0) + c = c := fun _ =>
        Ciphertext.ext (by simp [Ciphertext.mask_add]) (by simp [Ciphertext.body_add])
      rw [ite_eq_right hs, ite_eq_right hs, materializeCiphertext_eq, hza, hp1,
        ctScalarMulResidues, ctAddResidues, ctResidues]
      exact Prod.ext (haux (powOp 1).mask) (haux (powOp 1).body)

/-- Reusable odd-power sum agreement bridge for any `oddSumOp` matching the BGV/BFV recurrence
(used by both `BGV/CompareNative` and `BFV/CompareNative`). -/
theorem ctOddSumWithResidues_eq_of_rec {d q : ℕ}
    (oneCtRes : List ℕ × List ℕ)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (scale : ℕ → ℤ) (powOp oddSumOp : ℕ → Ciphertext d q) (ct : Ciphertext d q) (n : ℕ)
    (hq0 : q = 0 → ∀ k < n, scale k ≠ 0 →
      (k = 0 ∧ 0 ≤ scale 0) ∨ (1 ≤ k ∧ powOp (2 * k + 1) = 0))
    (hpow : ∀ k < n, scale k ≠ 0 →
      ctPowWithResidues d q oneCtRes mulRes (ctResidues ct) (2 * k + 1) =
        ctResidues (powOp (2 * k + 1)))
    (h0 : oddSumOp 0 = 0)
    (hsucc : ∀ k, oddSumOp (k + 1) =
      if scale k = 0 then oddSumOp k
      else materializeCiphertext (oddSumOp k + (scale k : ZMod q) • powOp (2 * k + 1))) :
    ctOddSumWithResidues d q oneCtRes mulRes scale (ctResidues ct) n =
      ctResidues (oddSumOp n) := by
  by_cases hqz : q = 0
  · exact ctOddSum_q0_eq hqz oneCtRes mulRes scale powOp oddSumOp ct n (hq0 hqz) hpow h0 hsucc
  · let : NeZero q := ⟨hqz⟩
    induction n with
    | zero => simp [ctOddSumWithResidues, h0, ctResidues_zero]
    | succ n ih =>
      rw [ctOddSumWithResidues, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← ctOddSumWithResidues, ih (fun h => (hqz h).elim)
          (fun k hk => hpow k (Nat.lt_succ_of_lt hk)), hsucc n]
      by_cases hs : scale n = 0
      · simp [hs]
      · simp only [hs, ↓reduceIte, hpow n (Nat.lt_succ_self n) hs, ctScalarMulResidues_eq,
          ctAddResidues_eq, materializeCiphertext_eq]

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `inv2Residue` is computable in uniform polynomial time with binary `t`. -/
@[fun_prop]
theorem computableInPolyTime_inv2Residue {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun x => inv2Residue (t x)) enc encNat := by
  realize_ppt [inv2Residue]

/-- `signPolyCoeffResidues` is computable in uniform polynomial time with unary `t` and binary
`k`. -/
@[fun_prop]
theorem computableInPolyTime_signPolyCoeffResidues {α : Type} {enc : α ↪ List Bool}
    {t k : α → ℕ}
    (ht : ComputableInPolyTime t enc encUnary)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => signPolyCoeffResidues (t x) (k x)) enc encNat := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have hmin : ComputableInPolyTime (fun x => min (t x) (2 * k x + 1)) enc encUnary :=
    ComputableInPolyTime.binary_min_unary' ht (by realize_ppt)
  have hch : ComputableInPolyTime
      (fun x => (t x - 1).choose (min (t x) (2 * k x + 1)) % t x) enc encNat := by
    have hbin := ComputableInPolyTime.binary_choose'
      (by realize_ppt : ComputableInPolyTime (fun x => t x - 1) enc encUnary) hmin
    realize_ppt
  have hs : ComputableInPolyTime
      (fun x => (List.range ((t x - 1) / 2)).foldl
        (fun acc j => (acc + powMod (t x) (j + 1) (t x - 2 - 2 * k x)) % t x) 0) enc encNat :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encProd encNat encNat) (encA := encUnary) (encB := encNat)
      (par := fun x => (t x, t x - 2 - 2 * k x))
      (list := fun x => List.range ((t x - 1) / 2)) (init := fun _ => 0)
      (step := fun p acc j => (acc + powMod p.1 (j + 1) p.2) % p.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by
        let encS := encProd (encProd (encProd encNat encNat) encNat) encUnary
        have hpm := computableInPolyTime_powMod (input := encS)
          (by realize_ppt : ComputableInPolyTime (fun s : ((ℕ × ℕ) × ℕ) × ℕ => s.1.1.1) encS
            encNat)
          (by realize_ppt : ComputableInPolyTime (fun s : ((ℕ × ℕ) × ℕ) × ℕ => s.2 + 1) encS
            encNat)
          (by realize_ppt : ComputableInPolyTime (fun s : ((ℕ × ℕ) × ℕ) × ℕ => s.1.1.2) encS
            encNat)
        realize_ppt)
      (fun x acc => acc ≤ t x) (fun _ => Nat.zero_le _)
      (fun x _ _ hmem _ => by
        by_cases hx : t x = 0
        · simp [hx] at hmem
        · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hx)).le)
      htBin.polyBounded_length (fun _ _ h => length_encNat_mono h)
  refine (by realize_ppt : ComputableInPolyTime (fun x =>
      2 * ((List.range ((t x - 1) / 2)).foldl
        (fun acc j => (acc + powMod (t x) (j + 1) (t x - 2 - 2 * k x)) % t x) 0) *
      ((t x - 1).choose (min (t x) (2 * k x + 1)) % t x) % t x) enc encNat).of_enc_eq fun x => ?_
  by_cases hx : t x = 0
  · simp [signPolyCoeffResidues, hx]
  · congr 1
    by_cases hlt : 2 * k x + 1 ≤ t x
    · simp [signPolyCoeffResidues, Nat.min_eq_right hlt]
    · simp [signPolyCoeffResidues, Nat.min_eq_left (by omega : t x ≤ 2 * k x + 1),
        Nat.choose_eq_zero_of_lt (by omega : t x - 1 < t x),
        Nat.choose_eq_zero_of_lt (by omega : t x - 1 < 2 * k x + 1)]

private theorem ctPow_step_polyTime {α : Type} {enc : α ↪ List Bool}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues) :
    ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        if s.1.1.1.2 = 0 then s.1.2
        else let sq := mulRes s.1.1.1.1 s.1.2 s.1.2
          if s.2 then mulRes s.1.1.1.1 sq s.1.1.2 else sq)
      (encProd (encProd (encProd (encProd enc encNat) encCtResidues) encCtResidues) encBool)
      encCtResidues := by
  let encS := encProd (encProd (encProd (encProd enc encNat) encCtResidues) encCtResidues) encBool
  have hsq : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        mulRes s.1.1.1.1 s.1.2 s.1.2) encS encCtResidues :=
    hmul.comp (by realize_ppt : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        ⟨s.1.1.1.1, s.1.2, s.1.2⟩) encS (encCtBinOpArgs α enc))
  have hmc : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        mulRes s.1.1.1.1 (mulRes s.1.1.1.1 s.1.2 s.1.2) s.1.1.2) encS encCtResidues :=
    hmul.comp (by realize_ppt : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        ⟨s.1.1.1.1, mulRes s.1.1.1.1 s.1.2 s.1.2, s.1.1.2⟩)
      encS (encCtBinOpArgs α enc))
  have hbr : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
        if s.2 = true then mulRes s.1.1.1.1 (mulRes s.1.1.1.1 s.1.2 s.1.2) s.1.1.2
        else mulRes s.1.1.1.1 s.1.2 s.1.2) encS encCtResidues :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.snd (encProd (encProd (encProd enc encNat) encCtResidues) encCtResidues)
        encBool) hmc hsq
  exact (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
    (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool =>
      decide (s.1.1.1.2 = 0)) encS encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun s : (((α × ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Bool => s.1.2)
      encS encCtResidues) hbr).of_enc_eq
    fun s => by by_cases hqz : s.1.1.1.2 = 0 <;> simp [hqz]

/-- `ctPowWithResidues` is computable in uniform polynomial time with unary `d`, binary `q` and `n`,
and any polynomial-time multiplier `mulRes` satisfying ciphertext bounds when `q x ≠ 0`. -/
@[fun_prop]
theorem computableInPolyTime_ctPowWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {oneCt ct : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hn : ComputableInPolyTime n enc encNat)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun x => ctPowWithResidues (d x) (q x) (oneCt x) (mulRes x) (ct x) (n x))
      enc encCtResidues := by
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd enc encNat) encCtResidues) (encA := encBool) (encB := encCtResidues)
    (par := fun x => ((x, q x), ct x)) (list := fun x => (n x).bits.reverse.tail) (init := ct)
    (step := fun p acc bit =>
      if p.1.2 = 0 then acc
      else
        let sq := mulRes p.1.1 acc acc
        if bit then mulRes p.1.1 sq p.2 else sq)
    (((by realize_ppt : ComputableInPolyTime (fun x => x) enc enc).prod hq).prod hct)
    (by realize_ppt) hct (ctPow_step_polyTime hmul)
    (fun x acc => acc = ct x ∨ (acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)))
    (fun _ => Or.inl rfl)
    (fun x acc bit _ hinv => by
      by_cases hqz : q x = 0
      · simpa [hqz] using hinv
      · exact Or.inr (by
          dsimp only
          rw [ite_eq_right hqz]
          cases bit <;> exact hmul_bd x _ _ hqz))
    (size := fun x =>
      (encCtResidues (ct x)).length + (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1))
    (by
      have hdB : PolyBounded (fun x => (enc x).length) d := by
        simpa [encUnary_apply] using hd.polyBounded_length
      growth_poly [hdB, hq.polyBounded_length, hct.polyBounded_length])
    (fun x acc hinv => hinv.elim (fun h => h ▸ Nat.le_add_right _ _)
      fun hbd => (encCtResidues_length_le_of_bounds (d x) (q x) acc hbd).trans
        (Nat.le_add_left _ _))
  have hnz := ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (n x = 0)) enc encBool) hone hfold
  have hz := ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (n x = 0)) enc encBool) hone
    (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (n x = 1)) enc encBool) hct (by realize_ppt : ComputableInPolyTime
        (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues))
  exact (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (q x = 0)) enc encBool) hz hnz).of_enc_eq fun x => by
    by_cases hqz : q x = 0
    · by_cases hn0 : n x = 0 <;> by_cases hn1 : n x = 1 <;>
        simp [ctPowWithResidues, hqz, hn0, hn1]
    · by_cases hn0 : n x = 0
      · simp [ctPowWithResidues, hqz, hn0]
      · cases hbr : (n x).bits.reverse with
        | nil =>
          exact absurd (Nat.bits_eq_nil.mp (List.reverse_eq_nil_iff.mp hbr)) hn0
        | cons _ rest =>
          simp only [ctPowWithResidues, hqz, hn0, decide_false, Bool.false_eq_true, ↓reduceIte,
            hbr, List.tail_cons]

/-- `ctEqWithResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `t`,
`oneCt`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_ctEqWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q t : α → ℕ} {oneCt ctA ctB : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (ht : ComputableInPolyTime t enc encNat)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun x => ctEqWithResidues (d x) (q x) (oneCt x) (mulRes x) (t x) (ctA x) (ctB x))
      enc encCtResidues := by
  have hdiff := computableInPolyTime_ctSubResidues hq hA hB
  have hpow := computableInPolyTime_ctPowWithResidues hd hq hone hdiff
    (by realize_ppt : ComputableInPolyTime (fun x => t x - 1) enc encNat) hmul hmul_bd
  exact computableInPolyTime_ctSubResidues hq hone hpow

/-- `ctSelectWithResidues` is computable in uniform polynomial time with binary `q`, `ctC`, `ctX`,
and `ctY`. -/
@[fun_prop]
theorem computableInPolyTime_ctSelectWithResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ctC ctX ctY : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hC : ComputableInPolyTime ctC enc encCtResidues)
    (hX : ComputableInPolyTime ctX enc encCtResidues)
    (hY : ComputableInPolyTime ctY enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues) :
    ComputableInPolyTime
      (fun x => ctSelectWithResidues (q x) (mulRes x) (ctC x) (ctX x) (ctY x))
      enc encCtResidues := by
  have hdiff := computableInPolyTime_ctSubResidues hq hX hY
  exact computableInPolyTime_ctAddResidues hq hY
    (hmul.comp (by realize_ppt : ComputableInPolyTime
      (fun x => ⟨x, ctC x, ctSubResidues (q x) (ctX x) (ctY x)⟩) enc (encCtBinOpArgs α enc)))

private theorem ctOddSum_step_polyTime {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {oneCt ct : α → List ℕ × List ℕ} {scale : α → ℕ → ℤ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (hscale : ComputableInPolyTime (fun p : α × ℕ => scale p.1 p.2) (encProd enc encUnary)
      encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun s : (α × (List ℕ × List ℕ)) × ℕ =>
        let sk := scale s.1.1 s.2
        if q s.1.1 = 0 ∨ sk = 0 then s.1.2
        else ctAddResidues (q s.1.1) s.1.2
          (ctScalarMulResidues (q s.1.1) sk
            (ctPowWithResidues (d s.1.1) (q s.1.1) (oneCt s.1.1) (mulRes s.1.1)
              (ct s.1.1) (2 * s.2 + 1))))
      (encProd (encProd enc encCtResidues) encUnary) encCtResidues := by
  let encS := encProd (encProd enc encCtResidues) encUnary
  have hx : ComputableInPolyTime (fun s : (α × (List ℕ × List ℕ)) × ℕ => s.1.1) encS enc := by
    realize_ppt
  have hsk := hscale.comp (hx.prod (ComputableInPolyTime.snd _ _))
  have hpow := computableInPolyTime_ctPowWithResidues (enc := encS)
    (hd.comp hx) (hq.comp hx) (hone.comp hx) (hct.comp hx)
    (by realize_ppt : ComputableInPolyTime
      (fun s : (α × (List ℕ × List ℕ)) × ℕ => 2 * s.2 + 1) encS encNat)
    (hmul.comp (by realize_ppt : ComputableInPolyTime
      (fun p : CtBinOpArgs ((α × (List ℕ × List ℕ)) × ℕ) => ⟨p.params.1.1, p.lhs, p.rhs⟩)
      (encCtBinOpArgs _ encS) (encCtBinOpArgs α enc))) (fun s => hmul_bd s.1.1)
  have hacc : ComputableInPolyTime (fun s : (α × (List ℕ × List ℕ)) × ℕ => s.1.2)
      encS encCtResidues := by realize_ppt
  have hadd := computableInPolyTime_ctAddResidues (hq.comp hx) hacc
    (computableInPolyTime_ctScalarMulResidues (hq.comp hx) hsk hpow)
  have hskip := ComputableInPolyTime.ite
    (ComputableInPolyTime.decide_eq' hsk (by realize_ppt : ComputableInPolyTime
      (fun _ => (0 : ℤ)) encS encIntBin)) hacc hadd
  exact (ComputableInPolyTime.ite
    (ComputableInPolyTime.decide_eq' (hq.comp hx) (by realize_ppt : ComputableInPolyTime
      (fun _ => (0 : ℕ)) encS encNat)) hacc hskip).of_enc_eq fun s => by
      by_cases hqz : q s.1.1 = 0 <;> by_cases hs : scale s.1.1 s.2 = 0 <;> simp [hqz, hs]

/-- `ctOddSumWithResidues` is computable in uniform polynomial time with unary `d` and `n`, and
binary `q`, `oneCt`, `scale`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ctOddSumWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {oneCt ct : α → List ℕ × List ℕ} {scale : α → ℕ → ℤ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (hscale : ComputableInPolyTime (fun p : α × ℕ => scale p.1 p.2) (encProd enc encUnary)
      encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hn : ComputableInPolyTime n enc encUnary)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun x => ctOddSumWithResidues (d x) (q x) (oneCt x) (mulRes x) (scale x) (ct x) (n x))
      enc encCtResidues := by
  let zeroCt (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
  have hzero : ComputableInPolyTime zeroCt enc encCtResidues := by realize_ppt
  have hsc0 : ComputableInPolyTime (fun x => scale x 0) enc encIntBin :=
    hscale.comp (by realize_ppt : ComputableInPolyTime (fun x => (x, 0)) enc (encProd enc encUnary))
  have hq0Out := ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (n x = 0)) enc encBool) hzero
    (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hsc0
        (by realize_ppt : ComputableInPolyTime (fun _ => (0 : ℤ)) enc encIntBin)) hzero
      (computableInPolyTime_ctAddResidues hq hzero
        (computableInPolyTime_ctScalarMulResidues hq hsc0 hct)))
  have hmem0 (x : α) (r : ℕ) (hr : r ∈ List.replicate (d x) 0) :
      r < if q x = 0 then 1 else q x := by
    rw [List.eq_of_mem_replicate hr]
    split_ifs <;> omega
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := enc) (encA := encUnary)
    (encB := encCtResidues) (par := id) (list := fun x => List.range (n x)) (init := zeroCt)
    (step := fun x acc k =>
      if q x = 0 ∨ scale x k = 0 then acc
      else ctAddResidues (q x) acc (ctScalarMulResidues (q x) (scale x k)
        (ctPowWithResidues (d x) (q x) (oneCt x) (mulRes x) (ct x) (2 * k + 1))))
    (by realize_ppt) (by realize_ppt) hzero
    (ctOddSum_step_polyTime hd hq hone hscale hct hmul hmul_bd)
    (fun x acc => acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < (if q x = 0 then 1 else q x)) ∧
      (∀ r ∈ acc.2, r < (if q x = 0 then 1 else q x)))
    (fun x => ⟨by simp [zeroCt], by simp [zeroCt], hmem0 x, hmem0 x⟩)
    (fun x acc k _ hinv => by
      by_cases hc : q x = 0 ∨ scale x k = 0
      · simpa [hc] using hinv
      · have hne : q x ≠ 0 := fun h => hc (Or.inl h)
        have hbd := ctAddResidues_bounds (d x) (q x) (fun _ => hne) acc
          (ctScalarMulResidues (q x) (scale x k)
            (ctPowWithResidues (d x) (q x) (oneCt x) (mulRes x) (ct x) (2 * k + 1)))
          ⟨hinv.1, hinv.2.1⟩
        dsimp only [id]
        rw [ite_eq_right hc]
        simp only [hne, ↓reduceIte]
        exact hbd)
    (size := fun x => 3 * (d x * (2 * ((encNat (q x)).length + 1) + 1)) + 1)
    (by
      have hdB : PolyBounded (fun x => (enc x).length) d := by
        simpa [encUnary_apply] using hd.polyBounded_length
      growth_poly [hdB, hq.polyBounded_length])
    (fun x acc hinv => by
      have hqlen : (encNat (if q x = 0 then 1 else q x)).length ≤ (encNat (q x)).length + 1 := by
        by_cases hqz : q x = 0 <;> simp [hqz, encNat_apply]
      exact (encCtResidues_length_le_of_bounds (d x) (if q x = 0 then 1 else q x) acc hinv).trans
        (by nlinarith [Nat.zero_le (d x)]))
  exact (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => decide (q x = 0)) enc encBool) hq0Out hfold).of_enc_eq fun x => by
    by_cases hqz : q x = 0
    · cases n x with
      | zero => simp [hqz, ctOddSumWithResidues, zeroCt]
      | succ _ =>
        simp only [hqz, decide_true, ↓reduceIte, Nat.succ_ne_zero, decide_false,
          Bool.false_eq_true, ctOddSum_q0_succ, zeroCt, decide_eq_true_eq]
    · simp [hqz, ctOddSumWithResidues, zeroCt]

/-- `ctSignWithResidues` is computable in uniform polynomial time with unary `d` and `t`, and
binary `q`, `oneCt`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ctSignWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q t : α → ℕ} {oneCt ct : α → List ℕ × List ℕ} {scaleOf : α → ℕ → ℤ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (ht : ComputableInPolyTime t enc encUnary)
    (hscale : ComputableInPolyTime (fun p : α × ℕ => scaleOf p.1 p.2) (encProd enc encNat)
      encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun x => ctSignWithResidues (d x) (q x) (oneCt x) (mulRes x) (t x) (scaleOf x) (ct x))
      enc encCtResidues := by
  have hsc : ComputableInPolyTime (fun p : α × ℕ => scaleOf p.1 (signPolyCoeffResidues (t p.1) p.2))
      (encProd enc encUnary) encIntBin :=
    hscale.comp ((ComputableInPolyTime.fst enc encUnary).prod
      (computableInPolyTime_signPolyCoeffResidues (ht.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))))
  exact computableInPolyTime_ctOddSumWithResidues hd hq hone hsc hct (by realize_ppt) hmul hmul_bd

/-- `ctLtWithResidues` is computable in uniform polynomial time with unary `d` and `t`, and binary
`q`, `oneCt`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_ctLtWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q t : α → ℕ} {oneCt ctA ctB : α → List ℕ × List ℕ} {scaleOf : α → ℕ → ℤ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hone : ComputableInPolyTime oneCt enc encCtResidues)
    (ht : ComputableInPolyTime t enc encUnary)
    (hscale : ComputableInPolyTime (fun p : α × ℕ => scaleOf p.1 p.2) (encProd enc encNat)
      encIntBin)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : CtBinOpArgs α => mulRes p.params p.lhs p.rhs)
      (encCtBinOpArgs α enc) encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ r ∈ (mulRes x c₁ c₂).1, r < q x) ∧ (∀ r ∈ (mulRes x c₁ c₂).2, r < q x)) :
    ComputableInPolyTime
      (fun x => ctLtWithResidues (d x) (q x) (oneCt x) (mulRes x) (t x) (scaleOf x) (ctA x) (ctB x))
      enc encCtResidues := by
  have hdiff := computableInPolyTime_ctSubResidues hq hB hA
  have hsign := computableInPolyTime_ctSignWithResidues hd hq hone ht hscale hdiff hmul hmul_bd
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have hpow := computableInPolyTime_ctPowWithResidues hd hq hone hdiff
    (by realize_ppt : ComputableInPolyTime (fun x => t x - 1) enc encNat) hmul hmul_bd
  have hsum := computableInPolyTime_ctAddResidues hq hsign hpow
  have hinv2 := hscale.comp ((by realize_ppt : ComputableInPolyTime (fun x => x) enc enc).prod
    (computableInPolyTime_inv2Residue htBin))
  exact computableInPolyTime_ctScalarMulResidues hq hinv2 hsum

end Cslib.Crypto.RLWE
