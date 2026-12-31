/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.Compare.Native
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for BGV Homomorphic Comparison

Provides full-input polynomial-time native `List ℕ` realizations, exact agreement lemmas with
`CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean`, and uniform `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses for BGV homomorphic exponentiation, equality,
selection, odd-power polynomial summation, sign, and strict half-range less-than over
`R_q = ℤ_q[X] / (X^d + 1)` (background: [BrakerskiGentryVaikuntanathan2014],
[GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Native BGV comparison operations** (`bgvPowResidues`, `bgvEqResidues`, `bgvSelectResidues`,
   `bgvOddSumResidues`, `bgvSignResidues`, `bgvLtResidues`): instantiate the shared combinators of
   `CslibFrontier/Crypto/Computational/RLWE/Compare/Native.lean` with `mulRelinResidues`, the
   canonical unit ciphertext
   `(List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)`, and centered
   scalar scaling `valMinAbsResidue t`.
2. **Exact agreement lemmas**: prove agreement with `BGV.bgvPow`, `BGV.bgvEq`, `BGV.bgvSelect`,
   `BGV.bgvOddSum`, `BGV.bgvSign`, and `BGV.bgvLt` under the stated `q = 0` and `t = 0` guards
   (discharging `Compare.Native`'s recursion bridges directly).
3. **Uniform polynomial-time certificates**: `@[fun_prop]` `ComputableInPolyTime` theorems reusing
   `relinResidues_bounds` (with no contravariant `hmul_bd` premise on public theorems).

## Scope

`d` is unary in all six operations; `n` is binary in `bgvPowResidues` and unary in
`bgvOddSumResidues` (which folds over `n` terms); `t` is binary in `bgvEqResidues` and
`bgvOddSumResidues`, and unary in `bgvSignResidues` and `bgvLtResidues` (matching
`signPolyCoeffResidues`). Noise bounds, decryption correctness, and SIMD batching live in
`CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean`.

No `CslibFrontierResults/` entry is claimed by this module alone; its operations are consumed by
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/EndToEndNative.lean` and registered in
`CslibFrontierResults.Entries.PackedFHEEndToEndNative` (`packed-fhe-end-to-end-native`).

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvPowResidues`, `Cslib.Crypto.RLWE.BGV.bgvEqResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvSelectResidues`, `Cslib.Crypto.RLWE.BGV.bgvOddSumResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvSignResidues`, `Cslib.Crypto.RLWE.BGV.bgvLtResidues`: native BGV
  comparison operations.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvPowResidues_eq`, `Cslib.Crypto.RLWE.BGV.bgvEqResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvSelectResidues_eq`, `Cslib.Crypto.RLWE.BGV.bgvOddSumResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvSignResidues_eq`, `Cslib.Crypto.RLWE.BGV.bgvLtResidues_eq`: exact
  agreement with `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` under the stated
  `q = 0` and `t = 0` guards.
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvPowResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEqResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvSelectResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvOddSumResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvSignResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvLtResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open Turing.MultiTapeTM

/-! ### 1. Native BGV Comparison Operations -/

/-- Native BGV binary square-and-multiply exponentiation over `encCtResidues`. -/
@[expose] def bgvPowResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  ctPowWithResidues d q
    (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    (mulRelinResidues d q b ℓ rlk) ct n

/-- Native BGV homomorphic equality `1 - (ctA - ctB) ^ (t - 1)`. -/
@[expose] def bgvEqResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctEqWithResidues d q
    (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    (mulRelinResidues d q b ℓ rlk) t ctA ctB

/-- Native BGV homomorphic selection `ctY + ctC * (ctX - ctY)`. -/
@[expose] def bgvSelectResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctC ctX ctY : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctSelectWithResidues q (mulRelinResidues d q b ℓ rlk) ctC ctX ctY

/-- Native BGV odd-power polynomial sum scaled by centered representatives `valMinAbsResidue t`. -/
@[expose] def bgvOddSumResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (c : ℕ → ℕ) (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  ctOddSumWithResidues d q
    (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    (mulRelinResidues d q b ℓ rlk) (fun k => valMinAbsResidue t (c k)) ct n

/-- Native BGV homomorphic sign evaluation over `encCtResidues`. -/
@[expose] def bgvSignResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctSignWithResidues d q
    (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    (mulRelinResidues d q b ℓ rlk) t (valMinAbsResidue t) ct

/-- Native BGV homomorphic half-range strict less-than evaluation over `encCtResidues`. -/
@[expose] def bgvLtResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctLtWithResidues d q
    (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    (mulRelinResidues d q b ℓ rlk) t (valMinAbsResidue t) ctA ctB

/-! ### 2. Exact Agreement Lemmas -/

private theorem bgvPow_step {d q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (k : ℕ) (hk : 2 ≤ k) :
    bgvPow b ℓ rlk ct k =
      if k % 2 = 0 then
        materializeCiphertext (mulRelin b ℓ rlk (bgvPow b ℓ rlk ct (k / 2))
          (bgvPow b ℓ rlk ct (k / 2)))
      else
        materializeCiphertext (mulRelin b ℓ rlk
          (materializeCiphertext (mulRelin b ℓ rlk (bgvPow b ℓ rlk ct (k / 2))
            (bgvPow b ℓ rlk ct (k / 2)))) ct) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bgvPow]

private theorem mulRelinResidues_d0 (q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (a c : List ℕ × List ℕ) : mulRelinResidues 0 q b ℓ rlk a c = ([], []) := by
  simp [mulRelinResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
    ctTensorResidues, negacyclicMulResidues, padResidues, polyDecompResidues,
    negacyclicInnerResidues, addResidues]
  rfl

/-- `bgvPowResidues` agrees with `BGV.bgvPow` whenever `d ≠ 0 → 2 ≤ n → 0 < q`. -/
theorem bgvPowResidues_eq {d q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) (n : ℕ)
    (hq : d ≠ 0 → 2 ≤ n → 0 < q) :
    bgvPowResidues d q b ℓ (kskResidues rlk) (ctResidues ct) n =
      ctResidues (bgvPow b ℓ rlk ct n) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bgvPowResidues, ctPowWithResidues_d0 q _ (mulRelinResidues_d0 q b ℓ (kskResidues rlk)),
      ctResidues, polyResidues]
  · exact ctPowWithResidues_eq_of_rec
      (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
      ⟨0, 1⟩ (mulRelinResidues d q b ℓ (kskResidues rlk))
      (fun c₁ c₂ => materializeCiphertext (mulRelin b ℓ rlk c₁ c₂))
      (bgvPow b ℓ rlk ct) ct n (by simpa [hd0] using (ctResidues_one (q := q) hd0).symm)
      (fun hn2 _ c₁ c₂ => by
        let : NeZero q := ⟨(hq hd0 hn2).ne'⟩
        rw [mulRelinResidues_eq, materializeCiphertext_eq])
      (fun hn2 hqz => by
        have := hq hd0 hn2
        omega)
      (by rw [bgvPow]) (by rw [bgvPow]) (bgvPow_step rlk ct)

/-- `bgvEqResidues` agrees with `BGV.bgvEq` whenever `d ≠ 0 → 2 ≤ t → 0 < q`. -/
theorem bgvEqResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q)
    (hq : d ≠ 0 → 2 ≤ t → 0 < q) :
    bgvEqResidues d t q b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bgvEq t b ℓ rlk ctA ctB) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bgvEqResidues, ctEqWithResidues, ctSubResidues, subResidues, ctResidues, polyResidues]
  · by_cases ht2 : 2 ≤ t
    · let : NeZero q := ⟨(hq hd0 ht2).ne'⟩
      have hone : (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0) =
          ctResidues (⟨0, 1⟩ : Ciphertext d q) := by
        simpa [hd0] using (ctResidues_one (q := q) hd0).symm
      rw [bgvEqResidues, ctEqWithResidues, ctSubResidues_eq,
        show ctResidues (ctA - ctB) = ctResidues (materializeCiphertext (ctA - ctB)) by
          rw [materializeCiphertext_eq],
        ← bgvPowResidues, bgvPowResidues_eq rlk _ (t - 1) (fun _ _ => hq hd0 ht2),
        hone, ctSubResidues_eq]
      dsimp only [bgvEq]
      rw [materializeCiphertext_eq, materializeCiphertext_eq]
    · have ht0 : t - 1 = 0 := by omega
      have hsub0 (l : List ℕ) : subResidues q l l = List.replicate l.length 0 :=
        List.ext_getElem (by simp [subResidues]) fun i hi _ => by
          simp [subResidues]
      rw [bgvEqResidues, ctEqWithResidues, ht0, ctPowWithResidues]
      by_cases hqz : q = 0
      · subst hqz
        dsimp only [bgvEq]
        rw [ht0, bgvPow.eq_1, materializeCiphertext_eq,
          show (⟨0, 1⟩ : Ciphertext d 0) - ⟨0, 1⟩ = 0 from
            Ciphertext.ext (sub_self _) (sub_self _), ctResidues_zero]
        simp only [↓reduceIte, ctSubResidues, hsub0]
        refine Prod.ext ?_ ?_
        · simp
        · simp [hd0]
          omega
      · let : NeZero q := ⟨hqz⟩
        have hone :
            (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0) =
            ctResidues (⟨0, 1⟩ : Ciphertext d q) := by
          simpa [hd0] using (ctResidues_one (q := q) hd0).symm
        dsimp only [bgvEq]
        rw [ht0, bgvPow.eq_1, ite_eq_right hqz, show Nat.bits 0 = [] from rfl, List.reverse_nil,
          hone, ctSubResidues_eq,
          materializeCiphertext_eq,
          show (⟨0, 1⟩ : Ciphertext d q) - ⟨0, 1⟩ = 0 from
            Ciphertext.ext (sub_self _) (sub_self _)]

/-- `bgvSelectResidues` agrees with `BGV.bgvSelect` whenever `d ≠ 0 → 0 < q`. -/
theorem bgvSelectResidues_eq {d q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ)
    (ctC ctX ctY : Ciphertext d q) (hq : d ≠ 0 → 0 < q) :
    bgvSelectResidues d q b ℓ (kskResidues rlk) (ctResidues ctC) (ctResidues ctX)
        (ctResidues ctY) = ctResidues (bgvSelect b ℓ rlk ctC ctX ctY) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bgvSelectResidues, ctSelectWithResidues, ctAddResidues, addResidues,
      ctResidues, polyResidues]
  · let : NeZero q := ⟨(hq hd0).ne'⟩
    rw [bgvSelectResidues, ctSelectWithResidues, ctSubResidues_eq, mulRelinResidues_eq,
      ctAddResidues_eq, bgvSelect, materializeCiphertext_eq, materializeCiphertext_eq]

/-- `bgvOddSumResidues` agrees with `BGV.bgvOddSum` under the stated `q = 0` and `t = 0` guards:
`q > 0` is needed only when `d ≠ 0` and some `k < n` has `c k ≠ 0` with `1 ≤ k` or
`(c k).valMinAbs < 0`, and when `d ≠ 0` and `t = 0` each active coefficient must satisfy
`((c k).val : ZMod q) = ((c k).valMinAbs : ZMod q)`. -/
theorem bgvOddSumResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (c : ℕ → ZMod t)
    (ct : Ciphertext d q) (n : ℕ)
    (ht : d ≠ 0 → t = 0 → ∀ k < n, ((c k).val : ZMod q) = ((c k).valMinAbs : ZMod q))
    (hq : d ≠ 0 → (∃ k < n, c k ≠ 0 ∧ (1 ≤ k ∨ (c k).valMinAbs < 0)) → 0 < q) :
    bgvOddSumResidues d t q b ℓ (kskResidues rlk) (fun k => (c k).val) (ctResidues ct) n =
      ctResidues (bgvOddSum t b ℓ rlk c ct n) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bgvOddSumResidues, ctOddSumWithResidues_d0, ctResidues, polyResidues]
  · let one := (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
    let mul := mulRelinResidues d q b ℓ (kskResidues rlk)
    let sc (k : ℕ) : ℤ := if k < n then valMinAbsResidue t (c k).val else 0
    have hval0 (z : ZMod 0) : valMinAbsResidue 0 z.val = (z.val : ℤ) := valMinAbsResidue_eq 0 _
    have hsc0 (k : ℕ) (hk : k < n) : sc k = 0 ↔ c k = 0 := by
      cases t with
      | zero => simp [sc, hk, hval0]
      | succ _ => simp [sc, hk, valMinAbsResidue_val, ZMod.valMinAbs_eq_zero]
    have hsc_cast (k : ℕ) (hk : k < n) : ((sc k : ℤ) : ZMod q) = ((c k).valMinAbs : ZMod q) := by
      cases t with
      | zero => simpa [sc, hk, hval0] using ht hd0 rfl k hk
      | succ _ => simp [sc, hk, valMinAbsResidue_val]
    have hfold_eq : ctOddSumWithResidues d q one mul (fun k => valMinAbsResidue t (c k).val)
        (ctResidues ct) n = ctOddSumWithResidues d q one mul sc (ctResidues ct) n := by
      let step (f : ℕ → ℤ) (a : List ℕ × List ℕ) (k : ℕ) := if f k = 0 then a
        else ctAddResidues q a (ctScalarMulResidues q (f k)
          (ctPowWithResidues d q one mul (ctResidues ct) (2 * k + 1)))
      have hcongr (l : List ℕ) (acc) (hl : ∀ k ∈ l, k < n) :
          l.foldl (step fun k => valMinAbsResidue t (c k).val) acc = l.foldl (step sc) acc := by
        induction l generalizing acc with
        | nil => rfl
        | cons x _ ih =>
          simp only [List.foldl_cons, step, sc, hl x List.mem_cons_self, ↓reduceIte]
          exact ih _ fun k hk => hl k (List.mem_cons_of_mem x hk)
      exact hcongr (List.range n) _ fun _ hk => List.mem_range.mp hk
    rw [bgvOddSumResidues, hfold_eq]
    refine (ctOddSumWithResidues_eq_of_rec one mul sc (bgvPow b ℓ rlk ct)
      (fun k => bgvOddSum t b ℓ rlk c ct (min k n)) ct n
      (fun _ k hk hs => by
        have hcne : c k ≠ 0 := fun h => hs ((hsc0 k hk).mpr h)
        by_cases hk1 : 1 ≤ k
        · exact absurd (hq hd0 ⟨k, hk, hcne, Or.inl hk1⟩) (by omega)
        · have hk0 : k = 0 := by omega
          subst hk0
          by_cases hneg : (c 0).valMinAbs < 0
          · exact absurd (hq hd0 ⟨0, hk, hcne, Or.inr hneg⟩) (by omega)
          · refine Or.inl ⟨rfl, ?_⟩
            cases t with
            | zero => simp [sc, hk, hval0]
            | succ _ =>
              simp only [sc, hk, ↓reduceIte, valMinAbsResidue_val]
              omega)
      (fun k hk hs => bgvPowResidues_eq rlk ct (2 * k + 1)
        (fun _ _ => hq hd0 ⟨k, hk, fun h => hs ((hsc0 k hk).mpr h), Or.inl (by omega)⟩))
      (by rw [Nat.zero_min, bgvOddSum]) (fun k => by
        by_cases hkn : k < n
        · rw [show min (k + 1) n = k + 1 by omega, show min k n = k by omega, bgvOddSum,
            bgvScalarMul, materializeCiphertext_eq]
          by_cases hcz : c k = 0
          · simp [hcz, (hsc0 k hkn).mpr hcz]
          · have hsz : sc k ≠ 0 := fun h => hcz ((hsc0 k hkn).mp h)
            simp only [hcz, hsz, ↓reduceIte, hsc_cast k hkn, materializeCiphertext_eq]
        · simp [sc, hkn, show min (k + 1) n = n by omega, show min k n = n by omega])).trans
      (by simp)

/-- `bgvSignResidues` agrees with `BGV.bgvSign` whenever `d ≠ 0 → (∃ k < (t - 1) / 2,
signPolyCoeff t k ≠ 0 ∧ (1 ≤ k ∨ (signPolyCoeff t k).valMinAbs < 0)) → 0 < q`. -/
theorem bgvSignResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (hq : d ≠ 0 →
      (∃ k < (t - 1) / 2, signPolyCoeff t k ≠ 0 ∧ (1 ≤ k ∨ (signPolyCoeff t k).valMinAbs < 0)) →
      0 < q) :
    bgvSignResidues d t q b ℓ (kskResidues rlk) (ctResidues ct) =
      ctResidues (bgvSign t b ℓ rlk ct) := by
  have hfun : (fun k => valMinAbsResidue t (signPolyCoeffResidues t k)) =
      (fun k => valMinAbsResidue t (signPolyCoeff t k).val) :=
    funext fun k => by rw [signPolyCoeffResidues_eq]
  rw [bgvSignResidues, ctSignWithResidues, hfun, bgvSign]
  exact bgvOddSumResidues_eq rlk (signPolyCoeff t) ct ((t - 1) / 2)
    (fun _ ht0 k hk => by simp [ht0] at hk) hq

private theorem bgvLtResidues_eq_small {d t q b ℓ : ℕ} (hd0 : d ≠ 0) (rlk : KeySwitchKey d q ℓ)
    (ctA ctB : Ciphertext d q) (ht : t ≤ 2) :
    bgvLtResidues d t q b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bgvLt t b ℓ rlk ctA ctB) := by
  let oneRes := (List.replicate d 0, if d = 0 then [] else (1 % q) :: List.replicate (d - 1) 0)
  let mulRes := mulRelinResidues d q b ℓ (kskResidues rlk)
  let subRes := ctSubResidues q (ctResidues ctB) (ctResidues ctA)
  have hpowLen : ∀ k ≤ 1, (ctPowWithResidues d q oneRes mulRes subRes k).1.length = d ∧
      (ctPowWithResidues d q oneRes mulRes subRes k).2.length = d := fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      by_cases hqz : q = 0 <;> cases d <;> simp [ctPowWithResidues, hqz, oneRes, subRes,
        ctSubResidues, subResidues, ctResidues, polyResidues]
  rcases (show t = 0 ∨ (t = 1 ∨ t = 2) by omega) with rfl | ht12
  · have hp0 : ctPowWithResidues d q oneRes mulRes subRes 0 =
        ctResidues (⟨0, 1⟩ : Ciphertext d q) := by
      by_cases hqz : q = 0
      · subst hqz
        simpa [ctPowWithResidues, Nat.mod_zero, oneRes, hd0] using
          (ctResidues_one (q := 0) hd0).symm
      · simpa [ctPowWithResidues, hqz, oneRes, hd0] using (ctResidues_one (q := q) hd0).symm
    have h0a : (0 : Ciphertext d q) + ⟨0, 1⟩ = ⟨0, 1⟩ :=
      Ciphertext.ext (by simp [Ciphertext.mask_add]) (by simp [Ciphertext.body_add])
    dsimp only [bgvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues, bgvLt,
      bgvSign, bgvOddSum, bgvScalarMul]
    rw [materializeCiphertext_eq, materializeCiphertext_eq, Nat.zero_sub, bgvPow.eq_1,
      show (0 : ℕ) / 2 = 0 from rfl,
      show bgvOddSum 0 b ℓ rlk (signPolyCoeff 0) (materializeCiphertext (ctB - ctA)) 0 = 0 from rfl,
      h0a, show ((2 : ZMod 0)⁻¹).valMinAbs = 1 from rfl,
      show valMinAbsResidue 0 (inv2Residue 0) = 1 from rfl, hp0, List.range_zero, List.foldl_nil]
    by_cases hqz : q = 0
    · subst hqz
      refine Prod.ext ?_ ?_ <;> exact List.ext_getElem
        (by simp [ctAddResidues, addResidues, ctScalarMulResidues, ctResidues, polyResidues])
        fun _ _ _ => by
          simp [ctAddResidues, addResidues, ctScalarMulResidues, ctResidues, polyResidues]
    · let : NeZero q := ⟨hqz⟩
      rw [← ctResidues_zero (d := d) (q := q), ctAddResidues_eq, h0a, ctScalarMulResidues_eq]
  · obtain ⟨hinv1, hinv2, hhalf, hle1⟩ :
        ((2 : ZMod t)⁻¹).valMinAbs = 0 ∧ valMinAbsResidue t (inv2Residue t) = 0 ∧
        (t - 1) / 2 = 0 ∧ t - 1 ≤ 1 := by
      rcases ht12 with rfl | rfl
      · exact ⟨by rw [Subsingleton.elim (2 : ZMod 1)⁻¹ 0, ZMod.valMinAbs_zero], rfl, rfl, by omega⟩
      · exact ⟨by rw [show (2 : ZMod 2) = 0 from rfl, ZMod.inv_zero, ZMod.valMinAbs_zero],
          rfl, rfl, by omega⟩
    have hmul0 : ((0 : ℤ) : ZMod q) • (materializeCiphertext (bgvSign t b ℓ rlk
        (materializeCiphertext (ctB - ctA)) + bgvPow b ℓ rlk (materializeCiphertext (ctB - ctA))
        (t - 1))) = 0 :=
      Ciphertext.ext (by simp [Ciphertext.mask_smul]) (by simp [Ciphertext.body_smul])
    have hmap (l : List ℕ) (hl : l.length = d) :
        (l.map fun r : ℕ => (0 * (r : ℤ) % (q : ℤ)).toNat) = List.replicate d 0 := by
      rw [show (fun r : ℕ => (0 * (r : ℤ) % (q : ℤ)).toNat) = fun _ => 0 from
        funext fun _ => by simp, List.map_const', hl]
    dsimp only [bgvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues, bgvLt,
      bgvScalarMul]
    rw [hinv1, hinv2, hhalf, hmul0, materializeCiphertext_eq, ctResidues_zero,
      List.range_zero, List.foldl_nil]
    dsimp only [ctScalarMulResidues]
    exact Prod.ext
      (hmap _ (by simp [ctAddResidues, addResidues, oneRes, mulRes, subRes, (hpowLen _ hle1).1]))
      (hmap _ (by simp [ctAddResidues, addResidues, oneRes, mulRes, subRes, (hpowLen _ hle1).2]))

/-- `bgvLtResidues` agrees with `BGV.bgvLt` whenever `d ≠ 0 → 3 ≤ t → 0 < q`. -/
theorem bgvLtResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q)
    (hq : d ≠ 0 → 3 ≤ t → 0 < q) :
    bgvLtResidues d t q b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bgvLt t b ℓ rlk ctA ctB) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hpow := ctPowWithResidues_d0 q (mulRelinResidues 0 q b ℓ (kskResidues rlk))
      (mulRelinResidues_d0 q b ℓ (kskResidues rlk)) (t - 1)
    simp [bgvLtResidues, ctLtWithResidues, hpow, ctSubResidues, subResidues, ctAddResidues,
      addResidues, ctScalarMulResidues, ctResidues, polyResidues]
  · by_cases ht3 : 3 ≤ t
    · let : NeZero q := ⟨(hq hd0 ht3).ne'⟩
      have hinv : valMinAbsResidue t (inv2Residue t) = ((2 : ZMod t)⁻¹).valMinAbs := by
        rw [inv2Residue_eq]
        cases t with
        | zero =>
          rw [valMinAbsResidue_eq]
          rfl
        | succ t => exact valMinAbsResidue_val (2 : ZMod (t + 1))⁻¹
      dsimp only [bgvLtResidues, ctLtWithResidues, bgvLt, bgvScalarMul]
      rw [hinv, ctSubResidues_eq,
        show ctResidues (ctB - ctA) = ctResidues (materializeCiphertext (ctB - ctA)) by
          rw [materializeCiphertext_eq],
        show ctSignWithResidues d q _ _ t (valMinAbsResidue t) _ =
          bgvSignResidues d t q b ℓ (kskResidues rlk) _ from rfl,
        bgvSignResidues_eq rlk _ (fun _ _ => hq hd0 ht3),
        show ctPowWithResidues d q _ _ _ (t - 1) =
          bgvPowResidues d q b ℓ (kskResidues rlk) _ (t - 1) from rfl,
        bgvPowResidues_eq rlk _ (t - 1) (fun _ _ => hq hd0 ht3),
        ctAddResidues_eq, ctScalarMulResidues_eq, materializeCiphertext_eq,
        materializeCiphertext_eq, materializeCiphertext_eq]
    · exact bgvLtResidues_eq_small hd0 rlk ctA ctB (by omega)

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem bgvOneCt_polyTime {α : Type} {enc : α ↪ List Bool} {d q : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime
      (fun x => (List.replicate (d x) 0,
        if d x = 0 then [] else (1 % q x) :: List.replicate (d x - 1) 0))
      enc encCtResidues := by
  realize_ppt

/-- `bgvPowResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `rlk`, `ct`, and `n`. -/
@[fun_prop]
theorem computableInPolyTime_bgvPowResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun x => bgvPowResidues (d x) (q x) (b x) (ℓ x) (rlk x) (ct x) (n x))
      enc encCtResidues :=
  computableInPolyTime_ctPowWithResidues hd hq (bgvOneCt_polyTime hd hq) hct hn
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x _ _ hq' => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq') (rlk x) _)

/-- `bgvEqResidues` is computable in uniform polynomial time with unary `d` and binary `t`, `q`,
`b`, `ℓ`, `rlk`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEqResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvEqResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  computableInPolyTime_ctEqWithResidues hd hq (bgvOneCt_polyTime hd hq) ht hA hB
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x _ _ hq' => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq') (rlk x) _)

/-- `bgvSelectResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `rlk`, `ctC`, `ctX`, and `ctY`. -/
@[fun_prop]
theorem computableInPolyTime_bgvSelectResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {ctC ctX ctY : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hC : ComputableInPolyTime ctC enc encCtResidues)
    (hX : ComputableInPolyTime ctX enc encCtResidues)
    (hY : ComputableInPolyTime ctY enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvSelectResidues (d x) (q x) (b x) (ℓ x) (rlk x) (ctC x) (ctX x) (ctY x))
      enc encCtResidues :=
  computableInPolyTime_ctSelectWithResidues hq hC hX hY
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))

/-- `bgvOddSumResidues` is computable in uniform polynomial time with unary `d` and `n`, and
binary `t`, `q`, `b`, `ℓ`, `rlk`, `c`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bgvOddSumResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {c : α → ℕ → ℕ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hc : ComputableInPolyTime (fun p : α × ℕ => c p.1 p.2) (encProd enc encUnary) encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime
      (fun x => bgvOddSumResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (c x) (ct x) (n x))
      enc encCtResidues :=
  computableInPolyTime_ctOddSumWithResidues hd hq (bgvOneCt_polyTime hd hq)
    (ComputableInPolyTime.valMinAbsResidue (ht.comp (ComputableInPolyTime.fst _ _)) hc)
    hct hn
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x _ _ hq' => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq') (rlk x) _)

/-- `bgvSignResidues` is computable in uniform polynomial time with unary `d` and `t`, and binary
`q`, `b`, `ℓ`, `rlk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bgvSignResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvSignResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ct x))
      enc encCtResidues :=
  have htBin := ComputableInPolyTime.unary_to_binary.comp ht
  computableInPolyTime_ctSignWithResidues hd hq (bgvOneCt_polyTime hd hq) ht
    (ComputableInPolyTime.valMinAbsResidue (htBin.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))
    hct
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x _ _ hq' => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq') (rlk x) _)

/-- `bgvLtResidues` is computable in uniform polynomial time with unary `d` and `t`, and binary
`q`, `b`, `ℓ`, `rlk`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_bgvLtResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvLtResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  have htBin := ComputableInPolyTime.unary_to_binary.comp ht
  computableInPolyTime_ctLtWithResidues hd hq (bgvOneCt_polyTime hd hq) ht
    (ComputableInPolyTime.valMinAbsResidue (htBin.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))
    hA hB
    (computableInPolyTime_mulRelinResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x _ _ hq' => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq') (rlk x) _)

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- W1: Active `d = 4, t = 5, q = 37, b = 3, ℓ = 2` (`2^6 = 64 ≥ 37`) pinned outputs + agreement
-- checks for all six native BGV comparison operations.
private example :
    let rlk : KeySwitchKey 4 37 2 :=
      ⟨fun j => match j.val with
        | 0 => ⟨Negacyclic.ofCoeffs ![1, 2, 0, 3], Negacyclic.ofCoeffs ![4, 1, 2, 0]⟩
        | _ => ⟨Negacyclic.ofCoeffs ![2, 0, 1, 1], Negacyclic.ofCoeffs ![3, 2, 0, 4]⟩⟩
    let ctA : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![1, 0, 2, 1], Negacyclic.ofCoeffs ![3, 1, 0, 2]⟩
    let ctB : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![2, 1, 0, 1], Negacyclic.ofCoeffs ![5, 2, 1, 0]⟩
    let ctC : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![0, 1, 1, 0], Negacyclic.ofCoeffs ![1, 2, 0, 1]⟩
    let c : ℕ → ZMod 5 := fun k => if k = 0 then 1 else if k = 1 then 3 else 0
    bgvPowResidues 4 37 3 2 (kskResidues rlk) (ctResidues ctA) 3 =
        ([8, 14, 15, 33], [12, 15, 26, 4]) ∧
      bgvPowResidues 4 37 3 2 (kskResidues rlk) (ctResidues ctA) 3 =
        ctResidues (bgvPow 3 2 rlk ctA 3) ∧
      bgvEqResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ([1, 9, 32, 25], [33, 20, 19, 15]) ∧
      bgvEqResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ctResidues (bgvEq 5 3 2 rlk ctA ctB) ∧
      bgvSelectResidues 4 37 3 2 (kskResidues rlk) (ctResidues ctC) (ctResidues ctA)
          (ctResidues ctB) = ([27, 34, 17, 26], [1, 19, 1, 0]) ∧
      bgvSelectResidues 4 37 3 2 (kskResidues rlk) (ctResidues ctC) (ctResidues ctA)
          (ctResidues ctB) = ctResidues (bgvSelect 3 2 rlk ctC ctA ctB) ∧
      bgvOddSumResidues 4 5 37 3 2 (kskResidues rlk) (fun k => (c k).val) (ctResidues ctA) 2 =
        ([22, 9, 9, 9], [16, 8, 22, 31]) ∧
      bgvOddSumResidues 4 5 37 3 2 (kskResidues rlk) (fun k => (c k).val) (ctResidues ctA) 2 =
        ctResidues (bgvOddSum 5 3 2 rlk c ctA 2) ∧
      bgvSignResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) =
        ([31, 23, 26, 6], [31, 24, 11, 0]) ∧
      bgvSignResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) =
        ctResidues (bgvSign 5 3 2 rlk ctA) ∧
      bgvLtResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ([17, 17, 21, 8], [28, 4, 14, 1]) ∧
      bgvLtResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ctResidues (bgvLt 5 3 2 rlk ctA ctB) := by
  intro rlk ctA ctB ctC c
  refine ⟨by decide, bgvPowResidues_eq rlk ctA 3 (by decide),
    by decide, bgvEqResidues_eq rlk ctA ctB (by decide),
    by decide, bgvSelectResidues_eq rlk ctC ctA ctB (by decide),
    by decide, bgvOddSumResidues_eq rlk c ctA 2 (by decide) (by decide),
    by decide, bgvSignResidues_eq rlk ctA (by decide),
    by decide, bgvLtResidues_eq rlk ctA ctB (by decide)⟩

-- W2: Zero/boundary agreements at `q = 0`, `d = 0`, and `t = 0` (`q = 2, 5`).
private example (rlk0 : KeySwitchKey 0 0 0) (rlk05 : KeySwitchKey 0 5 0)
    (rlk1 : KeySwitchKey 1 0 0) (rlk12 : KeySwitchKey 1 2 0)
    (ct0 : Ciphertext 0 0) (ct05 : Ciphertext 0 5)
    (ct1 : Ciphertext 1 0) (ct12 : Ciphertext 1 2) :
    bgvPowResidues 0 0 0 0 (kskResidues rlk0) (ctResidues ct0) 3 =
        ctResidues (bgvPow 0 0 rlk0 ct0 3) ∧
      bgvPowResidues 1 0 0 0 (kskResidues rlk1) (ctResidues ct1) 0 =
        ctResidues (bgvPow 0 0 rlk1 ct1 0) ∧
      bgvPowResidues 1 0 0 0 (kskResidues rlk1) (ctResidues ct1) 1 =
        ctResidues (bgvPow 0 0 rlk1 ct1 1) ∧
      bgvEqResidues 1 1 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bgvEq 1 0 0 rlk1 ct1 ct1) ∧
      bgvOddSumResidues 0 0 5 0 0 (kskResidues rlk05) (fun _ => (-1 : ZMod 0).val)
          (ctResidues ct05) 1 = ctResidues (bgvOddSum 0 0 0 rlk05 (fun _ => -1) ct05 1) ∧
      bgvOddSumResidues 1 0 2 0 0 (kskResidues rlk12) (fun _ => (-1 : ZMod 0).val)
          (ctResidues ct12) 1 = ctResidues (bgvOddSum 0 0 0 rlk12 (fun _ => -1) ct12 1) ∧
      bgvOddSumResidues 1 2 0 0 0 (kskResidues rlk1) (fun _ => (1 : ZMod 2).val)
          (ctResidues ct1) 1 = ctResidues (bgvOddSum 2 0 0 rlk1 (fun _ => 1) ct1 1) ∧
      bgvSignResidues 1 4 0 0 0 (kskResidues rlk1) (ctResidues ct1) =
        ctResidues (bgvSign 4 0 0 rlk1 ct1) ∧
      bgvLtResidues 1 0 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bgvLt 0 0 0 rlk1 ct1 ct1) ∧
      bgvLtResidues 1 2 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bgvLt 2 0 0 rlk1 ct1 ct1) :=
  ⟨bgvPowResidues_eq rlk0 ct0 3 (by decide), bgvPowResidues_eq rlk1 ct1 0 (by decide),
    bgvPowResidues_eq rlk1 ct1 1 (by decide), bgvEqResidues_eq rlk1 ct1 ct1 (by decide),
    bgvOddSumResidues_eq rlk05 _ ct05 1 (by decide) (by decide),
    bgvOddSumResidues_eq rlk12 _ ct12 1 (fun _ _ _ _ => by decide) (by decide),
    bgvOddSumResidues_eq rlk1 _ ct1 1 (by decide) (fun _ ⟨k, hk, _, h⟩ => by
      have : k = 0 := by omega
      subst this
      rcases h with h1 | hn
      · omega
      · exact absurd hn (by decide)),
    bgvSignResidues_eq rlk1 ct1 (fun _ ⟨k, hk, _, h⟩ => by
      have : k = 0 := by omega
      subst this
      rcases h with h1 | hn
      · omega
      · exact absurd hn (by decide)),
    bgvLtResidues_eq rlk1 ct1 ct1 (by decide), bgvLtResidues_eq rlk1 ct1 ct1 (by decide)⟩

-- W3a: `≠` separations for `bgvPow`, `bgvEq`, `bgvSelect`, and `bgvOddSum` guards.
private example :
    let rlk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    let ct0 : Ciphertext 1 0 := 0
    bgvPowResidues 1 0 0 0 (kskResidues rlk) (ctResidues ct1) 2 ≠
        ctResidues (bgvPow 0 0 rlk ct1 2) ∧
      bgvEqResidues 1 2 0 0 0 (kskResidues rlk) (ctResidues ct0) (ctResidues ct1) ≠
        ctResidues (bgvEq 2 0 0 rlk ct0 ct1) ∧
      bgvSelectResidues 1 0 0 0 (kskResidues rlk) (ctResidues ct1) (ctResidues ct0)
          (ctResidues ct1) ≠ ctResidues (bgvSelect 0 0 rlk ct1 ct0 ct1) ∧
      bgvOddSumResidues 1 3 0 0 0 (kskResidues rlk) (fun _ => (2 : ZMod 3).val) (ctResidues ct1) 1 ≠
        ctResidues (bgvOddSum 3 0 0 rlk (fun _ => 2) ct1 1) ∧
      bgvOddSumResidues 1 0 5 0 0 (kskResidues (⟨fun j => Fin.elim0 j⟩ : KeySwitchKey 1 5 0))
          (fun _ => (-1 : ZMod 0).val) (ctResidues (⟨0, 1⟩ : Ciphertext 1 5)) 1 ≠
        ctResidues (bgvOddSum 0 0 0 (⟨fun j => Fin.elim0 j⟩ : KeySwitchKey 1 5 0)
          (fun _ => (-1 : ZMod 0)) ⟨0, 1⟩ 1) := by
  intro rlk ct1 ct0
  have hmul1 : mulRelin 0 0 rlk ct1 ct1 = ct1 := by
    dsimp only [mulRelin, relin, keySwitch, keySwitchWith, tensorMul]
    exact Ciphertext.ext (by simp [ct1]) (by simp [ct1])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    rw [bgvPow] at hb
    dsimp only at hb
    rw [bgvPow.eq_2, materializeCiphertext_eq, hmul1] at hb
    simp [bgvPowResidues, ctPowWithResidues, ctResidues, polyResidues, ct1] at hb
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    dsimp only [bgvEq, bgvEqResidues, ctEqWithResidues, ctPowWithResidues, ctSubResidues,
      subResidues] at hb
    rw [materializeCiphertext_eq, materializeCiphertext_eq, bgvPow.eq_2] at hb
    exact absurd (by simpa [ctResidues, polyResidues, ct0, ct1, Ciphertext.body_sub] using hb :
      (1 : ℕ) = ((1 : ZMod 0) + 1).val) (by decide)
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    have hs : bgvSelect 0 0 rlk ct1 ct0 ct1 = 0 := by
      dsimp only [bgvSelect]
      rw [materializeCiphertext_eq, materializeCiphertext_eq]
      exact Ciphertext.ext
        (by simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul, ct0, ct1])
        (by simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul, ct0, ct1])
    rw [hs] at hb
    simp [bgvSelectResidues, ctSelectWithResidues, ctAddResidues, addResidues, ctSubResidues,
      subResidues, ctResidues, polyResidues, mulRelinResidues, relinResidues, keySwitchResidues,
      keySwitchWithResidues, ctTensorResidues, negacyclicMulResidues, padResidues,
      polyDecompResidues, negacyclicInnerResidues, ct0, ct1] at hb
  · intro h
    have h2v : (2 : ZMod 3).val = 2 := rfl
    have h2m : (2 : ZMod 3).valMinAbs = -1 := by decide
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    simp [bgvOddSumResidues, ctOddSumWithResidues, ctPowWithResidues, ctScalarMulResidues,
      ctAddResidues, addResidues, bgvOddSum, bgvPow.eq_2, bgvScalarMul, valMinAbsResidue,
      ctResidues, polyResidues, materializeCiphertext_eq, ct1, h2v, h2m,
      show (2 : ZMod 3) ≠ 0 by decide] at hb
  · intro h
    have hlhs : (bgvOddSumResidues 1 0 5 0 0
        (kskResidues (⟨fun j => Fin.elim0 j⟩ : KeySwitchKey 1 5 0))
        (fun _ => (-1 : ZMod 0).val) (ctResidues (⟨0, 1⟩ : Ciphertext 1 5)) 1).2[0]? =
        some 1 := by
      simp only [bgvOddSumResidues, ctOddSumWithResidues, ctPowWithResidues, ctScalarMulResidues,
        ctAddResidues, addResidues, valMinAbsResidue, ctResidues, polyResidues]
      rfl
    have hrhs : (ctResidues (bgvOddSum 0 0 0 (⟨fun j => Fin.elim0 j⟩ : KeySwitchKey 1 5 0)
        (fun _ => (-1 : ZMod 0)) ⟨0, 1⟩ 1)).2[0]? = some 4 := by
      rw [bgvOddSum, bgvOddSum, show 2 * 0 + 1 = 1 from rfl,
        show bgvPow 0 0 (⟨fun j => Fin.elim0 j⟩ : KeySwitchKey 1 5 0)
          (⟨0, 1⟩ : Ciphertext 1 5) 1 = ⟨0, 1⟩ by rw [bgvPow]]
      simp only [bgvScalarMul, materializeCiphertext_eq, ctResidues, polyResidues]
      decide
    exact absurd (hlhs.symm.trans ((congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h).trans hrhs))
      (by decide)

-- W3b: `≠` separation for `bgvSign` at `t = 5, q = 0`.
private example :
    let rlk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    bgvSignResidues 1 5 0 0 0 (kskResidues rlk) (ctResidues ct1) ≠
      ctResidues (bgvSign 5 0 0 rlk ct1) := by
  intro rlk ct1 h
  have hmul1 : mulRelin 0 0 rlk ct1 ct1 = ct1 := by
    dsimp only [mulRelin, relin, keySwitch, keySwitchWith, tensorMul]
    exact Ciphertext.ext (by simp [ct1]) (by simp [ct1])
  have hp3 : bgvPow 0 0 rlk ct1 3 = ct1 := by
    rw [bgvPow, bgvPow.eq_2]
    dsimp only
    rw [materializeCiphertext_eq, materializeCiphertext_eq, hmul1, hmul1, ite_self]
  have hc1 : signPolyCoeff 5 1 = 4 := by decide
  have hc0 : signPolyCoeff 5 0 = 2 := by decide
  have hsg : bgvSign 5 0 0 rlk ct1 = ⟨0, 1⟩ := by
    rw [bgvSign, bgvOddSum, bgvOddSum, bgvOddSum, bgvPow.eq_2, hp3]
    simp only [hc0, hc1, show (2 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide,
      bgvScalarMul, materializeCiphertext_eq, ↓reduceIte]
    exact Ciphertext.ext (by simp [ct1]) (by
      simp only [Ciphertext.body_add, Ciphertext.body_zero, Ciphertext.body_smul, zero_add, ct1]
      decide)
  have hb : (some 2 : Option ℕ) = some 1 := by
    have := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    rw [hsg] at this
    simp [bgvSignResidues, ctSignWithResidues, ctOddSumWithResidues, ctPowWithResidues,
      ctScalarMulResidues, ctAddResidues, addResidues, signPolyCoeffResidues_eq,
      show List.range 2 = [0, 1] from rfl, hc0, hc1, valMinAbsResidue,
      show (2 : ZMod 5).val = 2 from rfl, show ((2 : ZMod 5).cast : ℤ) = 2 from rfl,
      show (4 : ZMod 5).val = 4 from rfl, show ((4 : ZMod 5).cast : ℤ) = 4 from rfl,
      ctResidues, polyResidues, ct1] at this
  exact absurd hb (by decide)

-- W3c: `≠` separation for `bgvLt` guard at `t = 3, q = 0`.
private example :
    let rlk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    let ct0 : Ciphertext 1 0 := 0
    bgvLtResidues 1 3 0 0 0 (kskResidues rlk) (ctResidues ct0) (ctResidues ct1) ≠
      ctResidues (bgvLt 3 0 0 rlk ct0 ct1) := by
  intro rlk ct1 ct0 h
  have hmul1 : mulRelin 0 0 rlk ct1 ct1 = ct1 := by
    dsimp only [mulRelin, relin, keySwitch, keySwitchWith, tensorMul]
    exact Ciphertext.ext (by simp [ct1]) (by simp [ct1])
  have hp1 : bgvPow 0 0 rlk ct1 1 = ct1 := by rw [bgvPow]
  have hp2 : bgvPow 0 0 rlk ct1 2 = ct1 := by
    rw [bgvPow]
    dsimp only
    rw [show (0 + 2) % 2 = 0 by omega]
    simp only [↓reduceIte, materializeCiphertext_eq]
    rw [show (0 + 2) / 2 = 1 by omega, hp1, hmul1]
  have hc0 : signPolyCoeff 3 0 = 1 := by decide
  have hinv3 : inv2Residue 3 = 2 := by decide
  have hlt : bgvLt 3 0 0 rlk ct0 ct1 = ⟨0, -2⟩ := by
    dsimp only [bgvLt, bgvSign]
    rw [materializeCiphertext_eq, materializeCiphertext_eq,
      show ct1 - ct0 = ct1 from Ciphertext.ext (sub_zero _) (sub_zero _),
      show (3 : ℕ) - 1 = 2 from rfl, hp2, bgvOddSum, bgvOddSum]
    simp only [hc0, show (1 : ZMod 3) ≠ 0 by decide, bgvScalarMul, materializeCiphertext_eq,
      ↓reduceIte, hp1]
    exact Ciphertext.ext (by simp [ct1]) (by
      simp only [Ciphertext.body_smul, Ciphertext.body_add, Ciphertext.body_zero, zero_add,
        ct1, ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)]
      decide)
  have hb : (0 : ℕ) = (-2 : ZMod 0).val := by
    have := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    rw [hlt] at this
    simpa [bgvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues,
      ctPowWithResidues, ctSubResidues, subResidues, ctAddResidues, addResidues,
      ctScalarMulResidues, signPolyCoeffResidues_eq, hinv3, valMinAbsResidue, hc0,
      show (1 : ZMod 3).val = 1 from rfl, show ((1 : ZMod 3).cast : ℤ) = 1 from rfl,
      ctResidues, polyResidues, ct0, ct1] using this
  exact absurd hb (by decide)

-- W3d: `≠` separation for `bgvLt` guard at even `t = 4, q = 0`.
private example :
    let rlk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    let ct0 : Ciphertext 1 0 := 0
    bgvLtResidues 1 4 0 0 0 (kskResidues rlk) (ctResidues ct0) (ctResidues ct1) ≠
      ctResidues (bgvLt 4 0 0 rlk ct0 ct1) := by
  intro rlk ct1 ct0 h
  have hmul1 : mulRelin 0 0 rlk ct1 ct1 = ct1 := by
    dsimp only [mulRelin, relin, keySwitch, keySwitchWith, tensorMul]
    exact Ciphertext.ext (by simp [ct1]) (by simp [ct1])
  have hp1 : bgvPow 0 0 rlk ct1 1 = ct1 := by rw [bgvPow]
  have hp3 : bgvPow 0 0 rlk ct1 3 = ct1 := by
    rw [bgvPow, bgvPow.eq_2]
    dsimp only
    rw [materializeCiphertext_eq, materializeCiphertext_eq, hmul1, hmul1, ite_self]
  have hc0 : signPolyCoeff 4 0 = 2 := by decide
  have hinv4 : inv2Residue 4 = 1 := by decide
  have hinv4m : ((2 : ZMod 4)⁻¹).valMinAbs = 1 := by
    rw [show (2 : ZMod 4)⁻¹ = 1 by
      rw [← ZMod.natCast_zmod_val (2 : ZMod 4)⁻¹, ← inv2Residue_eq]
      rfl]
    decide
  have hlt : bgvLt 4 0 0 rlk ct0 ct1 = ⟨0, 3⟩ := by
    dsimp only [bgvLt, bgvSign]
    rw [materializeCiphertext_eq, materializeCiphertext_eq,
      show ct1 - ct0 = ct1 from Ciphertext.ext (sub_zero _) (sub_zero _),
      show (4 : ℕ) - 1 = 3 from rfl, hp3, bgvOddSum, bgvOddSum]
    simp only [hc0, show (2 : ZMod 4) ≠ 0 by decide, bgvScalarMul, materializeCiphertext_eq,
      ↓reduceIte, hp1, hinv4m]
    exact Ciphertext.ext (by simp [ct1]) (by
      simp only [Ciphertext.body_smul, Ciphertext.body_add, Ciphertext.body_zero, zero_add, ct1]
      decide)
  have hb : (2 : ℕ) = (3 : ZMod 0).val := by
    have := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    rw [hlt] at this
    simpa [bgvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues,
      ctPowWithResidues, ctSubResidues, subResidues, ctAddResidues, addResidues,
      ctScalarMulResidues, signPolyCoeffResidues_eq, hinv4, valMinAbsResidue, hc0,
      show (2 : ZMod 4).val = 2 from rfl, show ((2 : ZMod 4).cast : ℤ) = 2 from rfl,
      ctResidues, polyResidues, ct0, ct1] using this
  exact absurd hb (by decide)

end Cslib.Crypto.RLWE.BGV
