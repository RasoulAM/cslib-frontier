/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Packed BFV and BGV Matrix Multiplication

Provides full-input polynomial-time native `List ℕ` and `List ℤ` realizations, exact semantic
equivalences, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for
the Jiang–Kim–Lauter–Song packed square matrix multiplication algorithm in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/MatMul.lean` over both BGV
([BrakerskiGentryVaikuntanathan2014]) and BFV ([FanVercauteren2012]), reusing
`slotEncodeResidues`, `rotStepResidues`, `mulRelinResidues`, `ctMulConstResidues`,
`ctAddResidues`, and `bfvMulResidues` (background: [JiangKimLauterSong2018],
[SmartVercauteren2014]):

1. **Centered-lifted sparse diagonal encoding (`slotSparseDiagPtResidues`)**: applies
   `valMinAbsResidue t` coefficientwise to `slotEncodeResidues t ζ (diag, diag)`, matching
   `slotSparseDiagPt` with no extra hypotheses and keeping all parameters binary.
2. **Sparse diagonal linear transform (`slotSparseDiagLinearResidues`)**: returns the length-`d`
   zero ciphertext at `q = 0`, and otherwise performs a single-pass `List.zip` fold over
   `List.range (d / 2)`, `active`, `rotKeys`, and `diagPts` skipping inactive diagonals and
   invoking `rotStepResidues`, `ctMulConstResidues`, and `ctAddResidues`. Agrees with
   `slotSparseDiagLinear` under `S.Nonempty → 0 < q` (including `S = ∅, q = 0`).
3. **Reusable JKLS diagonal stage (`slotMatMulStageResidues`)**: sets `n := r * r` and `d := 2 * n`,
   tabulates `active` and `diagPts` (skipping `slotEncodeResidues` on inactive diagonals), and
   invokes `slotSparseDiagLinearResidues`, agreeing with `slotSparseDiagLinear` on `castDiags hr S`
   and `castMat hr (rowSelectMatrix π)` under `S.Nonempty → 0 < q`.
4. **Depth-1 packed BGV and BFV matrix multiplication (`slotMatMulWithResidues`,
   `slotMatMulBGVResidues`, `slotMatMulBFVResidues`)**: `slotMatMulWithResidues` orchestrates the
   four JKLS `σ`, `τ`, `φ_k`, and `ψ_k` stages around any ciphertext multiplier `mulRes`;
   `slotMatMulBGVResidues` and `slotMatMulBFVResidues` instantiate it with `mulRelinResidues` and
   `bfvMulResidues`. Exact agreement holds under `0 < q` for `slotMatMulBGVResidues`, and
   unconditionally for `slotMatMulBFVResidues` (including `q = 0`, where `BFV.mul` collapses to
   `0`).

## Scope

All operations reuse `encCtResidues`, `encKeySwitchKeyResidues`, and `encIntPolyList` from the
existing native RLWE layers without introducing new encoding aliases. All moduli, scalars, gadget
parameters, roots, keys, diagonal tables, and ciphertexts use binary encodings (`encNat`,
`encIntBin`, and framed lists/products thereof); only the ring degree `d` in
`slotSparseDiagLinearResidues` and the matrix dimension `r` in `slotMatMulStageResidues`,
`slotMatMulWithResidues`, `slotMatMulBGVResidues`, and `slotMatMulBFVResidues` use unary
`encUnary`. In `slotSparseDiagLinearResidues`, zipping truncates to the shortest of `d / 2`,
`active.length`, `rotKeys.length`, and `diagPts.length`. At the degenerate modulus `q = 0`,
`slotSparseDiagLinearResidues`, `slotMatMulStageResidues`, and `slotMatMulWithResidues` (hence
both BGV and BFV instantiations) return the length-`d` zero residue pair
`(List.replicate d 0, List.replicate d 0)`. Because `BFV.mul` collapses to `0` at `q = 0` (see
`BFV.bfvMulResidues_eq`), `slotMatMulBFVResidues_eq` requires no `0 < q` guard;
`slotSparseDiagLinearResidues_eq`, `slotMatMulStageResidues_eq`, and `slotMatMulBGVResidues_eq`
retain `S.Nonempty → 0 < q` and `0 < q` respectively, with concrete separating instances below.
Noise bounds, decryption correctness, and security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagPtResidues`: native centered-lifted encoding of a
  sparse diagonal plaintext polynomial.
* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagLinearResidues`: linear-pass `List.zip` native
  realization of `slotSparseDiagLinear` (returning the length-`d` zero ciphertext at `q = 0`).
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulStageResidues`: native realization of one JKLS
  row-selection sparse diagonal stage over `n = r * r` slots.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulWithResidues`: generic depth-1 packed matrix
  multiplication pipeline parameterized by a ciphertext multiplier `mulRes`.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBFVResidues`: one-line BGV and BFV instantiations of
  `slotMatMulWithResidues`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagPtResidues_eq`: exact agreement with
  `slotSparseDiagPt` with no extra hypotheses.
* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagLinearResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotMatMulStageResidues_eq`: exact agreement with
  `slotSparseDiagLinear` and one JKLS stage under `S.Nonempty → 0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBGVResidues_eq`: exact agreement with `slotMatMulBGV`
  under `0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBFVResidues_eq`: unconditional exact agreement with
  `slotMatMulBFV` (including `q = 0`).
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotSparseDiagPtResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotSparseDiagLinearResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotMatMulStageResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotMatMulWithResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotMatMulBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotMatMulBFVResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses (binary parameters except unary `d` or
  `r`).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Turing.MultiTapeTM

/-! ### 1. Native Sparse Diagonal Encoding, Linear Transform, and JKLS Stage -/

/-- Native centered-lifted encoding of a diagonal residue list `diag` replicated identically
across both hypercube rows modulo `t` at root `ζ`, matching `slotSparseDiagPt`. -/
@[expose] def slotSparseDiagPtResidues (t ζ : ℕ) (diag : List ℕ) : List ℤ :=
  (slotEncodeResidues t ζ (diag, diag)).map (valMinAbsResidue t)

/-- Native residue-list realization of `slotSparseDiagLinear`: returns the length-`d` zero
ciphertext residue pair when `q = 0`, and otherwise folds linearly over the zipped
`List.range (d / 2)`, `active`, `rotKeys`, and `diagPts` lists (truncating to the shortest list)
and skips inactive diagonals. -/
@[expose] def slotSparseDiagLinearResidues (d q b ℓ : ℕ) (active : List Bool)
    (rotKeys : List (List (List ℕ × List ℕ))) (diagPts : List (List ℤ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let z := (List.replicate d 0, List.replicate d 0)
  if q = 0 then z
  else
    (((List.range (d / 2)).zip active).zip (rotKeys.zip diagPts)).foldl
      (fun acc ((δ, act), (rk, dp)) =>
        if act then
          let pt := dp.map fun c => (c % (q : ℤ)).toNat
          let rot := rotStepResidues d q b ℓ δ rk ct
          ctAddResidues q acc (ctMulConstResidues d q pt rot)
        else acc)
      z

/-- Native residue-list realization of one JKLS row-selection sparse diagonal stage over `n = r * r`
slots (`d = 2 * n`), skipping `slotEncodeResidues` on inactive diagonals. -/
@[expose] def slotMatMulStageResidues (t q b ℓ r ζ : ℕ) (act : ℕ → Bool) (perm : ℕ → ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n := r * r
  let active := (List.range n).map act
  let diagPts := (List.range n).map fun δ =>
    if act δ then
      slotSparseDiagPtResidues t ζ
        ((List.range n).map fun j => if (j + δ) % n = perm j then 1 else 0)
    else []
  slotSparseDiagLinearResidues (2 * n) q b ℓ active rotKeys diagPts ct

/-! ### 2. Native Packed BGV and BFV Matrix Multiplication -/

/-- Generic native residue-list realization of depth-1 packed matrix multiplication over
`d := 2 * (r * r)`, returning the length-`d` zero ciphertext at `q = 0` and combining the four
JKLS stages (`σ`, `τ`, `φ_k`, `ψ_k`) around `mulRes`. -/
@[expose] def slotMatMulWithResidues
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (t q b ℓ r ζ : ℕ) (rotKeys : List (List (List ℕ × List ℕ)))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n := r * r
  let z := (List.replicate (2 * n) 0, List.replicate (2 * n) 0)
  if q = 0 then z
  else
    let ctA0 := slotMatMulStageResidues t q b ℓ r ζ
      (fun δ => decide (δ < r ∨ n - r < δ))
      (fun idx => (idx / r) * r + (idx / r + idx % r) % r) rotKeys ctA
    let ctB0 := slotMatMulStageResidues t q b ℓ r ζ
      (fun δ => decide (δ % r = 0))
      (fun idx => ((idx / r + idx % r) % r) * r + idx % r) rotKeys ctB
    (List.range r).foldl (fun acc k =>
      let ctAk := slotMatMulStageResidues t q b ℓ r ζ
        (fun δ => decide (if k = 0 then δ = 0 else δ = k ∨ δ = n - r + k))
        (fun idx => (idx / r) * r + (idx % r + k) % r) rotKeys ctA0
      let ctBk := slotMatMulStageResidues t q b ℓ r ζ
        (fun δ => decide (δ = k * r))
        (fun idx => ((idx / r + k) % r) * r + idx % r) rotKeys ctB0
      ctAddResidues q acc (mulRes ctAk ctBk)) z

/-- Native residue-list realization of depth-1 packed BGV matrix multiplication `slotMatMulBGV`,
instantiating `slotMatMulWithResidues` with `mulRelinResidues`. -/
@[expose] def slotMatMulBGVResidues (t q b ℓ r ζ : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotMatMulWithResidues (mulRelinResidues (2 * (r * r)) q b ℓ rlk) t q b ℓ r ζ rotKeys ctA ctB

/-- Native residue-list realization of depth-1 packed BFV matrix multiplication `slotMatMulBFV`,
instantiating `slotMatMulWithResidues` with `BFV.bfvMulResidues`. -/
@[expose] def slotMatMulBFVResidues (t q b ℓ r ζ : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotMatMulWithResidues (BFV.bfvMulResidues (2 * (r * r)) t q b ℓ rlk)
    t q b ℓ r ζ rotKeys ctA ctB

/-! ### 3. Exact Semantic Equivalences -/

/-- `slotSparseDiagPtResidues` computes `List.ofFn (slotSparseDiagPt hm ζ hprim M δ).coeffs` with
no extra hypotheses. -/
theorem slotSparseDiagPtResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)) (δ : Fin (2 ^ m / 2)) :
    slotSparseDiagPtResidues t ζ.val (List.ofFn fun j => (M j (j + δ)).val) =
      List.ofFn (slotSparseDiagPt hm ζ hprim M δ).coeffs := by
  have hm_eq : (List.ofFn fun j => (M j (j + δ)).val, List.ofFn fun j => (M j (j + δ)).val) =
      slotMatrixResidues (fun (_ : Fin 2) j => M j (j + δ)) := rfl
  simp only [slotSparseDiagPtResidues, hm_eq, slotEncodeResidues_eq hm ζ hprim,
    polyResidues, List.map_ofFn, slotSparseDiagPt, materializePoly_eq]
  refine congrArg List.ofFn <| funext fun i => ?_
  simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]

/-- `slotSparseDiagLinearResidues` agrees with `slotSparseDiagLinear` on canonical residue
projections whenever `S.Nonempty → 0 < q` (including `S = ∅, q = 0`). -/
theorem slotSparseDiagLinearResidues_eq {m q ℓ : ℕ} (b : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (hq : S.Nonempty → 0 < q)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    slotSparseDiagLinearResidues (2 ^ m) q b ℓ
        (List.ofFn fun δ => decide (δ ∈ S))
        (List.ofFn fun δ => kskResidues (rotKeys δ))
        (List.ofFn fun δ => List.ofFn (diagPt δ).coeffs)
        (ctResidues ct) =
      ctResidues (slotSparseDiagLinear b S rotKeys diagPt ct) := by
  by_cases hqz : q = 0
  · subst hqz
    have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne => by
      have := hq hne
      omega
    subst hS
    have haux : ∀ k, Fin.foldl k (fun acc _ => acc) (0 : Ciphertext (2 ^ m) 0) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simpa only [Fin.foldl_succ_last] using ih
    simp only [slotSparseDiagLinearResidues, ↓reduceIte, slotSparseDiagLinear,
      Finset.notMem_empty, haux, ctResidues_zero]
  · have hqp : 0 < q := Nat.pos_of_ne_zero hqz
    let : NeZero q := ⟨hqz⟩
    have hrange : List.range (2 ^ m / 2) = List.ofFn fun δ : Fin (2 ^ m / 2) => δ.val :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    have hzip :
        (((List.range (2 ^ m / 2)).zip (List.ofFn fun δ => decide (δ ∈ S))).zip
          ((List.ofFn fun δ => kskResidues (rotKeys δ)).zip
            (List.ofFn fun δ => List.ofFn (diagPt δ).coeffs))) =
        List.ofFn fun δ : Fin (2 ^ m / 2) =>
          ((δ.val, decide (δ ∈ S)), (kskResidues (rotKeys δ), List.ofFn (diagPt δ).coeffs)) := by
      rw [hrange, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
        Cslib.ForMathlib.List.zip_ofFn]
    rw [slotSparseDiagLinearResidues, ite_eq_right hqz, hzip, List.foldl_ofFn,
      slotSparseDiagLinear]
    have hfold : ∀ (k : ℕ) (hk : k ≤ 2 ^ m / 2),
        Fin.foldl k (fun acc (j : Fin k) =>
          let δ : Fin (2 ^ m / 2) := ⟨j.val, j.isLt.trans_le hk⟩
          if decide (δ ∈ S) then
            ctAddResidues q acc (ctMulConstResidues (2 ^ m) q
              ((List.ofFn (diagPt δ).coeffs).map fun c => (c % (q : ℤ)).toNat)
              (rotStepResidues (2 ^ m) q b ℓ δ.val (kskResidues (rotKeys δ)) (ctResidues ct)))
          else acc) (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
        ctResidues (Fin.foldl k (fun acc (j : Fin k) =>
          let δ : Fin (2 ^ m / 2) := ⟨j.val, j.isLt.trans_le hk⟩
          if δ ∈ S then
            let pt := materializePoly (castPoly (q := q) (diagPt δ))
            materializeCiphertext (acc + (rotStep b ℓ δ.val (rotKeys δ) ct).mulConst pt)
          else acc) 0) := by
      intro k hk
      induction k with
      | zero => exact ctResidues_zero.symm
      | succ k ih =>
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk)]
        by_cases hδ : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin (2 ^ m / 2)) ∈ S
        · simp only [hδ, decide_true, ↓reduceIte, intResidues_castPoly (fun _ => hqp),
            rotStepResidues_eq b k (fun _ => hqp), ctMulConstResidues_eq, ctAddResidues_eq,
            materializeCiphertext_eq, materializePoly_eq]
        · simp only [hδ, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hfold (2 ^ m / 2) le_rfl

private theorem slotSparseDiagLinearResidues_congr_ofFn {n : ℕ} (d q b ℓ : ℕ) (hd : n = d / 2)
    (active : Fin n → Bool) (rotKeys : Fin n → List (List ℕ × List ℕ))
    (dp₁ dp₂ : Fin n → List ℤ) (ct : List ℕ × List ℕ)
    (hagree : ∀ δ, active δ = true → dp₁ δ = dp₂ δ) :
    slotSparseDiagLinearResidues d q b ℓ (List.ofFn active) (List.ofFn rotKeys)
        (List.ofFn dp₁) ct =
      slotSparseDiagLinearResidues d q b ℓ (List.ofFn active) (List.ofFn rotKeys)
        (List.ofFn dp₂) ct := by
  by_cases hqz : q = 0
  · simp [slotSparseDiagLinearResidues, hqz]
  · have hr : List.range (d / 2) = List.ofFn fun δ : Fin n => δ.val :=
      List.ext_getElem (by simp [hd]) fun _ _ _ => by simp
    simp only [slotSparseDiagLinearResidues, ite_eq_right hqz, hr,
      Cslib.ForMathlib.List.zip_ofFn, List.foldl_ofFn]
    refine congrArg (fun g => Fin.foldl n g (List.replicate d 0, List.replicate d 0)) ?_
    funext acc δ
    by_cases ha : active δ = true <;> simp [ha, hagree δ]

private theorem mem_castDiags_iff {r m : ℕ} (hr : r * r = 2 ^ m / 2)
    (S : Finset (Fin (r * r))) {δ : ℕ} (hδ : δ < r * r) :
    (⟨δ, hδ⟩ : Fin (r * r)) ∈ S ↔ (⟨δ, hr ▸ hδ⟩ : Fin (2 ^ m / 2)) ∈ castDiags hr S := by
  simp only [castDiags, Finset.mem_map, Equiv.coe_toEmbedding, finCongr_apply, Fin.ext_iff,
    Fin.val_cast]
  exact ⟨fun hm => ⟨⟨δ, hδ⟩, hm, rfl⟩,
    fun ⟨x, hx, he⟩ => (show x = ⟨δ, hδ⟩ from Fin.ext he) ▸ hx⟩

/-- `slotMatMulStageResidues` agrees with one JKLS row-selection `slotSparseDiagLinear` stage on
canonical residue projections whenever `S.Nonempty → 0 < q` (including `S = ∅, q = 0`). -/
theorem slotMatMulStageResidues_eq {m t q ℓ r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) (b : ℕ)
    (S : Finset (Fin (r * r))) (hq : S.Nonempty → 0 < q) (π : Fin (r * r) → Fin (r * r))
    (act : ℕ → Bool) (perm : ℕ → ℕ)
    (hact : ∀ (δ : ℕ) (hδ : δ < r * r), act δ = decide ((⟨δ, hδ⟩ : Fin (r * r)) ∈ S))
    (hperm : ∀ (j : ℕ) (hj : j < r * r), perm j = (π ⟨j, hj⟩).val)
    (ct : Ciphertext (2 ^ m) q) :
    slotMatMulStageResidues t q b ℓ r ζ.val act perm
        (List.ofFn fun δ => kskResidues (rotKeys δ)) (ctResidues ct) =
      ctResidues (slotSparseDiagLinear b (castDiags hr S) rotKeys
        (slotSparseDiagPt hm ζ hprim (castMat hr (rowSelectMatrix π))) ct) := by
  have hd : 2 * (r * r) = 2 ^ m := hr ▸ Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hact_eq : (List.range (r * r)).map act =
      List.ofFn (fun δ : Fin (2 ^ m / 2) => decide (δ ∈ castDiags hr S)) :=
    List.ext_getElem (by simp [hr]) fun δ h₁ _ => by
      have hδ : δ < r * r := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hact δ hδ]
      exact decide_eq_decide.mpr (mem_castDiags_iff hr S hδ)
  have hdiag_eq (δ : Fin (2 ^ m / 2)) :
      slotSparseDiagPtResidues t ζ.val
          ((List.range (r * r)).map fun j => if (j + δ.val) % (r * r) = perm j then 1 else 0) =
        List.ofFn (slotSparseDiagPt hm ζ hprim (castMat hr (rowSelectMatrix π)) δ).coeffs := by
    have : Fact (1 < t) := ⟨(Fact.out : t.Prime).one_lt⟩
    have hrow : ((List.range (r * r)).map fun j =>
          if (j + δ.val) % (r * r) = perm j then 1 else 0) =
        List.ofFn (fun j : Fin (2 ^ m / 2) =>
          (castMat hr (rowSelectMatrix (R := ZMod t) π) j (j + δ)).val) :=
      List.ext_getElem (by simp [hr]) fun j h₁ _ => by
        have hj : j < r * r := by simpa using h₁
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hperm j hj,
          castMat, Matrix.reindex_apply, Matrix.submatrix_apply, rowSelectMatrix, Matrix.one_apply]
        have hcond : ((j + δ.val) % (r * r) = (π ⟨j, hj⟩).val) ↔
            (π ((finCongr hr).symm ⟨j, hr ▸ hj⟩) = (finCongr hr).symm (⟨j, hr ▸ hj⟩ + δ)) := by
          simp only [finCongr_symm_apply, Fin.ext_iff, Fin.val_cast, Fin.val_add, hr]
          exact eq_comm
        by_cases hc : (j + δ.val) % (r * r) = (π ⟨j, hj⟩).val
        · simp only [hc, ↓reduceIte, id_eq, hcond.mp hc, ZMod.val_one]
        · simp only [hc, ↓reduceIte, id_eq, mt hcond.mpr hc, ZMod.val_zero]
    rw [hrow]
    exact slotSparseDiagPtResidues_eq hm ζ hprim _ δ
  have hS : ((List.range (r * r)).map fun δ =>
      if act δ then slotSparseDiagPtResidues t ζ.val
        ((List.range (r * r)).map fun j => if (j + δ) % (r * r) = perm j then 1 else 0)
      else []) = List.ofFn (fun δ : Fin (2 ^ m / 2) =>
        if δ ∈ castDiags hr S then
          List.ofFn (slotSparseDiagPt hm ζ hprim (castMat hr (rowSelectMatrix π)) δ).coeffs
        else []) :=
    List.ext_getElem (by simp [hr]) fun δ h₁ _ => by
      have hδ : δ < r * r := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hact δ hδ]
      by_cases hm' : (⟨δ, hr ▸ hδ⟩ : Fin (2 ^ m / 2)) ∈ castDiags hr S
      · simp only [(mem_castDiags_iff hr S hδ).mpr hm', decide_true, ↓reduceIte, hm']
        exact hdiag_eq ⟨δ, hr ▸ hδ⟩
      · simp only [mt (mem_castDiags_iff hr S hδ).mp hm', decide_false, Bool.false_eq_true,
          ↓reduceIte, hm']
  have hhq' : (castDiags hr S).Nonempty → 0 < q := fun ⟨x, hx⟩ =>
    let ⟨y, hy, _⟩ := Finset.mem_map.mp hx
    hq ⟨y, hy⟩
  rw [slotMatMulStageResidues]
  dsimp only
  rw [hd, hact_eq, hS,
    slotSparseDiagLinearResidues_congr_ofFn (2 ^ m) q b ℓ rfl _ _ _
      (fun δ => List.ofFn (slotSparseDiagPt hm ζ hprim (castMat hr (rowSelectMatrix π)) δ).coeffs)
      (ctResidues ct) (fun δ ha => by simp [of_decide_eq_true ha])]
  exact slotSparseDiagLinearResidues_eq b (castDiags hr S) hhq' rotKeys _ ct

private theorem finProdFinEquiv_val_eq {r : ℕ} (a b : Fin r) :
    a.val * r + b.val = (finProdFinEquiv (a, b)).val := by
  change a.val * r + b.val = b.val + r * a.val
  ring

private theorem jkls_active_eq {r δ : ℕ} (hδ : δ < r * r) :
    decide (δ < r ∨ r * r - r < δ) = decide ((⟨δ, hδ⟩ : Fin (r * r)) ∈ sigmaDiags r) ∧
    decide (δ % r = 0) = decide ((⟨δ, hδ⟩ : Fin (r * r)) ∈ tauDiags r) := by
  have hle : r ≤ r * r := Nat.le_mul_self r
  refine ⟨decide_eq_decide.mpr ?_, decide_eq_decide.mpr ?_⟩
  · simp only [sigmaDiags, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Fin.ext_iff]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ⟨⟨δ, h1⟩, rfl⟩)
        (fun h1 => Or.inr ⟨⟨δ - (r * r - r), by omega⟩, by
          dsimp
          omega, by
          dsimp
          omega⟩),
      fun h => h.elim (fun ⟨i, hi⟩ => Or.inl (hi ▸ i.isLt))
        (fun ⟨i, _, hi⟩ => Or.inr (by omega))⟩
  · simp only [tauDiags, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun hm => ⟨⟨δ / r, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, by
        have hdm := Nat.div_add_mod δ r
        rw [mul_comm] at hdm
        dsimp
        omega⟩,
      fun ⟨j, hj⟩ => by rw [← hj, Nat.mul_mod_left]⟩

private theorem jkls_shift_active_eq {r k δ : ℕ} (hk : k < r) (hδ : δ < r * r) :
    decide (if k = 0 then δ = 0 else δ = k ∨ δ = r * r - r + k) =
      decide ((⟨δ, hδ⟩ : Fin (r * r)) ∈ phiDiags r ⟨k, hk⟩) ∧
    decide (δ = k * r) = decide ((⟨δ, hδ⟩ : Fin (r * r)) ∈ psiDiags r ⟨k, hk⟩) := by
  refine ⟨decide_eq_decide.mpr ?_, by simp [psiDiags, Fin.ext_iff]⟩
  by_cases hk0 : k = 0 <;> simp [phiDiags, hk0, Fin.ext_iff]

private theorem slotMatMulWithResidues_eq {m t q ℓ r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (hq : 0 < q) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (mulOp : Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : ∀ c₁ c₂, mulRes (ctResidues c₁) (ctResidues c₂) = ctResidues (mulOp c₁ c₂))
    (ctA ctB : Ciphertext (2 ^ m) q) :
    slotMatMulWithResidues mulRes t q b ℓ r ζ.val
        (List.ofFn fun δ => kskResidues (rotKeys δ)) (ctResidues ctA) (ctResidues ctB) =
      ctResidues
        (let a0 := slotSparseDiagLinear b (castDiags hr (sigmaDiags r)) rotKeys
            (slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r))) ctA
         let b0 := slotSparseDiagLinear b (castDiags hr (tauDiags r)) rotKeys
            (slotSparseDiagPt hm ζ hprim (castMat hr (matTau r))) ctB
         Fin.foldl r (fun acc k =>
           let ak := slotSparseDiagLinear b (castDiags hr (phiDiags r k)) rotKeys
             (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k))) a0
           let bk := slotSparseDiagLinear b (castDiags hr (psiDiags r k)) rotKeys
             (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k))) b0
           materializeCiphertext (acc + mulOp ak bk)) 0) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hd : 2 * (r * r) = 2 ^ m := hr ▸ Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  let rk := List.ofFn fun δ => kskResidues (rotKeys δ)
  let a0 := slotSparseDiagLinear b (castDiags hr (sigmaDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r))) ctA
  let b0 := slotSparseDiagLinear b (castDiags hr (tauDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matTau r))) ctB
  have hst (S : Finset (Fin (r * r))) (π : Fin (r * r) → Fin (r * r)) (act : ℕ → Bool)
      (perm : ℕ → ℕ) (ha : ∀ δ hδ, act δ = decide (⟨δ, hδ⟩ ∈ S))
      (hp : ∀ j hj, perm j = (π ⟨j, hj⟩).val) (c : Ciphertext (2 ^ m) q) :=
    slotMatMulStageResidues_eq hm hr ζ hprim rotKeys b S (fun _ => hq) π act perm ha hp c
  have hA0 := hst (sigmaDiags r) (sigmaPerm r) (fun δ => decide (δ < r ∨ r * r - r < δ))
    (fun idx => (idx / r) * r + (idx / r + idx % r) % r) (fun _ hδ => (jkls_active_eq hδ).1)
    (fun _ _ => by simp only [sigmaPerm, ← finProdFinEquiv_val_eq, Fin.val_add]
                   exact rfl) ctA
  have hB0 := hst (tauDiags r) (tauPerm r) (fun δ => decide (δ % r = 0))
    (fun idx => ((idx / r + idx % r) % r) * r + idx % r) (fun _ hδ => (jkls_active_eq hδ).2)
    (fun _ _ => by simp only [tauPerm, ← finProdFinEquiv_val_eq, Fin.val_add]
                   exact rfl) ctB
  have hfold : ∀ (k : ℕ) (hk : k ≤ r),
      (List.range k).foldl (fun acc j => ctAddResidues q acc (mulRes
        (slotMatMulStageResidues t q b ℓ r ζ.val
          (fun δ => decide (if j = 0 then δ = 0 else δ = j ∨ δ = r * r - r + j))
          (fun idx => (idx / r) * r + (idx % r + j) % r) rk (ctResidues a0))
        (slotMatMulStageResidues t q b ℓ r ζ.val (fun δ => decide (δ = j * r))
          (fun idx => ((idx / r + j) % r) * r + idx % r) rk (ctResidues b0))))
        (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
      ctResidues (Fin.foldl k (fun acc (j : Fin k) => materializeCiphertext (acc + mulOp
        (slotSparseDiagLinear b (castDiags hr (phiDiags r ⟨j.val, j.isLt.trans_le hk⟩)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r ⟨j.val, j.isLt.trans_le hk⟩))) a0)
        (slotSparseDiagLinear b (castDiags hr (psiDiags r ⟨j.val, j.isLt.trans_le hk⟩)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r ⟨j.val, j.isLt.trans_le hk⟩))) b0)))
        0) := by
    intro k hk
    induction k with
    | zero => exact ctResidues_zero.symm
    | succ k ih =>
      have hklt : k < r := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.foldl_succ_last, ih (Nat.le_of_succ_le hk)]
      have hAk := hst (phiDiags r ⟨k, hklt⟩) (phiPerm r ⟨k, hklt⟩)
        (fun δ => decide (if k = 0 then δ = 0 else δ = k ∨ δ = r * r - r + k))
        (fun idx => (idx / r) * r + (idx % r + k) % r)
        (fun _ hδ => (jkls_shift_active_eq hklt hδ).1)
        (fun _ _ => by simp only [phiPerm, ← finProdFinEquiv_val_eq, Fin.val_add]
                       exact rfl) a0
      have hBk := hst (psiDiags r ⟨k, hklt⟩) (psiPerm r ⟨k, hklt⟩) (fun δ => decide (δ = k * r))
        (fun idx => ((idx / r + k) % r) * r + idx % r)
        (fun _ hδ => (jkls_shift_active_eq hklt hδ).2)
        (fun _ _ => by simp only [psiPerm, ← finProdFinEquiv_val_eq, Fin.val_add]
                       exact rfl) b0
      rw [hAk, hBk, hmul, ctAddResidues_eq, materializeCiphertext_eq]
      simp only [Fin.val_castSucc, Fin.val_last, matPhi, matPsi]
  rw [slotMatMulWithResidues, ite_eq_right hq.ne']
  dsimp only
  rw [hA0, hB0, show (List.replicate (2 * (r * r)) 0, List.replicate (2 * (r * r)) 0) =
    (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) by rw [hd]]
  exact hfold r le_rfl

/-- `slotMatMulBGVResidues` agrees with `slotMatMulBGV` on canonical residue projections whenever
`0 < q`. -/
theorem slotMatMulBGVResidues_eq {m t q ℓ r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (hq : 0 < q) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (ctA ctB : Ciphertext (2 ^ m) q) :
    slotMatMulBGVResidues t q b ℓ r ζ.val
        (List.ofFn fun δ => kskResidues (rotKeys δ)) (kskResidues rlk)
        (ctResidues ctA) (ctResidues ctB) =
      ctResidues (slotMatMulBGV hm hr ζ hprim b rotKeys rlk ctA ctB) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hd : 2 * (r * r) = 2 ^ m := hr ▸ Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  exact slotMatMulWithResidues_eq hm hr hq ζ hprim b rotKeys (mulRelin b ℓ rlk)
    (mulRelinResidues (2 * (r * r)) q b ℓ (kskResidues rlk))
    (fun c₁ c₂ => by
      rw [hd]
      exact mulRelinResidues_eq b rlk c₁ c₂) ctA ctB

/-- `slotMatMulBFVResidues` agrees with `slotMatMulBFV` on canonical residue projections for all
`q : ℕ` (including `q = 0`, where `BFV.mul` collapses to `0`). -/
theorem slotMatMulBFVResidues_eq {m t q ℓ r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (ctA ctB : Ciphertext (2 ^ m) q) :
    slotMatMulBFVResidues t q b ℓ r ζ.val
        (List.ofFn fun δ => kskResidues (rotKeys δ)) (kskResidues rlk)
        (ctResidues ctA) (ctResidues ctB) =
      ctResidues (slotMatMulBFV hm hr ζ hprim b rotKeys rlk ctA ctB) := by
  have hd : 2 * (r * r) = 2 ^ m := hr ▸ Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  cases q with
  | zero =>
    have hmul0 (c₁ c₂ : Ciphertext (2 ^ m) 0) : BFV.mul t b ℓ rlk c₁ c₂ = 0 := by
      have h0 (p : Negacyclic ℤ (2 ^ m)) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
        Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
      ext <;> simp [BFV.mul, BFV.tensorMul, BFV.tensorMulInt, QuadCiphertext.map, h0, relin,
        keySwitch, keySwitchWith, polyDecomp_zero]
    have hfold0 : ∀ k (f : Fin k → Ciphertext (2 ^ m) 0), (∀ j, f j = 0) →
        Fin.foldl k (fun acc j => materializeCiphertext (acc + f j)) 0 = 0 := by
      intro k f hf
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Fin.foldl_succ_last, ih (fun j => f j.castSucc) (fun j => hf j.castSucc), hf _,
          show (0 : Ciphertext (2 ^ m) 0) + 0 = 0 by ext <;> simp, materializeCiphertext_eq]
    rw [slotMatMulBFVResidues, slotMatMulWithResidues, ite_eq_left rfl, slotMatMulBFV]
    dsimp only
    rw [hfold0 r _ (fun _ => hmul0 _ _), ctResidues_zero, hd]
  | succ q =>
    exact slotMatMulWithResidues_eq hm hr (Nat.succ_pos q) ζ hprim b rotKeys (BFV.mul t b ℓ rlk)
      (BFV.bfvMulResidues (2 * (r * r)) t (q + 1) b ℓ (kskResidues rlk))
      (fun c₁ c₂ => by
        rw [hd]
        exact BFV.bfvMulResidues_eq rlk c₁ c₂) ctA ctB

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `slotSparseDiagPtResidues` is computable in uniform polynomial time with binary `t`, `ζ`, and
diagonal residues `diag`. -/
@[fun_prop]
theorem computableInPolyTime_slotSparseDiagPtResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ : α → ℕ} {diag : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hdiag : ComputableInPolyTime diag enc (encList encNat)) :
    ComputableInPolyTime (fun x => slotSparseDiagPtResidues (t x) (ζ x) (diag x))
      enc (encList encIntBin) := by
  realize_ppt [slotSparseDiagPtResidues]

/-- `slotSparseDiagLinearResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b`, `ℓ`, active flags, rotation keys, diagonal polynomials, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_slotSparseDiagLinearResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {active : α → List Bool}
    {rotKeys : α → List (List (List ℕ × List ℕ))} {diagPts : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hact : ComputableInPolyTime active enc (encList encBool))
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotSparseDiagLinearResidues (d x) (q x) (b x) (ℓ x)
        (active x) (rotKeys x) (diagPts x) (ct x))
      enc encCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  let entryEnc := encProd (encProd encUnary encBool) (encProd encKeySwitchKeyResidues
    (encList encIntBin))
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hqp_pos (x : α) : 0 < qp x := by
    by_cases h : q x = 0 <;> simp [qp, h, Nat.pos_of_ne_zero]
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := enc) (encA := entryEnc) (encB := encCtResidues)
    (par := fun x => x)
    (list := fun x => ((List.range (d x / 2)).zip (active x)).zip
      ((rotKeys x).zip (diagPts x)))
    (init := fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
    (step := fun par acc entry =>
      if entry.1.2 then
        let pt := entry.2.2.map fun c => (c % (qp par : ℤ)).toNat
        let rot := rotStepResidues (d par) (qp par) (b par) (ℓ par) entry.1.1 entry.2.1 (ct par)
        ctAddResidues (qp par) acc (ctMulConstResidues (d par) (qp par) pt rot)
      else acc)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun x acc => acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < qp x) ∧ (∀ r ∈ acc.2, r < qp x))
    (fun x => ⟨by simp, by simp, fun _ hr => List.eq_of_mem_replicate hr ▸ hqp_pos x,
      fun _ hr => List.eq_of_mem_replicate hr ▸ hqp_pos x⟩)
    (fun x acc _ _ ⟨hl1, hl2, hb1, hb2⟩ => by
      dsimp only
      split_ifs
      · exact ⟨by simpa [ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl1,
          by simpa [ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl2,
          fun _ hr => (List.mem_map.mp hr).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ (hqp_pos x),
          fun _ hr => (List.mem_map.mp hr).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ (hqp_pos x)⟩
      · exact ⟨hl1, hl2, hb1, hb2⟩)
    (by growth_poly [(by simpa [encUnary_apply] using hd.polyBounded_length :
      PolyBounded (fun x => (enc x).length) d), hqp.polyBounded_length])
    (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (qp x) acc hinv)
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues)
    hfold).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;> simp [slotSparseDiagLinearResidues, hqz, qp]

/-- `slotMatMulStageResidues` is computable in uniform polynomial time with unary `r` and binary
`t`, `q`, `b`, `ℓ`, `ζ`, rotation keys, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_slotMatMulStageResidues {α : Type} {enc : α ↪ List Bool}
    {t q b ℓ r ζ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct : α → List ℕ × List ℕ} {act : α → ℕ → Bool} {perm : α → ℕ → ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hζ : ComputableInPolyTime ζ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hact : ComputableInPolyTime (fun p : α × ℕ => act p.1 p.2) (encProd enc encUnary) encBool)
    (hperm : ComputableInPolyTime (fun p : α × ℕ => perm p.1 p.2) (encProd enc encUnary) encNat) :
    ComputableInPolyTime
      (fun x => slotMatMulStageResidues (t x) (q x) (b x) (ℓ x) (r x) (ζ x)
        (act x) (perm x) (rotKeys x) (ct x))
      enc encCtResidues := by
  have hdU : ComputableInPolyTime (fun x => 2 * (r x * r x)) enc encUnary := by realize_ppt
  have hactive : ComputableInPolyTime (fun x => (List.range (r x * r x)).map (act x))
      enc (encList encBool) := by realize_ppt
  have hdiagPts : ComputableInPolyTime
      (fun x => (List.range (r x * r x)).map fun δ =>
        if act x δ then slotSparseDiagPtResidues (t x) (ζ x)
          ((List.range (r x * r x)).map fun j =>
            if (j + δ) % (r x * r x) = perm x j then 1 else 0)
        else [])
      enc encIntPolyList := by
    have hcond : ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ =>
          if (p.2 + p.1.2) % (r p.1.1 * r p.1.1) = perm p.1.1 p.2 then (1 : ℕ) else 0)
        (encProd (encProd enc encUnary) encUnary) encNat := by
      have hrhs : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => perm p.1.1 p.2)
          (encProd (encProd enc encUnary) encUnary) encNat :=
        hperm.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
      have hlhs : ComputableInPolyTime
          (fun p : (α × ℕ) × ℕ => (p.2 + p.1.2) % (r p.1.1 * r p.1.1))
          (encProd (encProd enc encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
      have heq := ComputableInPolyTime.decide_eq' hlhs hrhs
      exact (ComputableInPolyTime.ite heq
        (by realize_ppt : ComputableInPolyTime (fun _ => (1 : ℕ)) _ encNat)
        (by realize_ppt : ComputableInPolyTime (fun _ => (0 : ℕ)) _ encNat)).of_enc_eq
        fun _ => by simp
    have hrow : ComputableInPolyTime
        (fun p : α × ℕ => (List.range (r p.1 * r p.1)).map fun j =>
          if (j + p.2) % (r p.1 * r p.1) = perm p.1 j then 1 else 0)
        (encProd enc encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWith hcond (by realize_ppt) (by realize_ppt)
    realize_ppt
  exact computableInPolyTime_slotSparseDiagLinearResidues hdU hq hb hℓ hactive hrot hdiagPts hct

private theorem slotMatMul_step_polyTime {α : Type} {enc : α ↪ List Bool}
    {t qp b ℓ r ζ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hqp : ComputableInPolyTime qp enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hζ : ComputableInPolyTime ζ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hmul : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => mulRes p.1.1 p.1.2 p.2)
      (encProd (encProd enc encCtResidues) encCtResidues) encCtResidues) :
    ComputableInPolyTime
      (fun s : (((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        let x := s.1.1.1.1
        ctAddResidues (qp x) s.1.2 (mulRes x
          (slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
            (fun δ => decide (if s.2 = 0 then δ = 0 else δ = s.2 ∨ δ = r x * r x - r x + s.2))
            (fun idx => (idx / r x) * r x + (idx % r x + s.2) % r x) (rotKeys x) s.1.1.1.2)
          (slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
            (fun δ => decide (δ = s.2 * r x))
            (fun idx => ((idx / r x + s.2) % r x) * r x + idx % r x) (rotKeys x) s.1.1.2)))
      (encProd (encProd (encProd (encProd enc encCtResidues) encCtResidues) encCtResidues)
        encUnary) encCtResidues := by
  let encP := encProd (encProd enc encCtResidues) encCtResidues
  let encS := encProd (encProd encP encCtResidues) encUnary
  have h1 := ComputableInPolyTime.fst (encProd encP encCtResidues) encUnary
  have hP := (ComputableInPolyTime.fst encP encCtResidues).comp h1
  have h1A := (ComputableInPolyTime.fst (encProd enc encCtResidues) encCtResidues).comp hP
  have hx := (ComputableInPolyTime.fst enc encCtResidues).comp h1A
  have hA0 := (ComputableInPolyTime.snd enc encCtResidues).comp h1A
  have hB0 := (ComputableInPolyTime.snd (encProd enc encCtResidues) encCtResidues).comp hP
  have hacc := (ComputableInPolyTime.snd encP encCtResidues).comp h1
  have hphiAct : ComputableInPolyTime (fun p : ((((α × _) × _) × _) × ℕ) × ℕ =>
      decide (if p.1.2 = 0 then p.2 = 0 else p.2 = p.1.2 ∨
        p.2 = r p.1.1.1.1.1 * r p.1.1.1.1.1 - r p.1.1.1.1.1 + p.1.2))
      (encProd encS encUnary) encBool :=
    (ComputableInPolyTime.ite
      (by realize_ppt : ComputableInPolyTime (fun p : ((((α × _) × _) × _) × ℕ) × ℕ =>
        decide (p.1.2 = 0)) _ encBool)
      (by realize_ppt : ComputableInPolyTime (fun p : ((((α × _) × _) × _) × ℕ) × ℕ =>
        decide (p.2 = 0)) _ encBool)
      (by realize_ppt : ComputableInPolyTime (fun p : ((((α × _) × _) × _) × ℕ) × ℕ =>
        decide (p.2 = p.1.2 ∨ p.2 = r p.1.1.1.1.1 * r p.1.1.1.1.1 - r p.1.1.1.1.1 + p.1.2))
        _ encBool)).of_enc_eq fun p => by by_cases h0 : p.1.2 = 0 <;> simp [h0]
  have hAk := computableInPolyTime_slotMatMulStageResidues
    (act := fun s δ => decide (if s.2 = 0 then δ = 0 else δ = s.2 ∨
      δ = r s.1.1.1.1 * r s.1.1.1.1 - r s.1.1.1.1 + s.2))
    (perm := fun s idx => (idx / r s.1.1.1.1) * r s.1.1.1.1 +
      (idx % r s.1.1.1.1 + s.2) % r s.1.1.1.1)
    (ht.comp hx) (hqp.comp hx) (hb.comp hx) (hℓ.comp hx) (hr.comp hx) (hζ.comp hx) (hrot.comp hx)
    hA0 hphiAct (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  have hBk := computableInPolyTime_slotMatMulStageResidues
    (act := fun s δ => decide (δ = s.2 * r s.1.1.1.1))
    (perm := fun s idx => ((idx / r s.1.1.1.1 + s.2) % r s.1.1.1.1) * r s.1.1.1.1 +
      idx % r s.1.1.1.1)
    (ht.comp hx) (hqp.comp hx) (hb.comp hx) (hℓ.comp hx) (hr.comp hx) (hζ.comp hx) (hrot.comp hx)
    hB0 (by realize_ppt) (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  exact computableInPolyTime_ctAddResidues (hqp.comp hx) hacc
    (hmul.comp ((hx.prod hAk).prod hBk))

/-- `slotMatMulWithResidues` is computable in uniform polynomial time with unary `r`, binary `t`,
`q`, `b`, `ℓ`, `ζ`, rotation keys, and ciphertexts, and any polynomial-time multiplier `mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_slotMatMulWithResidues {α : Type} {enc : α ↪ List Bool}
    {t q b ℓ r ζ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ctA ctB : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hζ : ComputableInPolyTime ζ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hctA : ComputableInPolyTime ctA enc encCtResidues)
    (hctB : ComputableInPolyTime ctB enc encCtResidues)
    (hmul : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => mulRes p.1.1 p.1.2 p.2)
      (encProd (encProd enc encCtResidues) encCtResidues) encCtResidues) :
    ComputableInPolyTime
      (fun x => slotMatMulWithResidues (mulRes x) (t x) (q x) (b x) (ℓ x) (r x) (ζ x)
        (rotKeys x) (ctA x) (ctB x))
      enc encCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  let ctA0 (x : α) := slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
    (fun δ => decide (δ < r x ∨ r x * r x - r x < δ))
    (fun idx => (idx / r x) * r x + (idx / r x + idx % r x) % r x) (rotKeys x) (ctA x)
  let ctB0 (x : α) := slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
    (fun δ => decide (δ % r x = 0))
    (fun idx => ((idx / r x + idx % r x) % r x) * r x + idx % r x) (rotKeys x) (ctB x)
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hqp_pos (x : α) : 0 < qp x := by
    by_cases h : q x = 0 <;> simp [qp, h, Nat.pos_of_ne_zero]
  have hA0 : ComputableInPolyTime ctA0 enc encCtResidues :=
    computableInPolyTime_slotMatMulStageResidues ht hqp hb hℓ hr hζ hrot hctA (by realize_ppt)
      (by realize_ppt)
  have hB0 : ComputableInPolyTime ctB0 enc encCtResidues :=
    computableInPolyTime_slotMatMulStageResidues ht hqp hb hℓ hr hζ hrot hctB (by realize_ppt)
      (by realize_ppt)
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd enc encCtResidues) encCtResidues) (encA := encUnary)
    (encB := encCtResidues) (par := fun x => ((x, ctA0 x), ctB0 x))
    (list := fun x => List.range (r x))
    (init := fun x => (List.replicate (2 * (r x * r x)) 0, List.replicate (2 * (r x * r x)) 0))
    (step := fun p acc k =>
      let x := p.1.1
      ctAddResidues (qp x) acc (mulRes x
        (slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
          (fun δ => decide (if k = 0 then δ = 0 else δ = k ∨ δ = r x * r x - r x + k))
          (fun idx => (idx / r x) * r x + (idx % r x + k) % r x) (rotKeys x) p.1.2)
        (slotMatMulStageResidues (t x) (qp x) (b x) (ℓ x) (r x) (ζ x)
          (fun δ => decide (δ = k * r x))
          (fun idx => ((idx / r x + k) % r x) * r x + idx % r x) (rotKeys x) p.2)))
    (((by realize_ppt : ComputableInPolyTime (fun x => x) enc enc).prod hA0).prod hB0)
    (by realize_ppt) (by realize_ppt)
    (slotMatMul_step_polyTime ht hqp hb hℓ hr hζ hrot hmul)
    (fun x acc => acc.1.length ≤ 2 * (r x * r x) ∧ acc.2.length ≤ 2 * (r x * r x) ∧
      (∀ v ∈ acc.1, v < qp x) ∧ (∀ v ∈ acc.2, v < qp x))
    (fun x => ⟨by simp, by simp, fun _ hv => List.eq_of_mem_replicate hv ▸ hqp_pos x,
      fun _ hv => List.eq_of_mem_replicate hv ▸ hqp_pos x⟩)
    (fun x acc _ _ ⟨hl1, hl2, _, _⟩ =>
      ⟨by simpa [ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl1,
       by simpa [ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl2,
       fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ (hqp_pos x),
       fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ (hqp_pos x)⟩)
    (by growth_poly [(by simpa [encUnary_apply] using hr.polyBounded_length :
      PolyBounded (fun x => (enc x).length) r), hqp.polyBounded_length])
    (fun x acc hinv => encCtResidues_length_le_of_bounds (2 * (r x * r x)) (qp x) acc hinv)
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun x => (List.replicate (2 * (r x * r x)) 0, List.replicate (2 * (r x * r x)) 0))
      enc encCtResidues) hfold).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;> simp [slotMatMulWithResidues, hqz, qp, ctA0, ctB0]

/-- `slotMatMulBGVResidues` is computable in uniform polynomial time with unary `r` and binary `t`,
`q`, `b`, `ℓ`, `ζ`, rotation keys, relinearization key, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_slotMatMulBGVResidues {α : Type} {enc : α ↪ List Bool}
    {t q b ℓ r ζ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hζ : ComputableInPolyTime ζ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hctA : ComputableInPolyTime ctA enc encCtResidues)
    (hctB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotMatMulBGVResidues (t x) (q x) (b x) (ℓ x) (r x) (ζ x)
        (rotKeys x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  computableInPolyTime_slotMatMulWithResidues ht hq hb hℓ hr hζ hrot hctA hctB (by realize_ppt)

/-- `slotMatMulBFVResidues` is computable in uniform polynomial time with unary `r` and binary `t`,
`q`, `b`, `ℓ`, `ζ`, rotation keys, relinearization key, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_slotMatMulBFVResidues {α : Type} {enc : α ↪ List Bool}
    {t q b ℓ r ζ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hζ : ComputableInPolyTime ζ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hctA : ComputableInPolyTime ctA enc encCtResidues)
    (hctB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotMatMulBFVResidues (t x) (q x) (b x) (ℓ x) (r x) (ζ x)
        (rotKeys x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  computableInPolyTime_slotMatMulWithResidues ht hq hb hℓ hr hζ hrot hctA hctB (by realize_ppt)

/-! ### 5. Closed Non-Vacuity and Boundary Witnesses -/

private theorem slotSparseDiagPtResidues_eq_of_batch {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (diag : List ℕ) (p : Negacyclic ℤ (2 ^ m)) (out : List ℤ)
    (hdiag : diag = List.ofFn fun j : Fin (2 ^ m / 2) => (diag.getD j.val 0 : ZMod t).val)
    (hout : List.ofFn p.coeffs = out)
    (hcl : centerLiftPoly (castPoly (q := t) p) = p)
    (heval : ∀ (row : Fin 2) (col : Fin (2 ^ m / 2)),
      (∑ x : Fin (2 ^ m), (p.coeffs x : ZMod t) *
        (ζ ^ (2 * (slotIndex m row col).val + 1)) ^ x.val) = (diag.getD col.val 0 : ZMod t)) :
    slotSparseDiagPtResidues t ζ.val diag = out := by
  have hhalf : 2 ^ m / 2 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  let z0 : Fin (2 ^ m / 2) := ⟨0, Nat.pos_of_ne_zero hhalf⟩
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t) :=
    Matrix.of fun i j => if i = j then (diag.getD i.val 0 : ZMod t) else 0
  have hz0 (j : Fin (2 ^ m / 2)) : j + z0 = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hM : (List.ofFn fun j => (M j (j + z0)).val) = diag := by
    rw [hdiag]
    exact congrArg List.ofFn <| funext fun j => by simp [M, hz0, ZMod.val_natCast]
  have hbe : batchEquiv hm ζ hprim (castPoly (q := t) p) = fun _ j => M j (j + z0) := by
    funext row col
    simpa [M, hz0, batchEquiv_apply, negacyclicCRTEquiv_apply, castPoly, coeffs_mapPoly] using
      heval row col
  rw [← hM, ← hout, slotSparseDiagPtResidues_eq hm ζ hprim M z0,
    slotSparseDiagPt, materializePoly_eq, ← hbe, RingEquiv.symm_apply_apply, hcl]

private def mmWitP8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : Negacyclic (ZMod 19) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![a0, a1, a2, a3, a4, a5, a6, a7]

private def mmWitZ8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![a0, a1, a2, a3, a4, a5, a6, a7]

private def witKsk8 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : ℕ) : KeySwitchKey (2 ^ 3) 19 2 :=
  ⟨![⟨mmWitP8 a0 a1 a2 a3 a4 a5 a6 a7, mmWitP8 b0 b1 b2 b3 b4 b5 b6 b7⟩,
     ⟨mmWitP8 c0 c1 c2 c3 c4 c5 c6 c7, mmWitP8 d0 d1 d2 d3 d4 d5 d6 d7⟩]⟩

private theorem wit_diag_17_3 :
    slotSparseDiagPtResidues 17 3 [1, 1, 0, 0] = [-8, -8, 0, 6, 0, -6, 0, 8] ∧
    slotSparseDiagPtResidues 17 3 [0, 0, 1, 0] = [-4, 1, -5, -7, 0, 7, 5, -1] ∧
    slotSparseDiagPtResidues 17 3 [0, 0, 0, 1] = [-4, 7, 5, 1, 0, -1, -5, -7] ∧
    slotSparseDiagPtResidues 17 3 [1, 0, 1, 0] = [-8, 0, 7, 0, 0, 0, -7, 0] ∧
    slotSparseDiagPtResidues 17 3 [0, 1, 0, 1] = [-8, 0, -7, 0, 0, 0, 7, 0] ∧
    slotSparseDiagPtResidues 17 3 [1, 1, 1, 1] = [1, 0, 0, 0, 0, 0, 0, 0] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
  have mk (d : List ℕ) (p : Negacyclic ℤ (2 ^ 3)) (o : List ℤ)
      (hd : d = List.ofFn fun j : Fin (2 ^ 3 / 2) => (d.getD j.val 0 : ZMod 17).val)
      (ho : List.ofFn p.coeffs = o)
      (hc : centerLiftPoly (castPoly (q := 17) p) = p)
      (he : ∀ (row : Fin 2) (col : Fin (2 ^ 3 / 2)),
        (∑ x : Fin (2 ^ 3), (p.coeffs x : ZMod 17) *
          ((3 : ZMod 17) ^ (2 * (slotIndex 3 row col).val + 1)) ^ x.val) =
          (d.getD col.val 0 : ZMod 17)) :=
    slotSparseDiagPtResidues_eq_of_batch (m := 3) (by decide) 3 hprim d p o hd ho hc he
  exact ⟨mk _ (mmWitZ8 (-8) (-8) 0 6 0 (-6) 0 8) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide),
    mk _ (mmWitZ8 (-4) 1 (-5) (-7) 0 7 5 (-1)) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide),
    mk _ (mmWitZ8 (-4) 7 5 1 0 (-1) (-5) (-7)) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide),
    mk _ (mmWitZ8 (-8) 0 7 0 0 0 (-7) 0) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide),
    mk _ (mmWitZ8 (-8) 0 (-7) 0 0 0 7 0) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide),
    mk _ (mmWitZ8 1 0 0 0 0 0 0 0) _ (by decide) (by decide)
      (by simp only [mmWitZ8]
          decide)
      (by simp only [mmWitZ8, slotIndex_val]
          decide)⟩

-- Active `r = 2, m = 3, t = 17, ζ = 3, q = 19, b = 3, ℓ = 2` witness pinning computed outputs
-- for `slotSparseDiagPtResidues`, `slotMatMulBGVResidues`, and `slotMatMulBFVResidues`, together
-- with exact semantic agreement against `slotSparseDiagPt`, `slotMatMulBGV`, and `slotMatMulBFV`.
private example :
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let rot0 := witKsk8 1 2 0 3 1 0 2 1 4 1 2 0 3 2 1 0 5 0 1 2 0 3 1 2 3 6 0 1 2 1 0 4
    let rot1 := witKsk8 2 3 1 0 2 1 0 3 6 2 0 4 1 0 3 2 1 4 2 3 0 1 2 1 0 5 3 2 1 4 0 2
    let rot2 := witKsk8 3 1 4 2 0 2 1 3 2 5 1 6 3 0 2 1 0 2 3 1 4 1 0 2 4 0 5 3 2 1 3 0
    let rot3 := witKsk8 4 2 0 1 3 2 1 0 1 3 4 2 0 5 1 2 2 1 5 0 1 3 2 4 3 2 1 5 0 2 4 1
    let rlk := witKsk8 1 0 2 3 1 4 0 2 2 3 1 0 4 1 2 3 3 2 1 0 2 1 3 4 0 1 2 3 1 2 0 5
    let ctA : Ciphertext (2 ^ 3) 19 := ⟨mmWitP8 3 5 7 11 2 4 6 8, mmWitP8 2 13 1 6 9 3 5 7⟩
    let ctB : Ciphertext (2 ^ 3) 19 := ⟨mmWitP8 1 4 2 8 5 3 7 2, mmWitP8 6 2 10 3 1 8 4 9⟩
    let rotL := [
      [([1, 2, 0, 3, 1, 0, 2, 1], [4, 1, 2, 0, 3, 2, 1, 0]),
       ([5, 0, 1, 2, 0, 3, 1, 2], [3, 6, 0, 1, 2, 1, 0, 4])],
      [([2, 3, 1, 0, 2, 1, 0, 3], [6, 2, 0, 4, 1, 0, 3, 2]),
       ([1, 4, 2, 3, 0, 1, 2, 1], [0, 5, 3, 2, 1, 4, 0, 2])],
      [([3, 1, 4, 2, 0, 2, 1, 3], [2, 5, 1, 6, 3, 0, 2, 1]),
       ([0, 2, 3, 1, 4, 1, 0, 2], [4, 0, 5, 3, 2, 1, 3, 0])],
      [([4, 2, 0, 1, 3, 2, 1, 0], [1, 3, 4, 2, 0, 5, 1, 2]),
       ([2, 1, 5, 0, 1, 3, 2, 4], [3, 2, 1, 5, 0, 2, 4, 1])]]
    let rlkL := [([1, 0, 2, 3, 1, 4, 0, 2], [2, 3, 1, 0, 4, 1, 2, 3]),
      ([3, 2, 1, 0, 2, 1, 3, 4], [0, 1, 2, 3, 1, 2, 0, 5])]
    let ctAL := ([3, 5, 7, 11, 2, 4, 6, 8], [2, 13, 1, 6, 9, 3, 5, 7])
    let ctBL := ([1, 4, 2, 8, 5, 3, 7, 2], [6, 2, 10, 3, 1, 8, 4, 9])
    let M : Matrix (Fin (2 ^ 3 / 2)) (Fin (2 ^ 3 / 2)) (ZMod 17) :=
      Matrix.of fun i j => if i = j ∧ (i.val = 0 ∨ i.val = 2) then 1 else 0
    slotSparseDiagPtResidues 17 3 [1, 0, 1, 0] = [-8, 0, 7, 0, 0, 0, -7, 0] ∧
    slotMatMulBGVResidues 17 19 3 2 2 3 rotL rlkL ctAL ctBL =
      ([13, 13, 2, 10, 7, 11, 6, 10], [17, 12, 0, 9, 5, 3, 6, 6]) ∧
    slotMatMulBFVResidues 17 19 3 2 2 3 rotL rlkL ctAL ctBL =
      ([4, 1, 0, 7, 13, 9, 3, 2], [17, 8, 2, 8, 17, 4, 15, 0]) ∧
    slotSparseDiagPtResidues 17 3 [1, 0, 1, 0] =
      List.ofFn (slotSparseDiagPt (m := 3) (by decide) 3 hprim M ⟨0, by decide⟩).coeffs ∧
    slotMatMulBGVResidues 17 19 3 2 2 3 rotL rlkL ctAL ctBL =
      ctResidues (slotMatMulBGV (m := 3) (r := 2) (by decide) rfl 3 hprim 3
        ![rot0, rot1, rot2, rot3] rlk ctA ctB) ∧
    slotMatMulBFVResidues 17 19 3 2 2 3 rotL rlkL ctAL ctBL =
      ctResidues (slotMatMulBFV (m := 3) (r := 2) (by decide) rfl 3 hprim 3
        ![rot0, rot1, rot2, rot3] rlk ctA ctB) := by
  intro _ hprim rot0 rot1 rot2 rot3 rlk ctA ctB rotL rlkL ctAL ctBL M
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := wit_diag_17_3
  have hrotEq : (List.ofFn fun δ : Fin (2 ^ 3 / 2) => kskResidues (![rot0, rot1, rot2, rot3] δ)) =
      rotL := by decide
  have hrlkEq : kskResidues rlk = rlkL := by decide
  have hctAEq : ctResidues ctA = ctAL := by decide
  have hctBEq : ctResidues ctB = ctBL := by decide
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hr2 : List.range 2 = [0, 1] := rfl
  refine ⟨hd3, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [slotMatMulBGVResidues, slotMatMulWithResidues, slotMatMulStageResidues,
      Nat.reduceMul, Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, hr4, hr2,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff,
      decide_true, decide_false, hd0, hd1, hd2, hd3, hd4, hd5]
    decide +kernel
  · simp only [slotMatMulBFVResidues, slotMatMulWithResidues, slotMatMulStageResidues,
      Nat.reduceMul, Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, hr4, hr2,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff,
      decide_true, decide_false, hd0, hd1, hd2, hd3, hd4, hd5]
    decide +kernel
  · have h := slotSparseDiagPtResidues_eq (m := 3) (by decide) 3 hprim M ⟨0, by decide⟩
    have hdiag : (List.ofFn fun j => (M j (j + ⟨0, by decide⟩)).val) = [1, 0, 1, 0] := by decide
    simpa only [show (3 : ZMod 17).val = 3 from rfl, hdiag] using h
  · have h := slotMatMulBGVResidues_eq (m := 3) (r := 2) (by decide) rfl (by decide) 3 hprim 3
      ![rot0, rot1, rot2, rot3] rlk ctA ctB
    rw [show (3 : ZMod 17).val = 3 from rfl, hrotEq, hrlkEq, hctAEq, hctBEq] at h
    exact h
  · have h := slotMatMulBFVResidues_eq (m := 3) (r := 2) (by decide) rfl 3 hprim 3
      ![rot0, rot1, rot2, rot3] rlk ctA ctB
    rw [show (3 : ZMod 17).val = 3 from rfl, hrotEq, hrlkEq, hctAEq, hctBEq] at h
    exact h

-- Boundary witness: `r = 1, m = 1, t = 5, ζ = 2, q = 7` pinned BGV and BFV outputs and exact
-- semantic agreement.
private example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let rot7 : KeySwitchKey (2 ^ 1) 7 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![2, 1]⟩,
         ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 3]⟩]⟩
    let rlk7 : KeySwitchKey (2 ^ 1) 7 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩,
         ⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![1, 4]⟩]⟩
    let ctA7 : Ciphertext (2 ^ 1) 7 := ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![1, 4]⟩
    let ctB7 : Ciphertext (2 ^ 1) 7 := ⟨Negacyclic.ofCoeffs ![5, 1], Negacyclic.ofCoeffs ![2, 6]⟩
    slotMatMulBGVResidues 5 7 2 2 1 2 [[([1, 0], [2, 1]), ([0, 1], [1, 3])]]
        [([1, 2], [3, 1]), ([2, 0], [1, 4])] ([2, 3], [1, 4]) ([5, 1], [2, 6]) =
      ([2, 0], [3, 2]) ∧
    slotMatMulBFVResidues 5 7 2 2 1 2 [[([1, 0], [2, 1]), ([0, 1], [1, 3])]]
        [([1, 2], [3, 1]), ([2, 0], [1, 4])] ([2, 3], [1, 4]) ([5, 1], [2, 6]) =
      ([1, 0], [1, 5]) ∧
    slotMatMulBGVResidues 5 7 2 2 1 2 [[([1, 0], [2, 1]), ([0, 1], [1, 3])]]
        [([1, 2], [3, 1]), ([2, 0], [1, 4])] ([2, 3], [1, 4]) ([5, 1], [2, 6]) =
      ctResidues (slotMatMulBGV (m := 1) (r := 1) le_rfl rfl 2 hprim 2 ![rot7] rlk7 ctA7 ctB7) ∧
    slotMatMulBFVResidues 5 7 2 2 1 2 [[([1, 0], [2, 1]), ([0, 1], [1, 3])]]
        [([1, 2], [3, 1]), ([2, 0], [1, 4])] ([2, 3], [1, 4]) ([5, 1], [2, 6]) =
      ctResidues (slotMatMulBFV (m := 1) (r := 1) le_rfl rfl 2 hprim 2 ![rot7] rlk7 ctA7 ctB7) := by
  intro _ hprim rot7 rlk7 ctA7 ctB7
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 : slotSparseDiagPtResidues 5 2 [1] = [1, 0] :=
    slotSparseDiagPtResidues_eq_of_batch (m := 1) le_rfl 2 hprim [1] 1 [1, 0]
      (by decide) (by decide) (by decide) (by
        simp only [slotIndex_val]
        decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [slotMatMulBGVResidues, slotMatMulWithResidues, slotMatMulStageResidues,
      List.range_one, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
      decide_true, ↓reduceIte, h1]
    decide +kernel
  · simp only [slotMatMulBFVResidues, slotMatMulWithResidues, slotMatMulStageResidues,
      List.range_one, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
      decide_true, ↓reduceIte, h1]
    decide +kernel
  · have h := slotMatMulBGVResidues_eq (m := 1) (r := 1) le_rfl rfl (by decide) 2 hprim 2
      ![rot7] rlk7 ctA7 ctB7
    have hrotEq : (List.ofFn fun δ : Fin (2 ^ 1 / 2) => kskResidues (![rot7] δ)) =
        [[([1, 0], [2, 1]), ([0, 1], [1, 3])]] := by decide
    rw [show (2 : ZMod 5).val = 2 from rfl, hrotEq,
      show kskResidues rlk7 = [([1, 2], [3, 1]), ([2, 0], [1, 4])] by decide,
      show ctResidues ctA7 = ([2, 3], [1, 4]) by decide,
      show ctResidues ctB7 = ([5, 1], [2, 6]) by decide] at h
    exact h
  · have h := slotMatMulBFVResidues_eq (m := 1) (r := 1) le_rfl rfl 2 hprim 2
      ![rot7] rlk7 ctA7 ctB7
    have hrotEq : (List.ofFn fun δ : Fin (2 ^ 1 / 2) => kskResidues (![rot7] δ)) =
        [[([1, 0], [2, 1]), ([0, 1], [1, 3])]] := by decide
    rw [show (2 : ZMod 5).val = 2 from rfl, hrotEq,
      show kskResidues rlk7 = [([1, 2], [3, 1]), ([2, 0], [1, 4])] by decide,
      show ctResidues ctA7 = ([2, 3], [1, 4]) by decide,
      show ctResidues ctB7 = ([5, 1], [2, 6]) by decide] at h
    exact h

-- Degenerate `q = 0` agreement witnesses: `S = ∅, q = 0` on `slotSparseDiagLinearResidues` and
-- `slotMatMulStageResidues`, plus unconditional `q = 0` agreement on `slotMatMulBFVResidues`.
private example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let rot0 : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let ct0 : Ciphertext (2 ^ 1) 0 := ⟨0, 1⟩
    slotSparseDiagLinearResidues 2 0 0 0 [false] [[]] [[]] ([0, 0], [1, 0]) =
      ctResidues (slotSparseDiagLinear (m := 1) 0 ∅ ![rot0] (fun _ => 0) ct0) ∧
    slotMatMulStageResidues 5 0 0 0 1 2 (fun _ => false) id [[]] ([0, 0], [1, 0]) =
      ctResidues (slotSparseDiagLinear (m := 1) 0 (castDiags (r := 1) rfl ∅) ![rot0]
        (slotSparseDiagPt (m := 1) le_rfl 2 hprim (castMat (r := 1) rfl (rowSelectMatrix id)))
        ct0) ∧
    slotMatMulBFVResidues 5 0 0 0 1 2 [[]] [] ([0, 0], [1, 0]) ([0, 0], [1, 0]) =
      ctResidues (slotMatMulBFV (m := 1) (r := 1) le_rfl rfl 2 hprim 0 ![rot0] rot0 ct0 ct0) := by
  intro _ hprim rot0 ct0
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, by
    simpa [slotMatMulBFVResidues, slotMatMulWithResidues] using
      slotMatMulBFVResidues_eq (m := 1) (r := 1) le_rfl rfl 2 hprim 0 ![rot0] rot0 ct0 ct0⟩
  · have h := slotSparseDiagLinearResidues_eq (m := 1) 0 ∅
      (fun ⟨_, hm⟩ => (Finset.notMem_empty _ hm).elim) ![rot0] (fun _ => 0) ct0
    simpa [show (List.ofFn fun δ : Fin (2 ^ 1 / 2) => decide (δ ∈ (∅ : Finset _))) = [false] by
        decide,
      show (List.ofFn fun δ => kskResidues (![rot0] δ)) = [[]] by decide,
      show (List.ofFn fun _ : Fin (2 ^ 1 / 2) =>
        List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) = [[0, 0]] by decide,
      slotSparseDiagLinearResidues] using h
  · have h := slotMatMulStageResidues_eq (m := 1) (r := 1) le_rfl rfl 2 hprim ![rot0] 0 ∅
      (fun ⟨_, hm⟩ => (Finset.notMem_empty _ hm).elim) id (fun _ => false) id (by simp)
      (fun _ _ => rfl) ct0
    rw [show (2 : ZMod 5).val = 2 from rfl,
      show (List.ofFn fun δ : Fin (2 ^ 1 / 2) => kskResidues (![rot0] δ)) = [[]] by decide,
      show ctResidues ct0 = ([0, 0], [1, 0]) by decide] at h
    exact h

-- Concrete `q = 0` `≠` separations for the kept `S.Nonempty → 0 < q` and `0 < q` guards on
-- `slotSparseDiagLinearResidues_eq`, `slotMatMulStageResidues_eq`, and `slotMatMulBGVResidues_eq`.
private example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let rot0 : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let ct0 : Ciphertext (2 ^ 1) 0 := ⟨0, 1⟩
    slotSparseDiagLinearResidues 2 0 0 0 [true] [[]] [[1, 0]] ([0, 0], [1, 0]) ≠
      ctResidues (slotSparseDiagLinear (m := 1) 0 {⟨0, by decide⟩} ![rot0] (fun _ => 1) ct0) ∧
    slotMatMulStageResidues 5 0 0 0 1 2 (fun _ => true) id [[]] ([0, 0], [1, 0]) ≠
      ctResidues (slotSparseDiagLinear (m := 1) 0
        (castDiags (r := 1) rfl {⟨0, by decide⟩}) ![rot0]
        (slotSparseDiagPt (m := 1) le_rfl 2 hprim (castMat (r := 1) rfl (rowSelectMatrix id)))
        ct0) ∧
    slotMatMulBGVResidues 5 0 0 0 1 2 [[]] [] ([0, 0], [1, 0]) ([0, 0], [1, 0]) ≠
      ctResidues (slotMatMulBGV (m := 1) (r := 1) le_rfl rfl 2 hprim 0 ![rot0] rot0 ct0 ct0) := by
  intro _ hprim rot0 ct0
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpt (π : Fin (1 * 1) → Fin (1 * 1)) (δ : Fin (2 ^ 1 / 2)) :
      slotSparseDiagPt (m := 1) le_rfl 2 hprim
        (castMat rfl (rowSelectMatrix (R := ZMod 5) π)) δ = 1 := by
    rw [slotSparseDiagPt, materializePoly_eq]
    have hM : (fun (_ : Fin 2) (j : Fin (2 ^ 1 / 2)) =>
        castMat (rfl : 1 * 1 = 2 ^ 1 / 2) (rowSelectMatrix (R := ZMod 5) π) j (j + δ)) =
        batchEquiv (m := 1) le_rfl 2 hprim 1 := by
      funext _ j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      have hδ : δ = ⟨0, by decide⟩ := Fin.ext (by omega)
      have hπ : π 0 = 0 := Fin.ext (by omega)
      simp [hj, hδ, castMat, rowSelectMatrix, hπ, Matrix.one_apply]
    rw [hM, RingEquiv.symm_apply_apply]
    decide
  have hlin : (ctResidues (slotSparseDiagLinear (m := 1) 0 {⟨0, by decide⟩} ![rot0]
      (fun _ => 1) ct0)).2 = [1, 0] := by
    simp only [slotSparseDiagLinear, Finset.mem_singleton, materializeCiphertext_eq,
      materializePoly_eq, rotStep, Ciphertext.mulConst, ctResidues, ct0, polyResidues]
    decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hb := congrArg Prod.snd h
    rw [show (slotSparseDiagLinearResidues 2 0 0 0 [true] [[]] [[1, 0]] ([0, 0], [1, 0])).2 =
      [0, 0] from rfl, hlin] at hb
    exact absurd hb (by decide)
  · have hb := congrArg Prod.snd h
    have hc : castDiags (r := 1) (m := 1) rfl {⟨0, by decide⟩} = {⟨0, by decide⟩} := by decide
    have hr : (ctResidues (slotSparseDiagLinear (m := 1) 0
        (castDiags (r := 1) rfl {⟨0, by decide⟩}) ![rot0]
        (slotSparseDiagPt (m := 1) le_rfl 2 hprim (castMat (r := 1) rfl (rowSelectMatrix id)))
        ct0)).2 = [1, 0] := by
      rw [hc, show slotSparseDiagPt (m := 1) le_rfl 2 hprim
        (castMat (r := 1) rfl (rowSelectMatrix id)) = fun _ => 1 from funext (hpt id)]
      exact hlin
    rw [show (slotMatMulStageResidues 5 0 0 0 1 2 (fun _ => true) id [[]] ([0, 0], [1, 0])).2 =
      [0, 0] from rfl, hr] at hb
    exact absurd hb (by decide)
  · have hb := congrArg Prod.snd h
    have hs1 : castDiags (r := 1) (m := 1) rfl (sigmaDiags 1) = {⟨0, by decide⟩} := by decide
    have ht1 : castDiags (r := 1) (m := 1) rfl (tauDiags 1) = {⟨0, by decide⟩} := by decide
    have hp1 : ∀ k : Fin 1, castDiags (r := 1) (m := 1) rfl (phiDiags 1 k) =
        {⟨0, by decide⟩} := by decide
    have hq1 : ∀ k : Fin 1, castDiags (r := 1) (m := 1) rfl (psiDiags 1 k) =
        {⟨0, by decide⟩} := by decide
    have hr : (ctResidues (slotMatMulBGV (m := 1) (r := 1) le_rfl rfl 2 hprim 0
        ![rot0] rot0 ct0 ct0)).2 = [1, 0] := by
      simp only [slotMatMulBGV, matSigma, matTau, matPhi, matPsi, hs1, ht1, hp1, hq1,
        Fin.foldl_succ_last, Fin.foldl_zero, slotSparseDiagLinear, Finset.mem_singleton,
        hpt, materializeCiphertext_eq, materializePoly_eq, rotStep,
        Ciphertext.mulConst, mulRelin, relin, keySwitch, keySwitchWith, ct0, tensorMul,
        ctResidues, polyResidues]
      decide
    rw [show (slotMatMulBGVResidues 5 0 0 0 1 2 [[]] [] ([0, 0], [1, 0]) ([0, 0], [1, 0])).2 =
      [0, 0] from rfl, hr] at hb
    exact absurd hb (by decide)

end Cslib.Crypto.RLWE.SlotBatching
