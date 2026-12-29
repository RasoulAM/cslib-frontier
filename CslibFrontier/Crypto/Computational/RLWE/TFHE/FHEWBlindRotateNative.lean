/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FHEWBlindRotate
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for AP/FHEW Blind Rotation and Arbitrary-Secret PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the deterministic
AP/FHEW gadget-decomposed blind rotation and arbitrary-secret programmable bootstrapping pipeline
over `Negacyclic (ZMod q) d` and scalar `LWECiphertext n q` (background: [DucasMicciancio2015],
[MicciancioPolyakov2021]):

1. **Framed binary encoding and projection** (`encAPBootKeyResidues`, `apBootKeyResidues`): reuses
   `encBKResidues` and `bkResidues` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`
   with nested `encList` framing indexed by `(i, j, u - 1)` for nonzero base-`B_r` digits
   `u ∈ {1, ..., B_r - 1}` and every residue in binary (`encNat`).
2. **Iterative base-`B_r` blind rotation** (`apBlindRotateAccResidues`, `apBlindRotateResidues`):
   rotates `acc₀` by `X^{2 * d - b % (2 * d)}` (using `0` when `d = 0`), then folds over
   `bk.zip a`, threading `(acc, cur)` from `(acc, ai)` across `bk_i` with `u := cur % B_r`,
   `cur' := cur / B_r`, and one `rgswExternalProductResidues` call only when `0 < u && u < B_r`.
   Computing digits by iterated division avoids forming `B_r ^ j` and keeps `cur ≤ ai` in binary
   (`encNat`). Short-circuits `q = 0` to `([], [])` so accumulator sizes stay bounded for all
   `q : ℕ`.
3. **End-to-end arbitrary-secret PBS** (`apPBSResidues`): derives `n := ct_in.1.length` and chains
   `lweModSwitchResidues q (2 * d)`, `apBlindRotateResidues`, `sampleExtractResidues`, and
   `lweKeySwitchResidues`.

## Scope

This module provides native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.apBlindRotateAcc`, `TFHE.apBlindRotate`, and `TFHE.apPBS`. Only the ring degree
`d` uses unary `encUnary`; `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `B_r`, `b`, and all key, ciphertext,
and lookup-table residues use binary `encNat` (with `n` and `r` supplied by the input lists and
output dimension `ct_in.1.length`).

`apBlindRotateAccResidues_eq` and `apBlindRotateResidues_eq` hold under `d ≠ 0 → 0 < q` (agreeing
at `d = 0, q = 0` where both sides are `([], [])`); `apPBSResidues_eq` assumes `[NeZero d]` and
`[NeZero q]`. Boundary examples below confirm agreement on degenerate inputs and separation at
`q = 0` when `d ≠ 0`. Noise bounds, sampling, and security claims remain in separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encAPBootKeyResidues`: framed binary encoding
  (`encList (encList encBKResidues)`) for AP/FHEW bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.apBootKeyResidues`: canonical residue projection of `APBootKey`.
* `Cslib.Crypto.RLWE.TFHE.apBlindRotateAccResidues`,
  `Cslib.Crypto.RLWE.TFHE.apBlindRotateResidues`: native iterative base-`B_r` AP/FHEW blind
  rotation.
* `Cslib.Crypto.RLWE.TFHE.apPBSResidues`: native end-to-end arbitrary-secret AP/FHEW programmable
  bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.apBlindRotateAccResidues_eq` (`d ≠ 0 → 0 < q`),
  `Cslib.Crypto.RLWE.TFHE.apBlindRotateResidues_eq` (`d ≠ 0 → 0 < q`), and
  `Cslib.Crypto.RLWE.TFHE.apPBSResidues_eq` (`[NeZero d]`, `[NeZero q]`): exact semantic
  agreement with `TFHE.apBlindRotateAcc`, `TFHE.apBlindRotate`, and `TFHE.apPBS`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_apBlindRotateAccResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_apBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_apPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses with unary `d` and binary scalar parameters.

## References

Background references only.

* [L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption in Less Than a
  Second*][DucasMicciancio2015], EUROCRYPT 2015, Part I, LNCS 9056, pp. 617–640, Springer, 2015.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021, pp. 17–28, ACM, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Framed Binary Encoding and Projection -/

/-- Encoding of an AP/FHEW bootstrapping key residue table: nested `encList` framing around
`encBKResidues` (`encList (encList encBKResidues)`), indexed by LWE coordinate `i`, base-`B_r`
digit position `j`, and nonzero digit offset `u - 1` (`u ∈ {1, ..., B_r - 1}`), with every residue
encoded in binary (`encNat`). -/
abbrev encAPBootKeyResidues :
    List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))) ↪ List Bool :=
  encList (encList encBKResidues)

/-- Canonical residue table of an AP/FHEW bootstrapping key `APBootKey n d q ℓ B_r r`, indexed
by `(i, j, u - 1)` for nonzero base-`B_r` digits `u ∈ {1, ..., B_r - 1}`. -/
@[expose] def apBootKeyResidues {n d q ℓ B_r r : ℕ} (bk : APBootKey n d q ℓ B_r r) :
    List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin r => bkResidues (bk.keys i j)

/-! ### 2. Native Iterative Base-`B_r` Blind Rotation and PBS -/

/-- Native zero-digit-skipping AP/FHEW blind rotation on an accumulator residue pair `acc₀`.
Computes base-`B_r` digits by threading `cur' := cur / B_r` from `ai` without forming `B_r ^ j`,
calling `rgswExternalProductResidues` only when `0 < cur % B_r && cur % B_r < B_r`. Returns
`([], [])` when `q = 0` so output sizes stay bounded for all `q : ℕ`. -/
@[expose] def apBlindRotateAccResidues (d q b_g ℓ B_r : ℕ)
    (bk : List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))))
    (a : List ℕ) (b : ℕ) (acc₀ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let init := ctMonomialMulResidues d q (if d = 0 then 0 else 2 * d - b % (2 * d)) acc₀
    (bk.zip a).foldl
      (fun acc (bk_i, ai) =>
        (bk_i.foldl
          (fun (st : (List ℕ × List ℕ) × ℕ) row =>
            let u := st.2 % B_r
            let nextAcc :=
              if 0 < u && u < B_r then
                rgswExternalProductResidues d q b_g ℓ (row.getD (u - 1) ([], [])) st.1
              else st.1
            (nextAcc, st.2 / B_r))
          (acc, ai)).1)
      init

/-- Native zero-digit-skipping AP/FHEW blind rotation starting from the trivial accumulator
`(List.replicate d 0, tv)`. -/
@[expose] def apBlindRotateResidues (d q b_g ℓ B_r : ℕ)
    (bk : List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  apBlindRotateAccResidues d q b_g ℓ B_r bk a b (List.replicate d 0, tv)

/-- Native end-to-end arbitrary-secret AP/FHEW programmable bootstrapping: chains
`lweModSwitchResidues` to `2 * d`, `apBlindRotateResidues` on `tv`, `sampleExtractResidues`, and
`lweKeySwitchResidues` to output dimension `ct_in.1.length`. -/
@[expose] def apPBSResidues (d q b_g b_ks ℓ_br ℓ_ks B_r : ℕ)
    (bk : List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct_in : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct_in
  let acc := apBlindRotateResidues d q b_g ℓ_br B_r bk ct_ms.1 ct_ms.2 tv
  lweKeySwitchResidues d ct_in.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 3. Exact Semantic Equivalences -/

private theorem apDigitFold_zero_dim (q b_g ℓ B_r : ℕ)
    (rows : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (cur : ℕ) (acc : List ℕ × List ℕ) (hacc : acc.1 = [] ∧ acc.2 = []) :
    (rows.foldl (fun (st : (List ℕ × List ℕ) × ℕ) row =>
      let u := st.2 % B_r
      let nextAcc := if 0 < u && u < B_r then
        rgswExternalProductResidues 0 q b_g ℓ (row.getD (u - 1) ([], [])) st.1 else st.1
      (nextAcc, st.2 / B_r)) (acc, cur)).1 = ([], []) := by
  induction rows generalizing acc cur with
  | nil => exact Prod.ext hacc.1 hacc.2
  | cons row _ ih =>
    apply ih
    dsimp only
    split_ifs
    · have hout := rgswExternalProductResidues_bounds 0 q b_g ℓ (fun h => absurd rfl h)
        (row.getD (cur % B_r - 1) ([], [])) acc
      exact ⟨List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hout.1),
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hout.2.1)⟩
    · exact hacc

private theorem apDigitFoldResidues_eq {d q ℓ B_r : ℕ} [NeZero q] (b_g ai : ℕ) :
    ∀ (k : ℕ) (bk_i : Fin k → Fin (B_r - 1) → RGSWCiphertext d q ℓ) (acc : Ciphertext d q),
      (List.ofFn fun j : Fin k => bkResidues (bk_i j)).foldl
        (fun (st : (List ℕ × List ℕ) × ℕ) row =>
          let u := st.2 % B_r
          let nextAcc := if 0 < u && u < B_r then
            rgswExternalProductResidues d q b_g ℓ (row.getD (u - 1) ([], [])) st.1 else st.1
          (nextAcc, st.2 / B_r)) (ctResidues acc, ai) =
      (ctResidues (Fin.foldl k (fun acc' j =>
        let u := Radix.digit B_r ai j.val
        if hu : 0 < u ∧ u < B_r then
          materializeCiphertext (rgswExternalProduct b_g ℓ (bk_i j ⟨u - 1, by omega⟩) acc')
        else acc') acc), ai / B_r ^ k) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp
  | succ k ih =>
    intro bk_i acc
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Fin.foldl_succ_last, ih (fun j => bk_i j.castSucc) acc]
    refine Prod.ext ?_
      (by simpa only [Fin.val_last, pow_succ] using Nat.div_div_eq_div_mul ai _ B_r)
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [(Radix.digit_eq_div_pow_mod B_r ai k).symm]
    by_cases hu : 0 < Radix.digit B_r ai k ∧ Radix.digit B_r ai k < B_r
    · have hlt : Radix.digit B_r ai k - 1 < B_r - 1 := by omega
      have hlookup : (bkResidues (bk_i (Fin.last k))).getD (Radix.digit B_r ai k - 1) ([], []) =
          rgswResidues (bk_i (Fin.last k) ⟨Radix.digit B_r ai k - 1, hlt⟩) := by
        simp [bkResidues, List.getD_eq_getElem?_getD, hlt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_left hu, dite_eq_left hu, hlookup, rgswExternalProductResidues_eq,
        materializeCiphertext_eq]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_right hu, dite_eq_right hu]

/-- `apBlindRotateAccResidues` agrees with `TFHE.apBlindRotateAcc` whenever `d ≠ 0 → 0 < q`
(including `d = 0, q = 0`, where both sides equal `([], [])`). -/
theorem apBlindRotateAccResidues_eq {n d q ℓ B_r r : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bk : APBootKey n d q ℓ B_r r) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    apBlindRotateAccResidues d q b_g ℓ B_r (apBootKeyResidues bk) (polyResidues a) b.val
        (ctResidues acc₀) =
      ctResidues (apBlindRotateAcc b_g bk a b acc₀) := by
  by_cases hd : d = 0
  · subst hd
    by_cases hq0 : q = 0
    · subst hq0
      simp [apBlindRotateAccResidues, ctResidues, polyResidues]
    · rw [apBlindRotateAccResidues, ite_eq_right hq0]
      simp only [↓reduceIte, ctResidues, polyResidues, List.ofFn_zero]
      have hi : ctMonomialMulResidues 0 q 0 ([], []) = ([], []) := by
        simp [ctMonomialMulResidues, monomialMulResidues]
      rw [hi]
      generalize (apBootKeyResidues bk).zip (List.ofFn fun i => (a i).val) = l
      induction l with
      | nil => rfl
      | cons p _ ih =>
        rw [List.foldl_cons, apDigitFold_zero_dim q b_g ℓ B_r p.1 p.2 ([], []) ⟨rfl, rfl⟩]
        exact ih
  have : NeZero q := ⟨(hq hd).ne'⟩
  have hb : (if d = 0 then 0 else 2 * d - b.val % (2 * d)) = 2 * d - b.val := by
    let : NeZero (2 * d) := ⟨by omega⟩
    simp [hd, Nat.mod_eq_of_lt (ZMod.val_lt b)]
  have hzip : (apBootKeyResidues bk).zip (polyResidues a) =
      List.ofFn fun i : Fin n => (List.ofFn fun j : Fin r => bkResidues (bk.keys i j), (a i).val) :=
    List.ext_getElem (by simp [apBootKeyResidues, polyResidues]) fun _ _ _ => by
      simp [apBootKeyResidues, polyResidues]
  rw [apBlindRotateAccResidues, ite_eq_right (NeZero.ne q), hb, hzip, ctMonomialMulResidues_eq,
    apBlindRotateAcc, materializeCiphertext_eq]
  clear hb hzip
  generalize acc₀.mulConst (negacyclicMonomial (2 * d - b.val)) = init
  induction n generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.foldl_succ_last, ih ⟨fun i => bk.keys i.castSucc⟩ (fun i => a i.castSucc)]
    exact congrArg Prod.fst (apDigitFoldResidues_eq b_g (a (Fin.last m)).val r
      (bk.keys (Fin.last m)) _)

/-- `apBlindRotateResidues` agrees with `TFHE.apBlindRotate` whenever `d ≠ 0 → 0 < q` (including
`d = 0, q = 0`, where both sides equal `([], [])`). -/
theorem apBlindRotateResidues_eq {n d q ℓ B_r r : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bk : APBootKey n d q ℓ B_r r) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    apBlindRotateResidues d q b_g ℓ B_r (apBootKeyResidues bk) (polyResidues a) b.val
        (polyResidues tv.coeffs) =
      ctResidues (apBlindRotate b_g bk a b tv) := by
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [apBlindRotateResidues, hzero]
  change apBlindRotateAccResidues d q b_g ℓ B_r (apBootKeyResidues bk) (polyResidues a) b.val
    (ctResidues ⟨0, tv⟩) = _
  rw [apBlindRotateAccResidues_eq hq, apBlindRotate]

/-- `apPBSResidues` agrees with `TFHE.apPBS` for all nonzero `d` and `q`. -/
theorem apPBSResidues_eq {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (bk : APBootKey n d q ℓ_br B_r r) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) :
    apPBSResidues d q b_g b_ks ℓ_br ℓ_ks B_r (apBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (apPBS b_g b_ks bk ksk f ct_in) := by
  have hlen : (lweCtResidues ct_in).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [apPBSResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues,
    apBlindRotateResidues_eq (fun _ => NeZero.pos q), sampleExtractResidues_eq,
    lweKeySwitchResidues_eq, apPBS, materializeLWECt_eq]

/-! ### 4. Uniform Polynomial-Time Turing Machine Witnesses -/

private theorem apBaseDigits_foldl_eq (d q b_g ℓ B_r : ℕ)
    (rows : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (acc : List ℕ × List ℕ) (cur : ℕ) :
    ((rows.zip (Radix.baseDigits B_r rows.length cur)).flatMap fun (row, u) =>
      if 0 < u && u < B_r then [row.getD (u - 1) ([], [])] else []).foldl
      (fun a C => rgswExternalProductResidues d q b_g ℓ C a) acc =
    (rows.foldl (fun (st : (List ℕ × List ℕ) × ℕ) row =>
      let u := st.2 % B_r
      let nextAcc := if 0 < u && u < B_r then
        rgswExternalProductResidues d q b_g ℓ (row.getD (u - 1) ([], [])) st.1 else st.1
      (nextAcc, st.2 / B_r)) (acc, cur)).1 := by
  induction rows generalizing acc cur with
  | nil => simp [Radix.baseDigits]
  | cons _ _ ih =>
    rw [List.length_cons, Radix.baseDigits_succ, List.zip_cons_cons, List.flatMap_cons,
      List.foldl_append, List.foldl_cons]
    by_cases hu : (decide (0 < cur % B_r) && decide (cur % B_r < B_r)) = true
    · simpa only [hu, ↓reduceIte, List.foldl_cons, List.foldl_nil] using ih _ (cur / B_r)
    · simpa only [hu, Bool.false_eq_true, ↓reduceIte, List.foldl_nil] using ih acc (cur / B_r)

/-- `apBlindRotateAccResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_g`, `ℓ`, `B_r`, `b`, `bk`, `a`, and `acc₀`. -/
@[fun_prop]
theorem computableInPolyTime_apBlindRotateAccResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ B_r b : α → ℕ}
    {bk : α → List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))}
    {a : α → List ℕ} {acc₀ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hB_r : ComputableInPolyTime B_r enc encNat)
    (hbk : ComputableInPolyTime bk enc encAPBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat)) (hb : ComputableInPolyTime b enc encNat)
    (hacc₀ : ComputableInPolyTime acc₀ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => apBlindRotateAccResidues (d x) (q x) (b_g x) (ℓ x) (B_r x)
        (bk x) (a x) (b x) (acc₀ x))
      enc encCtResidues := by
  have hdB := by simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  let encQ := encProd encNat (encProd encBKResidues encNat)
  have hrow_ppt : ComputableInPolyTime (fun q => if 0 < q.2.2 && q.2.2 < q.1 then
      [q.2.1.getD (q.2.2 - 1) ([], [])] else []) encQ encBKResidues :=
    (ComputableInPolyTime.ite'
      (by realize_ppt : ComputableInPolyTime (fun q => decide (0 < q.2.2) && decide (q.2.2 < q.1))
        encQ encBool)
      ((ComputableInPolyTime.cons encRGSWResidues).comp
        ((ComputableInPolyTime.listGetD_binary (encA := encRGSWResidues) (encL := encBKResidues)
          ([], []) (by realize_ppt) (by realize_ppt)).prod (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => rfl
  have hdig : ComputableInPolyTime (fun p => Radix.baseDigits p.1 p.2.1.length p.2.2)
      (encProd encNat (encProd (encList encBKResidues) encNat)) (encList encNat) :=
    ComputableInPolyTime.baseDigits' (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hactive := ComputableInPolyTime.flatMapWith
    (ComputableInPolyTime.flatMapWith hrow_ppt (ComputableInPolyTime.fst _ _)
      (by realize_ppt : ComputableInPolyTime
        (fun p => p.2.1.zip (Radix.baseDigits p.1 p.2.1.length p.2.2)) _ _))
    hB_r (by realize_ppt : ComputableInPolyTime (fun x => (bk x).zip (a x)) enc
      (encList (encProd (encList encBKResidues) encNat)))
  let inv x (acc : List ℕ × List ℕ) :=
    acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)
  refine (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encA := encRGSWResidues) (encL := encBKResidues) (encB := encCtResidues)
    (par := fun x => ((d x, q x), (b_g x, ℓ x)))
    (init := fun x => if q x = 0 then ([], []) else ctMonomialMulResidues (d x) (q x)
      (if d x = 0 then 0 else 2 * d x - b x % (2 * d x)) (acc₀ x))
    (step := fun p acc C => if p.1.2 = 0 then ([], [])
      else rgswExternalProductResidues p.1.1 p.1.2 p.2.1 p.2.2 C acc)
    (by realize_ppt) hactive (by realize_ppt) (by realize_ppt) inv
    (fun x => by
      by_cases hqx : q x = 0
      · simp [inv, hqx]
      · simp only [inv, hqx, ↓reduceIte, ctMonomialMulResidues]
        have h (p : List ℕ) := monomialMulResidues_bounds (d x) (q x)
          (if d x = 0 then 0 else 2 * d x - b x % (2 * d x)) (fun _ => hqx) p
        exact ⟨(h _).1, (h _).1, (h _).2, (h _).2⟩)
    (fun x acc _ _ _ => by
      by_cases hqx : q x = 0
      · simp [inv, hqx]
      · simp only [inv, hqx, ↓reduceIte]
        exact rgswExternalProductResidues_bounds (d x) (q x) (b_g x) (ℓ x) (fun _ => hqx) _ acc)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) (by growth_poly)
    (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q x) acc hinv)).of_enc_eq
    fun x => congrArg encCtResidues <| by
      by_cases hqx : q x = 0
      · simpa only [apBlindRotateAccResidues, hqx, ↓reduceIte] using
          (List.foldl_fixed' (fun _ => rfl) _).symm
      · simp only [apBlindRotateAccResidues, hqx, ↓reduceIte]
        generalize ctMonomialMulResidues (d x) (q x)
          (if d x = 0 then 0 else 2 * d x - b x % (2 * d x)) (acc₀ x) = acc₁
        induction (bk x).zip (a x) generalizing acc₁ with
        | nil => rfl
        | cons p _ ih =>
          simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
          rw [apBaseDigits_foldl_eq (d x) (q x) (b_g x) (ℓ x) (B_r x) p.1]
          exact ih _

/-- `apBlindRotateResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_g`, `ℓ`, `B_r`, `b`, `bk`, `a`, and `tv`. -/
@[fun_prop]
theorem computableInPolyTime_apBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ B_r b : α → ℕ}
    {bk : α → List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hB_r : ComputableInPolyTime B_r enc encNat)
    (hbk : ComputableInPolyTime bk enc encAPBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat)) (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => apBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) (B_r x)
        (bk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  realize_ppt [apBlindRotateResidues]

/-- `apPBSResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ_br`, `ℓ_ks`, `B_r`, `bk`, `ksk`, `tv`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_apPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ_br ℓ_ks B_r : α → ℕ}
    {bk : α → List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ} {ct_in : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hB_r : ComputableInPolyTime B_r enc encNat)
    (hbk : ComputableInPolyTime bk enc encAPBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct_in : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => apPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ_br x) (ℓ_ks x) (B_r x)
        (bk x) (ksk x) (tv x) (ct_in x))
      enc encLWECtResidues := by
  realize_ppt [apPBSResidues]

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: active non-degenerate AP/FHEW PBS (`d = 4, n = 1, q = 17, B_r = 3, r = 2, ℓ_br = 2,
-- b_g = 3, ℓ_ks = 2, b_ks = 3`), non-binary secret `s_in = ![5]`, nonzero digits `u = 1` and
-- `u = 2`, nonzero `bk`, `ksk`, negacyclic LUT, and `ct_in = ⟨![15], 11⟩`, verifying
-- `apPBSResidues_eq` and pinning the exact concrete native output via `decide +kernel`.
private example :
    let s_in : Fin 1 → ℤ := ![5]
    let S : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![2, -1, 3, -2]
    let mkRGSW (idx : ℕ) (μ : Negacyclic (ZMod 17) 4) : RGSWCiphertext 4 17 2 :=
      { maskPart := fun c =>
          let a0 : Negacyclic (ZMod 17) 4 :=
            Negacyclic.ofCoeffs ![((idx * 2 + c.val + 1 : ℕ) : ZMod 17),
              ((idx + c.val * 3 + 2 : ℕ) : ZMod 17),
              ((idx * 3 + c.val * 2 + 4 : ℕ) : ZMod 17),
              ((idx + c.val + 5 : ℕ) : ZMod 17)]
          let e0 : Negacyclic (ZMod 17) 4 :=
            Negacyclic.ofCoeffs ![if (idx + c.val) % 2 = 0 then 1 else -1, 0,
              if c.val = 0 then 1 else -1, 0]
          ⟨a0, a0 * S - ((2 ^ (c.val * 3) : ℕ) : ZMod 17) • (μ * S) + e0⟩
        bodyPart := fun c =>
          let a1 : Negacyclic (ZMod 17) 4 :=
            Negacyclic.ofCoeffs ![((idx * 3 + c.val * 2 + 3 : ℕ) : ZMod 17),
              ((idx * 2 + c.val + 1 : ℕ) : ZMod 17),
              ((idx + c.val * 4 + 2 : ℕ) : ZMod 17),
              ((idx * 2 + c.val * 3 + 4 : ℕ) : ZMod 17)]
          let e1 : Negacyclic (ZMod 17) 4 :=
            Negacyclic.ofCoeffs ![0, if idx % 2 = 0 then 1 else -1, 0,
              if c.val = 0 then -1 else 1]
          ⟨a1, a1 * S + ((2 ^ (c.val * 3) : ℕ) : ZMod 17) • μ + e1⟩ }
    let bk : APBootKey 1 4 17 2 3 2 :=
      ⟨fun i j u =>
        mkRGSW (j.val * 2 + u.val)
          (negacyclicMonomial (((u.val + 1) * 3 ^ j.val * ((s_in i : ZMod 8).val)) % 8))⟩
    let ksk : LWEKeySwitchKey 4 1 17 2 :=
      ⟨fun j c =>
        let am : Fin 1 → ZMod 17 := ![((j.val * 3 + c.val * 2 + 1 : ℕ) : ZMod 17)]
        let ek : ZMod 17 := if (j.val + c.val) % 2 = 0 then 1 else -1
        ⟨am, am 0 * (s_in 0 : ZMod 17) + ((2 ^ (c.val * 3) : ℕ) : ZMod 17) * S.coeffs j + ek⟩⟩
    let f : ZMod (2 * 4) → ZMod 17 := fun x =>
      if x.val < 4 then ((x.val + 1 : ℕ) : ZMod 17) else -((x.val - 3 : ℕ) : ZMod 17)
    let ct_in : LWECiphertext 1 17 := ⟨![15], 11⟩
    apPBSResidues 4 17 3 3 2 2 3 (apBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (apPBS 3 3 bk ksk f ct_in) ∧
    (lweModSwitchResidues 17 8 (lweCtResidues ct_in)).1 = [7] ∧
    apPBSResidues 4 17 3 3 2 2 3 (apBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) = ([4], 9) :=
  ⟨apPBSResidues_eq 3 3 _ _ _ _, by decide +kernel, by decide +kernel⟩

-- W2: closed boundary agreement cases (`d = 0, q = 0` for `apBlindRotateAccResidues_eq` and
-- `apBlindRotateResidues_eq`; `n = 0`, `r = 0`, `B_r = 0`, `B_r = 1`, `q = 1`, `b_g = 0`,
-- `ℓ = 0`), plus concrete `≠` separations at `d = 1, q = 0` backing `d ≠ 0 → 0 < q` and
-- `[NeZero q]`.
private example :
    apBlindRotateAccResidues 0 0 0 0 0 [] [] 0 ([], []) =
      ctResidues (apBlindRotateAcc (n := 0) (d := 0) (q := 0) (ℓ := 0) (B_r := 0) (r := 0) 0
        ⟨Fin.elim0⟩ Fin.elim0 0 ⟨0, 0⟩) ∧
    apBlindRotateResidues 0 0 0 0 0 [] [] 0 [] =
      ctResidues (apBlindRotate (n := 0) (d := 0) (q := 0) (ℓ := 0) (B_r := 0) (r := 0) 0
        ⟨Fin.elim0⟩ Fin.elim0 0 0) ∧
    apBlindRotateAccResidues 2 1 0 0 0 [[]] [1] 0 ([0, 0], [0, 0]) = ([0, 0], [0, 0]) ∧
    apBlindRotateAccResidues 2 1 0 0 1 [[[]]] [1] 0 ([0, 0], [0, 0]) = ([0, 0], [0, 0]) ∧
    apBlindRotateAccResidues 1 0 0 0 0 [] [] 0 ([0], [0]) ≠
      ctResidues (apBlindRotateAcc (n := 0) (d := 1) (q := 0) (ℓ := 0) (B_r := 0) (r := 0) 0
        ⟨Fin.elim0⟩ Fin.elim0 0 ⟨0, 0⟩) ∧
    apBlindRotateResidues 1 0 0 0 0 [] [] 0 [0] ≠
      ctResidues (apBlindRotate (n := 0) (d := 1) (q := 0) (ℓ := 0) (B_r := 0) (r := 0) 0
        ⟨Fin.elim0⟩ Fin.elim0 0 0) ∧
    apPBSResidues 1 0 0 0 0 0 0 [] [] [1] ([], 0) ≠
      lweCtResidues (apPBS (n := 0) (d := 1) (q := 0) (ℓ_br := 0) (ℓ_ks := 0) (B_r := 0) (r := 0)
        0 0 ⟨Fin.elim0⟩ ⟨fun _ => Fin.elim0⟩ (fun _ => 1) ⟨Fin.elim0, 0⟩) := by
  refine ⟨apBlindRotateAccResidues_eq (n := 0) (d := 0) (q := 0) (ℓ := 0) (B_r := 0) (r := 0)
      (fun h => absurd rfl h) 0 ⟨Fin.elim0⟩ Fin.elim0 0 (0 : Ciphertext 0 0),
    apBlindRotateResidues_eq (n := 0) (d := 0) (q := 0) (ℓ := 0) (B_r := 0) (r := 0)
      (fun h => absurd rfl h) 0 ⟨Fin.elim0⟩ Fin.elim0 0 (0 : Negacyclic (ZMod 0) 0),
    by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun ct => ct.1.length) h
    simp [apBlindRotateAccResidues, ctResidues, polyResidues] at h1
  · intro h
    have h1 := congrArg (fun ct => ct.1.length) h
    simp [apBlindRotateResidues, apBlindRotateAccResidues, ctResidues, polyResidues] at h1
  · intro h
    have h1 := congrArg Prod.snd h
    rw [apPBS, materializeLWECt_eq, lweCtResidues, lweKeySwitch_body, sampleExtract_body,
      apBlindRotate, apBlindRotateAcc] at h1
    simp only [Fin.foldl_zero, Fin.sum_univ_zero, materializeCiphertext_eq, Ciphertext.mulConst,
      mul_one, apPBSResidues, apBlindRotateResidues, apBlindRotateAccResidues,
      lweKeySwitchResidues, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_nil,
      Option.getD_none, Nat.mod_zero, List.length_nil, Nat.min_zero, List.range_zero, List.map_nil,
      Int.natCast_zero, Int.emod_zero, lweModSwitch_body] at h1
    have hms0 : (ZMod.modulusSwitch 2 (0 : ZMod 0)).val = 0 := by simp [ZMod.modulusSwitch]
    rw [hms0] at h1
    revert h1
    decide +kernel

end Cslib.Crypto.RLWE.TFHE
