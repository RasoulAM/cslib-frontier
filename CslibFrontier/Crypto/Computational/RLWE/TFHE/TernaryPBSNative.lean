/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TernaryPBS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Ternary-Secret TFHE PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the parallel GINX
ternary-secret TFHE programmable bootstrapping pipeline in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/TernaryPBS.lean`:

1. **Key encoding and residue projection** (`encTernaryBootKeyResidues`, `ternaryBootKeyResidues`):
   pair-framed binary residue encoding and canonical projection of `(bk.pos, bk.neg)`, reusing
   `encBKResidues` and `bkResidues`.
2. **Parallel ternary GINX step and blind rotation** (`ternaryStepResidues`,
   `ternaryBlindRotateResidues`): fails closed to `([], [])` when `d = 0` or `q = 0`, reusing
   `ctMonomialMulResidues`, `ctSubResidues`, `ctAddResidues`, and `rgswExternalProductResidues`.
   Folding over `(bk.1.zip bk.2).zip a` eliminates any unary `n` parameter.
3. **End-to-end ternary PBS** (`ternaryPBSResidues`): composes `lweModSwitchResidues`,
   `ternaryBlindRotateResidues`, `sampleExtractResidues`, and `lweKeySwitchResidues`, deriving the
   output LWE dimension from `ct.1.length` so only ring degree `d` uses unary `encUnary`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `ternaryStep`, `ternaryBlindRotate`, and `ternaryPBS`. Only ring degree `d` uses
unary `encUnary`; `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `a_i`, `b`, keys, vectors, lookup tables, and
ciphertexts all use binary `encNat`. Noise sampling, sub-Gaussian analysis, and computational
security reductions belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encTernaryBootKeyResidues`: pair-framed binary residue encoding for
  paired RGSW bootstrapping keys `(bkPos, bkNeg)`.
* `Cslib.Crypto.RLWE.TFHE.ternaryBootKeyResidues`: canonical residue projection of
  `TernaryBootKey`.
* `Cslib.Crypto.RLWE.TFHE.ternaryStepResidues`: native parallel two-external-product GINX step.
* `Cslib.Crypto.RLWE.TFHE.ternaryBlindRotateResidues`: native parallel GINX ternary blind
  rotation folding over `(bk.1.zip bk.2).zip a`.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBSResidues`: native end-to-end ternary-secret TFHE programmable
  bootstrapping deriving output dimension from `ct.1.length`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.ternaryStepResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.ternaryBlindRotateResidues_eq`: exact semantic agreement with
  `ternaryStep` and `ternaryBlindRotate` whenever `d ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBSResidues_eq`: exact semantic agreement with `ternaryPBS` for
  nonzero `d` and `0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_ternaryStepResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_ternaryBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_ternaryPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses with unary `d` and binary remaining scalar parameters.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [N. Gama, M. Izabachène, P. Q. Nguyen, and X. Xie, *Structural Lattice Reduction: Generalized
  Worst-Case to Average-Case Reductions and Homomorphic
  Cryptosystems*][GamaIzabacheneNguyenXie2016], Advances in Cryptology – EUROCRYPT 2016, Part II,
  LNCS 9666, pp. 528–558, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], Proceedings of the 9th Workshop on Encrypted Computing
  and Applied Homomorphic Cryptography (WAHC 2021), pp. 17–28, ACM, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Encoding and Native Ternary PBS Operations -/

/-- Pair-framed binary residue encoding of a ternary bootstrapping key `(bkPos, bkNeg)`, reusing
`encBKResidues` on both halves. -/
abbrev encTernaryBootKeyResidues :
    (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) ↪ List Bool :=
  encProd encBKResidues encBKResidues

/-- Canonical residue projection `(bkResidues bk.pos, bkResidues bk.neg)` of a `TernaryBootKey`. -/
@[expose] def ternaryBootKeyResidues {d q ℓ n : ℕ} (bk : TernaryBootKey d q ℓ n) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  (bkResidues bk.pos, bkResidues bk.neg)

/-- Native parallel two-external-product GINX step over degree-`d` residue lists. Fails closed to
`([], [])` when `d = 0` or `q = 0`. -/
@[expose] def ternaryStepResidues (d q b_g ℓ : ℕ)
    (bkPos bkNeg : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (a_i : ℕ)
    (acc : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    let diffPos := ctSubResidues q (ctMonomialMulResidues d q a_i acc) acc
    let negE := (2 * d - a_i % (2 * d)) % (2 * d)
    let diffNeg := ctSubResidues q (ctMonomialMulResidues d q negE acc) acc
    ctAddResidues q
      (ctAddResidues q acc (rgswExternalProductResidues d q b_g ℓ bkPos diffPos))
      (rgswExternalProductResidues d q b_g ℓ bkNeg diffNeg)

/-- Native parallel GINX ternary blind rotation folding `ternaryStepResidues` over
`(bk.1.zip bk.2).zip a`. Fails closed to `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def ternaryBlindRotateResidues (d q b_g ℓ : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    ((bk.1.zip bk.2).zip a).foldl
      (fun acc ((pos_i, neg_i), a_i) => ternaryStepResidues d q b_g ℓ pos_i neg_i a_i acc)
      (ctMonomialMulResidues d q (2 * d - b % (2 * d)) (List.replicate d 0, tv))

/-- Native end-to-end ternary-secret TFHE programmable bootstrapping: mod-switches `ct` to `2 * d`,
runs `ternaryBlindRotateResidues` on `lut`, extracts coefficient `0`, and runs
`lweKeySwitchResidues` to output dimension `ct.1.length`. -/
@[expose] def ternaryPBSResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let acc := ternaryBlindRotateResidues d q b_g ℓ bk ct_ms.1 ct_ms.2 lut
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

/-- `ternaryStepResidues` agrees with `ternaryStep` whenever `d ≠ 0 → 0 < q` (including
`d = 0, q = 0`, where both sides equal `([], [])`). -/
theorem ternaryStepResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bkPos bkNeg : RGSWCiphertext d q ℓ) (a_i : ZMod (2 * d)) (acc : Ciphertext d q) :
    ternaryStepResidues d q b_g ℓ (rgswResidues bkPos) (rgswResidues bkNeg) a_i.val
        (ctResidues acc) =
      ctResidues (ternaryStep b_g bkPos bkNeg a_i acc) := by
  by_cases hd : d = 0
  · subst hd
    simp [ternaryStepResidues, ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd).ne'⟩
  have : NeZero (2 * d) := ⟨by omega⟩
  have hneg : (2 * d - a_i.val % (2 * d)) % (2 * d) = (-a_i).val := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt a_i), ← ZMod.neg_val']
  simp only [ternaryStepResidues, hd, NeZero.ne q, or_self, Bool.or_eq_true, decide_eq_true_eq,
    ↓reduceIte, hneg, ctMonomialMulResidues_eq, ctSubResidues_eq, rgswExternalProductResidues_eq,
    ctAddResidues_eq, ternaryStep, materializeCiphertext_eq]

/-- `ternaryBlindRotateResidues` agrees with `ternaryBlindRotate` whenever `d ≠ 0 → 0 < q`
(including `d = 0, q = 0`, where both sides equal `([], [])`). -/
theorem ternaryBlindRotateResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bk : TernaryBootKey d q ℓ n) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    ternaryBlindRotateResidues d q b_g ℓ (ternaryBootKeyResidues bk) (polyResidues a) b.val
        (polyResidues tv.coeffs) =
      ctResidues (ternaryBlindRotate b_g bk a b tv) := by
  by_cases hd : d = 0
  · subst hd
    simp [ternaryBlindRotateResidues, ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd).ne'⟩
  have : NeZero (2 * d) := ⟨by omega⟩
  have hzip : ((ternaryBootKeyResidues bk).1.zip (ternaryBootKeyResidues bk).2).zip
      (polyResidues a) =
      List.ofFn fun i : Fin n => ((rgswResidues (bk.pos i), rgswResidues (bk.neg i)), (a i).val) :=
    by
      simp only [ternaryBootKeyResidues, bkResidues, polyResidues,
        Cslib.ForMathlib.List.zip_ofFn]
  rw [ternaryBlindRotateResidues, ite_eq_right (by simp [hd, NeZero.ne q]), hzip,
    ← polyResidues_zero (d := d) (q := q),
    ← Negacyclic.coeffs_zero,
    show (polyResidues (0 : Negacyclic (ZMod q) d).coeffs, polyResidues tv.coeffs) =
      ctResidues ⟨0, tv⟩ from rfl,
    Nat.mod_eq_of_lt (ZMod.val_lt b), ctMonomialMulResidues_eq, ternaryBlindRotate,
    materializeCiphertext_eq]
  clear hzip
  simp only [Ciphertext.mulConst, mul_zero]
  generalize ({ mask := 0, body := negacyclicMonomial (2 * d - b.val) * tv } : Ciphertext d q) =
    init
  induction n generalizing init with
  | zero => simp [List.ofFn_zero, Fin.foldl_zero]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.foldl_succ_last, ih ⟨fun i => bk.pos i.castSucc, fun i => bk.neg i.castSucc⟩
        (fun i => a i.castSucc)]
    exact ternaryStepResidues_eq hq b_g (bk.pos (Fin.last k)) (bk.neg (Fin.last k))
      (a (Fin.last k)) _

/-- `ternaryPBSResidues` agrees with `ternaryPBS` for nonzero `d` and `0 < q`. -/
theorem ternaryPBSResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (bk : TernaryBootKey d q ℓ n) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    ternaryPBSResidues d q b_g b_ks ℓ ℓ_ks (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (ternaryPBS b_g b_ks bk ksk f ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlen : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [ternaryPBSResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues,
    ternaryBlindRotateResidues_eq (fun _ => hq), sampleExtractResidues_eq,
    lweKeySwitchResidues_eq, ternaryPBS, materializeLWECt_eq]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `ternaryStepResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `ℓ`, and `a_i`. -/
@[fun_prop]
theorem computableInPolyTime_ternaryStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ a_i : α → ℕ}
    {bkPos bkNeg : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {acc : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbkPos : ComputableInPolyTime bkPos enc encRGSWResidues)
    (hbkNeg : ComputableInPolyTime bkNeg enc encRGSWResidues)
    (ha_i : ComputableInPolyTime a_i enc encNat)
    (hacc : ComputableInPolyTime acc enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ternaryStepResidues (d x) (q x) (b_g x) (ℓ x) (bkPos x) (bkNeg x) (a_i x) (acc x))
      enc encCtResidues := by
  realize_ppt [ternaryStepResidues]

/-- `ternaryBlindRotateResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_g`, `ℓ`, and `b`. -/
@[fun_prop]
theorem computableInPolyTime_ternaryBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ b : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbk : ComputableInPolyTime bk enc encTernaryBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => ternaryBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) (bk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  have hdB := by simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  let par (x : α) := ((d x, q x), (b_g x, ℓ x))
  let init (x : α) := if d x = 0 ∨ q x = 0 then ([], [])
    else ctMonomialMulResidues (d x) (q x) (2 * d x - b x % (2 * d x))
      (List.replicate (d x) 0, tv x)
  let step (p : (ℕ × ℕ) × (ℕ × ℕ)) (acc : List ℕ × List ℕ)
      (e : ((List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
        (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) × ℕ) :=
    let ((pos_i, neg_i), a_i) := e
    ternaryStepResidues p.1.1 p.1.2 p.2.1 p.2.2 pos_i neg_i a_i acc
  let inv (x : α) (acc : List ℕ × List ℕ) :=
    acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)
  refine (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encA := encProd (encProd encRGSWResidues encRGSWResidues) encNat)
    (encL := encList (encProd (encProd encRGSWResidues encRGSWResidues) encNat))
    (encB := encCtResidues)
    (par := par) (list := fun x => ((bk x).1.zip (bk x).2).zip (a x)) (init := init) (step := step)
    (by realize_ppt) (by realize_ppt)
    (by
      dsimp only [init]
      realize_ppt)
    (by
      dsimp only [step]
      realize_ppt) inv
    (fun x => by
      by_cases h : d x = 0 ∨ q x = 0
      · simp [inv, init, h]
      · have hne : d x ≠ 0 ∧ q x ≠ 0 := not_or.mp h
        simp only [inv, init, h, ↓reduceIte, ctMonomialMulResidues]
        have hm (p : List ℕ) := monomialMulResidues_bounds (d x) (q x)
          (2 * d x - b x % (2 * d x)) (fun _ => hne.2) p
        exact ⟨(hm _).1, (hm _).1, (hm _).2, (hm _).2⟩)
    (fun x acc ⟨⟨_, neg_i⟩, a_i⟩ _ _ => by
      by_cases h : d x = 0 ∨ q x = 0
      · simp [inv, step, par, ternaryStepResidues, h]
      · have hne : d x ≠ 0 ∧ q x ≠ 0 := not_or.mp h
        have hadd (l₁ l₂ : List ℕ) (hl : l₂.length ≤ d x) :
            (addResidues (q x) l₁ l₂).length ≤ d x ∧ ∀ r ∈ addResidues (q x) l₁ l₂, r < q x :=
          ⟨by simpa [addResidues] using (Nat.min_le_right l₁.length l₂.length).trans hl, fun _ hr =>
            let ⟨_, _, heq⟩ := List.mem_map.mp hr
            heq ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hne.2)⟩
        have hb := rgswExternalProductResidues_bounds (d x) (q x) (b_g x) (ℓ x) (fun _ => hne.2)
          neg_i (ctSubResidues (q x) (ctMonomialMulResidues (d x) (q x)
            ((2 * d x - a_i % (2 * d x)) % (2 * d x)) acc) acc)
        simp only [inv, step, par, ternaryStepResidues, Bool.or_eq_true, decide_eq_true_eq, h,
          ↓reduceIte, ctAddResidues]
        exact ⟨(hadd _ _ hb.1).1, (hadd _ _ hb.2.1).1, (hadd _ _ hb.1).2, (hadd _ _ hb.2.1).2⟩)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) (by growth_poly)
    (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q x) acc hinv)).of_enc_eq
    fun x => congrArg encCtResidues <| by
      by_cases h : d x = 0 ∨ q x = 0
      · simp only [ternaryBlindRotateResidues, init, step, par, ternaryStepResidues, h,
          Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
        exact (List.foldl_fixed' (fun ⟨⟨_, _⟩, _⟩ => by simp) _).symm
      · simp only [ternaryBlindRotateResidues, init, step, par, h,
          Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]

/-- `ternaryPBSResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ`, and `ℓ_ks`. -/
@[fun_prop]
theorem computableInPolyTime_ternaryPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encTernaryBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => ternaryPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (bk x) (ksk x) (lut x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [ternaryPBSResidues]

/-! ### 4. Concrete Active and Boundary Examples -/

-- Non-degenerate active example on even modulus `q = 16` (`d = 2, n = 2, b_g = 2, ℓ = 2,
-- b_ks = 2, ℓ_ks = 2`, ternary secret `![1, -1]` exercising both `+1` and `-1`, nonzero keys, LUT,
-- and input ciphertext) verifying all three `*_eq` theorems and pinning explicit outputs.
private example :
    let p (c0 c1 : ℕ) : Negacyclic (ZMod 16) 2 := Negacyclic.ofCoeffs ![c0, c1]
    let S : Negacyclic (ZMod 16) 2 := p 1 3
    let s : Fin 2 → ℤ := ![1, -1]
    let mkKSK (t a0 a1 err : Negacyclic (ZMod 16) 2) : KeySwitchKey 2 16 2 :=
      ⟨fun j => ⟨if j.val = 0 then a0 else a1,
        (if j.val = 0 then a0 else a1) * S + (2 ^ (j.val * 2) : ZMod 16) • t + err⟩⟩
    let mkRGSW (m a00 a01 a10 a11 err : Negacyclic (ZMod 16) 2) : RGSWCiphertext 2 16 2 :=
      ⟨(mkKSK (-m * S) a00 a01 err).entries, (mkKSK m a10 a11 err).entries⟩
    let bk : TernaryBootKey 2 16 2 2 :=
      ⟨![mkRGSW 1 (p 1 2) (p 3 1) (p 2 1) (p 1 3) (p 1 0),
         mkRGSW 0 (p 2 0) (p 1 2) (p 3 2) (p 0 1) (p 0 1)],
       ![mkRGSW 0 (p 1 1) (p 2 3) (p 1 2) (p 2 0) (p 1 0),
         mkRGSW 1 (p 3 0) (p 1 1) (p 2 2) (p 1 0) (p 0 1)]⟩
    let ksk : LWEKeySwitchKey 2 2 16 2 :=
      ⟨fun j r =>
        let m : Fin 2 → ZMod 16 :=
          if j.val = 0 then (if r.val = 0 then ![1, 2] else ![2, 1])
          else (if r.val = 0 then ![3, 1] else ![1, 3])
        let e : ZMod 16 := if j.val = r.val then 1 else 0
        ⟨m, (m 0 * (s 0 : ZMod 16) + m 1 * (s 1 : ZMod 16)) +
          (2 ^ (r.val * 2) : ZMod 16) * S.coeffs j + e⟩⟩
    let f : ZMod (2 * 2) → ZMod 16 := fun k => if k.val = 0 then 3 else 7
    let tv : Negacyclic (ZMod 16) 2 := p 3 7
    let acc0 : Ciphertext 2 16 := ⟨p 2 5, p 1 9⟩
    let a : Fin 2 → ZMod 4 := ![1, 3]
    let ct_in : LWECiphertext 2 16 := ⟨![5, 11], 7⟩
    (ternaryStepResidues 2 16 2 2 (rgswResidues (bk.pos 0)) (rgswResidues (bk.neg 0))
        (a 0).val (ctResidues acc0) =
        ctResidues (ternaryStep 2 (bk.pos 0) (bk.neg 0) (a 0) acc0) ∧
      ternaryStepResidues 2 16 2 2 (rgswResidues (bk.pos 0)) (rgswResidues (bk.neg 0))
        (a 0).val (ctResidues acc0) = ([15, 6], [10, 13])) ∧
    (ternaryBlindRotateResidues 2 16 2 2 (ternaryBootKeyResidues bk) (polyResidues a) 1
        (polyResidues tv.coeffs) =
        ctResidues (ternaryBlindRotate 2 bk a 1 tv) ∧
      ternaryBlindRotateResidues 2 16 2 2 (ternaryBootKeyResidues bk) (polyResidues a) 1
        (polyResidues tv.coeffs) = ([9, 2], [7, 6])) ∧
    (ternaryPBSResidues 2 16 2 2 2 2 (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
        lweCtResidues (ternaryPBS 2 2 bk ksk f ct_in) ∧
      ternaryPBSResidues 2 16 2 2 2 2 (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) = ([0, 3], 11)) := by
  intro p S s mkKSK mkRGSW bk ksk f tv acc0 a ct_in
  exact ⟨⟨ternaryStepResidues_eq (fun _ => by decide) 2 _ _ _ acc0, by decide +kernel⟩,
    ⟨ternaryBlindRotateResidues_eq (fun _ => by decide) 2 bk a 1 tv, by decide +kernel⟩,
    ⟨ternaryPBSResidues_eq (by decide) 2 2 bk ksk f ct_in, by decide +kernel⟩⟩

-- Boundary agreements (`d = 0, q = 0`, `n = 0, q = 16`, `q = 1`) and concrete `≠` separations at
-- `d = 1, q = 0` for all three `*_eq` theorems.
private example :
    (∀ (bp bn : RGSWCiphertext 0 0 0) (a_i : ZMod 0) (acc : Ciphertext 0 0),
      ternaryStepResidues 0 0 0 0 (rgswResidues bp) (rgswResidues bn) a_i.val (ctResidues acc) =
        ctResidues (ternaryStep 0 bp bn a_i acc)) ∧
    (∀ (bk : TernaryBootKey 0 0 0 0) (a : Fin 0 → ZMod 0) (b : ZMod 0)
        (tv : Negacyclic (ZMod 0) 0),
      ternaryBlindRotateResidues 0 0 0 0 (ternaryBootKeyResidues bk) (polyResidues a) b.val
          (polyResidues tv.coeffs) =
        ctResidues (ternaryBlindRotate 0 bk a b tv)) ∧
    (∀ (bk : TernaryBootKey 2 16 2 0) (a : Fin 0 → ZMod 4) (b : ZMod 4)
        (tv : Negacyclic (ZMod 16) 2),
      ternaryBlindRotateResidues 2 16 2 2 (ternaryBootKeyResidues bk) (polyResidues a) b.val
          (polyResidues tv.coeffs) =
        ctResidues (ternaryBlindRotate 2 bk a b tv)) ∧
    (∀ (bk : TernaryBootKey 2 16 2 0) (ksk : LWEKeySwitchKey 2 0 16 2)
        (f : ZMod (2 * 2) → ZMod 16) (ct : LWECiphertext 0 16),
      ternaryPBSResidues 2 16 2 2 2 2 (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
          (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
        lweCtResidues (ternaryPBS 2 2 bk ksk f ct)) ∧
    (∀ (bp bn : RGSWCiphertext 1 1 0) (a_i : ZMod 2) (acc : Ciphertext 1 1),
      ternaryStepResidues 1 1 0 0 (rgswResidues bp) (rgswResidues bn) a_i.val (ctResidues acc) =
        ctResidues (ternaryStep 0 bp bn a_i acc)) ∧
    (∀ (bk : TernaryBootKey 1 1 0 0) (a : Fin 0 → ZMod 2) (b : ZMod 2)
        (tv : Negacyclic (ZMod 1) 1),
      ternaryBlindRotateResidues 1 1 0 0 (ternaryBootKeyResidues bk) (polyResidues a) b.val
          (polyResidues tv.coeffs) =
        ctResidues (ternaryBlindRotate 0 bk a b tv)) ∧
    (∀ (bk : TernaryBootKey 1 1 0 0) (ksk : LWEKeySwitchKey 1 0 1 0)
        (f : ZMod (2 * 1) → ZMod 1) (ct : LWECiphertext 0 1),
      ternaryPBSResidues 1 1 0 0 0 0 (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
          (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
        lweCtResidues (ternaryPBS 0 0 bk ksk f ct)) ∧
    (let bp : RGSWCiphertext 1 0 0 := ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
     let acc : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
     ternaryStepResidues 1 0 0 0 (rgswResidues bp) (rgswResidues bp) 0 (ctResidues acc) ≠
       ctResidues (ternaryStep 0 bp bp 0 acc)) ∧
    (let bk : TernaryBootKey 1 0 0 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
     let tv : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
     ternaryBlindRotateResidues 1 0 0 0 (ternaryBootKeyResidues bk)
         (polyResidues (Fin.elim0 : Fin 0 → ZMod 2)) 0 (polyResidues tv.coeffs) ≠
       ctResidues (ternaryBlindRotate 0 bk Fin.elim0 0 tv)) ∧
    (let bk : TernaryBootKey 1 0 0 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
     let ksk : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ j => Fin.elim0 j⟩
     let f : ZMod (2 * 1) → ZMod 0 := fun k => if k.val = 0 then 1 else -1
     let ct : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
     ternaryPBSResidues 1 0 0 0 0 0 (ternaryBootKeyResidues bk) (lweKSKResidues ksk)
         (polyResidues (testPoly f).coeffs) (lweCtResidues ct) ≠
       lweCtResidues (ternaryPBS 0 0 bk ksk f ct)) := by
  refine ⟨fun bp bn a_i acc => ternaryStepResidues_eq (fun hd => absurd rfl hd) 0 bp bn a_i acc,
    fun bk a b tv => ternaryBlindRotateResidues_eq (fun hd => absurd rfl hd) 0 bk a b tv,
    fun bk a b tv => ternaryBlindRotateResidues_eq (fun _ => by decide) 2 bk a b tv,
    fun bk ksk f ct => ternaryPBSResidues_eq (by decide) 2 2 bk ksk f ct,
    fun bp bn a_i acc => ternaryStepResidues_eq (fun _ => by decide) 0 bp bn a_i acc,
    fun bk a b tv => ternaryBlindRotateResidues_eq (fun _ => by decide) 0 bk a b tv,
    fun bk ksk f ct => ternaryPBSResidues_eq (by decide) 0 0 bk ksk f ct,
    ?_, ?_, ?_⟩
  · intro bp acc h
    have h1 := congrArg (fun p => p.1.length) h
    simp [ternaryStepResidues, ctResidues, polyResidues] at h1
  · intro bk tv h
    have h1 := congrArg (fun p => p.1.length) h
    simp [ternaryBlindRotateResidues, ctResidues, polyResidues] at h1
  · intro bk ksk f ct h
    have h2 := congrArg Prod.snd h
    have hms : (lweModSwitch (2 * 1) ct).body = 0 := by
      have h1 := congrArg Prod.snd (lweModSwitchResidues_eq (q' := 2 * 1) ct)
      have h0 : (lweModSwitchResidues 0 (2 * 1) (lweCtResidues ct)).2 = 0 := by decide +kernel
      rw [h0] at h1
      exact ZMod.val_injective (2 * 1) (by simpa [lweCtResidues] using h1.symm)
    simp only [ternaryPBSResidues, ternaryBlindRotateResidues, sampleExtractResidues,
      sampleExtractAtResidues, lweKeySwitchResidues, ternaryPBS, lweCtResidues,
      materializeLWECt_eq, lweKeySwitch_body, sampleExtract_body, ternaryBlindRotate,
      materializeCiphertext_eq, hms, ct, ksk, f, testPoly, Fin.foldl_zero,
      Fin.sum_univ_zero, ZMod.val_zero, Bool.or_eq_true, decide_eq_true_eq] at h2
    revert h2
    decide +kernel

end Cslib.Crypto.RLWE.TFHE
