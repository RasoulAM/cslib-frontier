/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.HybridNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBS

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Signed and Approximate-Gadget TFHE PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the signed and approximate-gadget
TFHE programmable bootstrapping pipeline of
`CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedPBS.lean`:

1. **Approximate-signed RGSW external product and CMux (`approxSignedRGSWExtProdResidues`,
   `approxSignedRGSWCMuxResidues`):** composes `keySwitchApproxSignedResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/HybridNative.lean` with `ctNegResidues`,
   `ctAddResidues`, and `ctSubResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. Short-circuits to
   `(List.replicate d 0, List.replicate d 0)` when `d = 0`, `ℓ = 0`, or `b = 0`. Both semantic
   equivalences guard `0 < q` on `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 →`, holding unconditionally when any of `d`,
   `ℓ`, or `b` is `0`.
2. **Approximate-signed blind rotation (`approxSignedBlindRotateResidues`):** fails closed to
   `([], [])` when `d = 0` or `q = 0`, rotates `(List.replicate d 0, tv)` by `2 * d - b % (2 * d)`,
   and folds `approxSignedRGSWCMuxResidues` over `bk.zip a`, keeping every scalar parameter except
   `d` in binary (`encNat`).
3. **End-to-end approximate-signed PBS (`approxSignedPBSResidues`):** reuses
   `lweModSwitchResidues`, `sampleExtractResidues`, and `lweKeySwitchResidues`, deriving the
   output LWE dimension from `ct.1.length`.

## Scope

Reuses `encCtResidues`, `encRGSWResidues`, `encBKResidues`, `encLWEKSKResidues`, `encLWECtResidues`,
`ctResidues`, `rgswResidues`, `bkResidues`, `lweKSKResidues`, and `lweCtResidues` directly without
duplicate encoding aliases. Ring degree `d` uses unary `encUnary`; all other scalar parameters
(`q`, `b`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, and `shift`) use binary `encNat`.

Noise sampling, sub-Gaussian analysis, and computational or circular security reductions are out of
scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProdResidues`: native approximate-signed base-`2^b`
  RGSW external product dropping the lowest `shift` bits via `keySwitchApproxSignedResidues`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWCMuxResidues`: native homomorphic CMux gate using
  `approxSignedRGSWExtProdResidues`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedBlindRotateResidues`: native CMux blind rotation using
  `approxSignedRGSWCMuxResidues`, failing closed to `([], [])` at `q = 0`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBSResidues`: native end-to-end approximate-signed TFHE
  programmable bootstrapping deriving output dimension from `ct.1.length`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProdResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWCMuxResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedBlindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedPBSResidues_eq`: exact semantic agreement with the algebraic
  operations on canonical residue representations under their stated modulus guards (backed by the
  boundary and separating examples below).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxSignedRGSWExtProdResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxSignedRGSWCMuxResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxSignedBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxSignedPBSResidues`: uniform polynomial-time
  Turing machine witnesses with unary `d` and binary remaining scalar parameters.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75–92.
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 700–718.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Operations -/

/-- Native approximate-signed base-`2^b` RGSW external product dropping the lowest `shift` bits via
`keySwitchApproxSignedResidues`, `ctNegResidues`, and `ctAddResidues`, short-circuiting to
`(List.replicate d 0, List.replicate d 0)` when `d = 0`, `ℓ = 0`, or `b = 0`. -/
@[expose] def approxSignedRGSWExtProdResidues (d q b ℓ shift : ℕ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero := List.replicate d 0
  if d = 0 || ℓ = 0 || b = 0 then (zero, zero)
  else
    ctAddResidues q
      (ctNegResidues d q (keySwitchApproxSignedResidues d q b ℓ shift C.1 (ct.1, zero)))
      (ctNegResidues d q (keySwitchApproxSignedResidues d q b ℓ shift C.2 (ct.2, zero)))

/-- Native homomorphic CMux gate using `approxSignedRGSWExtProdResidues`:
`ct₀ + approxSignedRGSWExtProdResidues d q b ℓ shift C (ct₁ - ct₀)`. -/
@[expose] def approxSignedRGSWCMuxResidues (d q b ℓ shift : ℕ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct₀ ct₁ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctAddResidues q ct₀
    (approxSignedRGSWExtProdResidues d q b ℓ shift C (ctSubResidues q ct₁ ct₀))

/-- Native approximate-signed CMux blind rotation specializing `blindRotateAccWithResidues` to
`approxSignedRGSWCMuxResidues`, failing closed to `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def approxSignedBlindRotateResidues (d q b_g ℓ shift : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  blindRotateAccWithResidues d q (approxSignedRGSWCMuxResidues d q b_g ℓ shift)
    bk a b (List.replicate d 0, tv)

/-- Native end-to-end approximate-signed TFHE programmable bootstrapping: modulus-switches `ct` to
`2 * d`, runs `approxSignedBlindRotateResidues`, extracts coefficient `0`, and LWE key-switches to
dimension `ct.1.length`. -/
@[expose] def approxSignedPBSResidues (d q b_g shift b_ks ℓ ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let acc := approxSignedBlindRotateResidues d q b_g ℓ shift bk ct_ms.1 ct_ms.2 tv
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

private theorem approxSignedRGSWExtProdResidues_zero_of_param {d q b ℓ shift : ℕ}
    (h : d = 0 ∨ ℓ = 0 ∨ b = 0)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) :
    approxSignedRGSWExtProdResidues d q b ℓ shift C ct =
      (List.replicate d 0, List.replicate d 0) := by
  rcases h with rfl | rfl | rfl <;> simp [approxSignedRGSWExtProdResidues]

private theorem approxSignedRGSWExtProd_zero_of_param {d q b ℓ shift : ℕ}
    (h : d = 0 ∨ ℓ = 0 ∨ b = 0)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    approxSignedRGSWExtProd b ℓ shift C ct = 0 := by
  rcases h with rfl | rfl | rfl
  · ext i <;> exact i.elim0
  · ext <;> simp [approxSignedRGSWExtProd, keySwitchApproxSigned, keySwitchWith]
  · have hu0 : ∀ (a : Negacyclic (ZMod q) d) (j : Fin ℓ),
        approxSignedPolyDecomp 0 ℓ shift a j = 0 := by
      intro a j
      ext i
      simp [coeffs_approxSignedPolyDecomp, Radix.intDecomp_one_base]
    ext <;> simp [approxSignedRGSWExtProd, keySwitchApproxSigned, keySwitchWith, hu0]

/-- `approxSignedRGSWExtProdResidues` agrees with `approxSignedRGSWExtProd` on canonical residue
lists, guarding `0 < q` on `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 →` (holding unconditionally when `d = 0`,
`ℓ = 0`, or `b = 0`). -/
theorem approxSignedRGSWExtProdResidues_eq {d q ℓ : ℕ} (b shift : ℕ)
    (hq : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    approxSignedRGSWExtProdResidues d q b ℓ shift (rgswResidues C) (ctResidues ct) =
      ctResidues (approxSignedRGSWExtProd b ℓ shift C ct) := by
  by_cases hpar : d = 0 ∨ ℓ = 0 ∨ b = 0
  · rw [approxSignedRGSWExtProdResidues_zero_of_param hpar,
      approxSignedRGSWExtProd_zero_of_param hpar]
    simp [ctResidues, Negacyclic.coeffs_zero, polyResidues_zero]
  push Not at hpar
  have : NeZero q := ⟨(hq hpar.1 hpar.2.1 hpar.2.2).ne'⟩
  have h1 := keySwitchApproxSignedResidues_eq b shift ⟨C.maskPart⟩ ⟨ct.mask, 0⟩
  have h2 := keySwitchApproxSignedResidues_eq b shift ⟨C.bodyPart⟩ ⟨ct.body, 0⟩
  rw [approxSignedRGSWExtProdResidues,
    show (d = 0 || ℓ = 0 || b = 0) = false by simp [hpar.1, hpar.2.1, hpar.2.2],
    ite_eq_right Bool.false_ne_true]
  have hp0 (f : Negacyclic (ZMod q) d) :
      (polyResidues f.coeffs, List.replicate d 0) = ctResidues ⟨f, 0⟩ := by
    simp [ctResidues, Negacyclic.coeffs_zero, polyResidues_zero]
  change ctAddResidues q
      (ctNegResidues d q (keySwitchApproxSignedResidues d q b ℓ shift
        (kskResidues ⟨C.maskPart⟩) (polyResidues ct.mask.coeffs, List.replicate d 0)))
      (ctNegResidues d q (keySwitchApproxSignedResidues d q b ℓ shift
        (kskResidues ⟨C.bodyPart⟩) (polyResidues ct.body.coeffs, List.replicate d 0))) = _
  rw [hp0 ct.mask, hp0 ct.body, h1, h2, ctNegResidues_eq, ctNegResidues_eq, ctAddResidues_eq,
    approxSignedRGSWExtProd]

/-- `approxSignedRGSWCMuxResidues` agrees with `approxSignedRGSWCMux` on canonical residue lists,
guarding `0 < q` on `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 →` (holding unconditionally when `d = 0`, `ℓ = 0`, or
`b = 0`). -/
theorem approxSignedRGSWCMuxResidues_eq {d q ℓ : ℕ} (b shift : ℕ)
    (hq : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q)
    (C : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q) :
    approxSignedRGSWCMuxResidues d q b ℓ shift (rgswResidues C)
        (ctResidues ct₀) (ctResidues ct₁) =
      ctResidues (approxSignedRGSWCMux b ℓ shift C ct₀ ct₁) := by
  by_cases hpar : d = 0 ∨ ℓ = 0 ∨ b = 0
  · have hadd0 (f : Fin d → ZMod q) : addResidues q (polyResidues f) (List.replicate d 0) =
        polyResidues f :=
      List.ext_getElem (by simp [addResidues, polyResidues]) fun i hi _ => by
        have hid : i < d := by simpa [addResidues, polyResidues] using hi
        have hmod : (f ⟨i, hid⟩).val % q = (f ⟨i, hid⟩).val := by
          cases q with
          | zero => exact Nat.mod_zero _
          | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
        simp [addResidues, polyResidues, List.getElem_replicate, hmod]
    rw [approxSignedRGSWCMuxResidues, approxSignedRGSWExtProdResidues_zero_of_param hpar,
      approxSignedRGSWCMux, approxSignedRGSWExtProd_zero_of_param hpar]
    have hcz : ct₀ + 0 = ct₀ := by ext <;> simp
    rw [hcz]
    simp only [ctAddResidues, ctResidues, hadd0]
  push Not at hpar
  have : NeZero q := ⟨(hq hpar.1 hpar.2.1 hpar.2.2).ne'⟩
  rw [approxSignedRGSWCMuxResidues, ctSubResidues_eq, approxSignedRGSWExtProdResidues_eq b shift hq,
    ctAddResidues_eq, approxSignedRGSWCMux]

/-- `approxSignedBlindRotateResidues` agrees with `approxSignedBlindRotate` on canonical residue
lists, guarding `0 < q` on `d ≠ 0 →` (holding unconditionally at `d = 0, q = 0`). -/
theorem approxSignedBlindRotateResidues_eq {d q ℓ n : ℕ}
    (hq : d ≠ 0 → 0 < q) (b_g shift : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    approxSignedBlindRotateResidues d q b_g ℓ shift (bkResidues bk) (polyResidues a) b.val
        (polyResidues tv.coeffs) =
      ctResidues (approxSignedBlindRotate b_g shift bk a b tv) := by
  rw [approxSignedBlindRotateResidues,
    show (List.replicate d 0, polyResidues tv.coeffs) = ctResidues (⟨0, tv⟩ : Ciphertext d q) by
      simp [ctResidues, Negacyclic.coeffs_zero, polyResidues_zero],
    approxSignedBlindRotate]
  exact blindRotateAccWithResidues_eq hq
    (approxSignedRGSWCMuxResidues d q b_g ℓ shift) (approxSignedRGSWCMux b_g ℓ shift)
    (fun hd => approxSignedRGSWCMuxResidues_eq b_g shift (fun _ _ _ => hq hd))
    bk a b ⟨0, tv⟩

/-- `approxSignedPBSResidues` agrees with `approxSignedPBS` on canonical residue representations
for every nonzero `d` and `q`. -/
theorem approxSignedPBSResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g shift b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    approxSignedPBSResidues d q b_g shift b_ks ℓ ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (approxSignedPBS b_g shift b_ks bk ksk f ct) := by
  have hlen : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [approxSignedPBSResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues,
    approxSignedBlindRotateResidues_eq (fun _ => NeZero.pos q),
    sampleExtractResidues_eq, lweKeySwitchResidues_eq, approxSignedPBS]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

private theorem approxSignedRGSWCMuxResidues_bounds (d q b ℓ shift : ℕ) (hq : q ≠ 0)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct₀ ct₁ : List ℕ × List ℕ) (h0 : ct₀.1.length ≤ d ∧ ct₀.2.length ≤ d) :
    let out := approxSignedRGSWCMuxResidues d q b ℓ shift C ct₀ ct₁
    out.1.length ≤ d ∧ out.2.length ≤ d ∧
      (∀ r ∈ out.1, r < q) ∧ (∀ r ∈ out.2, r < q) := by
  have hadd (l₁ l₂ : List ℕ) (h₁ : l₁.length ≤ d) :
      (addResidues q l₁ l₂).length ≤ d ∧ ∀ r ∈ addResidues q l₁ l₂, r < q :=
    ⟨by simpa [addResidues] using (Nat.min_le_left _ _).trans h₁, fun _ hr =>
      let ⟨_, _, heq⟩ := List.mem_map.mp hr
      heq ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩
  have h1 := hadd ct₀.1
    (approxSignedRGSWExtProdResidues d q b ℓ shift C (ctSubResidues q ct₁ ct₀)).1 h0.1
  have h2 := hadd ct₀.2
    (approxSignedRGSWExtProdResidues d q b ℓ shift C (ctSubResidues q ct₁ ct₀)).2 h0.2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- `approxSignedRGSWExtProdResidues` is computable in polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `shift`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedRGSWExtProdResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ shift : α → ℕ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => approxSignedRGSWExtProdResidues (d x) (q x) (b x) (ℓ x) (shift x) (C x) (ct x))
      enc encCtResidues := by
  realize_ppt [approxSignedRGSWExtProdResidues]

/-- `approxSignedRGSWCMuxResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `shift`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedRGSWCMuxResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ shift : α → ℕ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct₀ ct₁ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (hct₀ : ComputableInPolyTime ct₀ enc encCtResidues)
    (hct₁ : ComputableInPolyTime ct₁ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => approxSignedRGSWCMuxResidues (d x) (q x) (b x) (ℓ x) (shift x)
        (C x) (ct₀ x) (ct₁ x))
      enc encCtResidues := by
  realize_ppt [approxSignedRGSWCMuxResidues]

/-- `approxSignedBlindRotateResidues` is computable in polynomial time with unary `d` and binary
`q`, `b_g`, `ℓ`, `shift`, `b`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ shift b : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => approxSignedBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) (shift x)
        (bk x) (a x) (b x) (tv x))
      enc encCtResidues :=
  computableInPolyTime_blindRotateAccWithResidues hd hq hbk ha hb (by realize_ppt)
    (by realize_ppt)
    (fun x C acc rot _ hqx hacc _ =>
      approxSignedRGSWCMuxResidues_bounds (d x) (q x) (b_g x) (ℓ x) (shift x) hqx
        C acc rot ⟨hacc.1, hacc.2.1⟩)

/-- `approxSignedPBSResidues` is computable in polynomial time with unary `d` and binary `q`,
`b_g`, `shift`, `b_ks`, `ℓ`, `ℓ_ks`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g shift b_ks ℓ ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hshift : ComputableInPolyTime shift enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => approxSignedPBSResidues (d x) (q x) (b_g x) (shift x) (b_ks x) (ℓ x) (ℓ_ks x)
        (bk x) (ksk x) (tv x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [approxSignedPBSResidues]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

private def witSPPoly (a b : ℕ) : Negacyclic (ZMod 16) 2 :=
  Negacyclic.ofCoeffs ![a, b]

private def witSPC : RGSWCiphertext 2 16 2 :=
  ⟨![⟨witSPPoly 3 5, witSPPoly 7 11⟩, ⟨witSPPoly 2 9, witSPPoly 13 6⟩],
   ![⟨witSPPoly 4 1, witSPPoly 5 10⟩, ⟨witSPPoly 6 15, witSPPoly 8 3⟩]⟩

private def witSPCt₀ : Ciphertext 2 16 := ⟨witSPPoly 1 4, witSPPoly 9 2⟩
private def witSPCt₁ : Ciphertext 2 16 := ⟨witSPPoly 12 7, witSPPoly 3 14⟩
private def witSPBK : Fin 1 → RGSWCiphertext 2 16 2 := ![witSPC]
private def witSPLWEKSK : LWEKeySwitchKey 2 1 16 2 :=
  ⟨![![⟨![3], 7⟩, ⟨![9], 5⟩], ![⟨![11], 2⟩, ⟨![4], 13⟩]]⟩
private def witSPLUT : ZMod 4 → ZMod 16 := fun x => if x.val < 2 then 3 else 13
private def witSPLWECt : LWECiphertext 1 16 := ⟨![5], 9⟩

-- Active nontrivial witnesses for both `shift = 2` (approximate signed) and `shift = 0` (exact
-- signed) at `d = 2, n = 1, q = 16, b_g = 2, ℓ = 2`, pinning concrete residue outputs and checking
-- semantic agreement across all four operations.
private example :
    approxSignedRGSWExtProdResidues 2 16 2 2 2 (rgswResidues witSPC) (ctResidues witSPCt₁) =
        ([8, 14], [2, 8]) ∧
      approxSignedRGSWCMuxResidues 2 16 2 2 2 (rgswResidues witSPC)
          (ctResidues witSPCt₀) (ctResidues witSPCt₁) = ([12, 1], [3, 10]) ∧
      approxSignedBlindRotateResidues 2 16 2 2 2 (bkResidues witSPBK)
          (polyResidues (fun _ : Fin 1 => (1 : ZMod 4))) 1
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) = ([15, 4], [9, 2]) ∧
      approxSignedPBSResidues 2 16 2 2 2 2 2 (bkResidues witSPBK) (lweKSKResidues witSPLWEKSK)
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) (lweCtResidues witSPLWECt) =
        ([10], 0) ∧
      approxSignedPBSResidues 2 16 2 0 2 2 2 (bkResidues witSPBK) (lweKSKResidues witSPLWEKSK)
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) (lweCtResidues witSPLWECt) =
        ([2], 5) := by
  decide

private example :
    approxSignedRGSWExtProdResidues 2 16 2 2 2 (rgswResidues witSPC) (ctResidues witSPCt₁) =
        ctResidues (approxSignedRGSWExtProd 2 2 2 witSPC witSPCt₁) ∧
      approxSignedRGSWCMuxResidues 2 16 2 2 2 (rgswResidues witSPC)
          (ctResidues witSPCt₀) (ctResidues witSPCt₁) =
        ctResidues (approxSignedRGSWCMux 2 2 2 witSPC witSPCt₀ witSPCt₁) ∧
      approxSignedBlindRotateResidues 2 16 2 2 2 (bkResidues witSPBK)
          (polyResidues (fun _ : Fin 1 => (1 : ZMod 4))) 1
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) =
        ctResidues (approxSignedBlindRotate 2 2 witSPBK (fun _ => 1) 1 (testPoly witSPLUT)) ∧
      approxSignedPBSResidues 2 16 2 2 2 2 2 (bkResidues witSPBK) (lweKSKResidues witSPLWEKSK)
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) (lweCtResidues witSPLWECt) =
        lweCtResidues (approxSignedPBS 2 2 2 witSPBK witSPLWEKSK witSPLUT witSPLWECt) ∧
      approxSignedPBSResidues 2 16 2 0 2 2 2 (bkResidues witSPBK) (lweKSKResidues witSPLWEKSK)
          (polyResidues (testPoly (d := 2) witSPLUT).coeffs) (lweCtResidues witSPLWECt) =
        lweCtResidues (approxSignedPBS 2 0 2 witSPBK witSPLWEKSK witSPLUT witSPLWECt) :=
  ⟨approxSignedRGSWExtProdResidues_eq 2 2 (fun _ _ _ => by decide) witSPC witSPCt₁,
   approxSignedRGSWCMuxResidues_eq 2 2 (fun _ _ _ => by decide) witSPC witSPCt₀ witSPCt₁,
   approxSignedBlindRotateResidues_eq (fun _ => by decide) 2 2 witSPBK (fun _ => 1) 1
     (testPoly (d := 2) witSPLUT),
   approxSignedPBSResidues_eq 2 2 2 witSPBK witSPLWEKSK witSPLUT witSPLWECt,
   approxSignedPBSResidues_eq 2 0 2 witSPBK witSPLWEKSK witSPLUT witSPLWECt⟩

-- Boundary agreement witnesses (`d = 0`, `ℓ = 0`, `b = 0` at `q = 0`, and `q = 1`).
private example :
    (∀ (C : RGSWCiphertext 0 0 1) (ct : Ciphertext 0 0),
      approxSignedRGSWExtProdResidues 0 0 1 1 0 (rgswResidues C) (ctResidues ct) =
        ctResidues (approxSignedRGSWExtProd 1 1 0 C ct)) ∧
    (∀ (C : RGSWCiphertext 2 0 0) (ct : Ciphertext 2 0),
      approxSignedRGSWExtProdResidues 2 0 2 0 1 (rgswResidues C) (ctResidues ct) =
        ctResidues (approxSignedRGSWExtProd 2 0 1 C ct)) ∧
    (∀ (C : RGSWCiphertext 2 0 2) (ct₀ ct₁ : Ciphertext 2 0),
      approxSignedRGSWCMuxResidues 2 0 0 2 0 (rgswResidues C) (ctResidues ct₀) (ctResidues ct₁) =
        ctResidues (approxSignedRGSWCMux 0 2 0 C ct₀ ct₁)) ∧
    (∀ (bk : Fin 1 → RGSWCiphertext 0 0 1) (a : Fin 1 → ZMod 0) (b : ZMod 0)
        (tv : Negacyclic (ZMod 0) 0),
      approxSignedBlindRotateResidues 0 0 1 1 0 (bkResidues bk) (polyResidues a) b.val
          (polyResidues tv.coeffs) =
        ctResidues (approxSignedBlindRotate 1 0 bk a b tv)) ∧
    (∀ (bk : Fin 1 → RGSWCiphertext 2 1 1) (ksk : LWEKeySwitchKey 2 1 1 1)
        (f : ZMod 4 → ZMod 1) (ct : LWECiphertext 1 1),
      approxSignedPBSResidues 2 1 1 0 1 1 1 (bkResidues bk) (lweKSKResidues ksk)
          (polyResidues (testPoly (d := 2) f).coeffs) (lweCtResidues ct) =
        lweCtResidues (approxSignedPBS 1 0 1 bk ksk f ct)) :=
  ⟨fun C ct => approxSignedRGSWExtProdResidues_eq 1 0 (fun hd => (hd rfl).elim) C ct,
   fun C ct => approxSignedRGSWExtProdResidues_eq 2 1 (fun _ hℓ => (hℓ rfl).elim) C ct,
   fun C ct₀ ct₁ => approxSignedRGSWCMuxResidues_eq 0 0 (fun _ _ hb => (hb rfl).elim) C ct₀ ct₁,
   fun bk a b tv => approxSignedBlindRotateResidues_eq (fun hd => (hd rfl).elim) 1 0 bk a b tv,
   fun bk ksk f ct => approxSignedPBSResidues_eq 1 0 1 bk ksk f ct⟩

-- Concrete `q = 0` separating counterexamples backing every kept guard.
private example :
    let C1 : RGSWCiphertext 1 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1], 0⟩], ![⟨0, 0⟩]⟩
    let ct0 : Ciphertext 1 0 := ⟨0, 0⟩
    let ct1 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], 0⟩
    let bk0 : Fin 0 → RGSWCiphertext 1 0 1 := Fin.elim0
    let ksk0 : LWEKeySwitchKey 1 1 0 0 := ⟨fun _ r => r.elim0⟩
    approxSignedRGSWExtProdResidues 1 0 1 1 0 (rgswResidues C1) (ctResidues ct1) ≠
        ctResidues (approxSignedRGSWExtProd 1 1 0 C1 ct1) ∧
      approxSignedRGSWCMuxResidues 1 0 1 1 0 (rgswResidues C1) (ctResidues ct0) (ctResidues ct1) ≠
        ctResidues (approxSignedRGSWCMux 1 1 0 C1 ct0 ct1) ∧
      approxSignedBlindRotateResidues 1 0 1 1 0 (bkResidues bk0)
          (polyResidues (Fin.elim0 : Fin 0 → ZMod 2)) 0
          (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) ≠
        ctResidues (approxSignedBlindRotate 1 0 bk0 Fin.elim0 0 0) ∧
      approxSignedPBSResidues 1 0 0 0 0 0 0 (bkResidues (fun _ : Fin 1 => C1))
          (lweKSKResidues ksk0)
          (polyResidues (testPoly (d := 1) (fun _ : ZMod 2 => (1 : ZMod 0))).coeffs)
          (lweCtResidues (⟨![0], 0⟩ : LWECiphertext 1 0)) ≠
        lweCtResidues (approxSignedPBS 0 0 0 (fun _ => C1) ksk0 (fun _ => 1) ⟨![0], 0⟩) := by
  intro C1 ct0 ct1 bk0 ksk0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p => p.1.getD 0 0) h
    simp only [ctResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some] at h1
    revert h1
    decide
  · intro h
    have h1 := congrArg (fun p => p.1.getD 0 0) h
    simp only [ctResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some] at h1
    revert h1
    decide
  · intro h
    have hlen := congrArg (fun p => p.1.length) h
    simp [approxSignedBlindRotateResidues, blindRotateAccWithResidues, ctResidues,
      polyResidues] at hlen
  · intro h
    have h2 := congrArg Prod.snd h
    have hn : (approxSignedPBSResidues 1 0 0 0 0 0 0 (bkResidues (fun _ : Fin 1 => C1))
        (lweKSKResidues ksk0)
        (polyResidues (testPoly (d := 1) (fun _ : ZMod 2 => (1 : ZMod 0))).coeffs)
        (lweCtResidues (⟨![0], 0⟩ : LWECiphertext 1 0))).2 = 0 := by decide
    have hs : (approxSignedPBS 0 0 0 (fun _ => C1) ksk0 (fun _ => 1) ⟨![0], 0⟩).body = 1 := by
      simp only [approxSignedPBS, lweKeySwitch_body, sampleExtract_body, approxSignedBlindRotate,
        blindRotateAccWith_eq, approxSignedRGSWCMux,
        approxSignedRGSWExtProd_zero_of_param (Or.inr (Or.inr rfl)), Fin.foldl_succ, Fin.foldl_zero,
        testPoly, Fin.sum_univ_zero]
      have hms0 : (lweModSwitch 2 (⟨![0], 0⟩ : LWECiphertext 1 0)).body = 0 := by
        simp [lweModSwitch_body, ZMod.modulusSwitch]
      simp only [hms0, Ciphertext.mulConst, Negacyclic.negacyclicMonomial, mul_one, Nat.reduceMul,
        Ciphertext.body_add, Ciphertext.body_zero, add_zero, Fin.isValue, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_const_zero, sub_zero]
      decide
    rw [hn] at h2
    simp only [lweCtResidues, hs] at h2
    exact absurd h2 (by decide)

end Cslib.Crypto.RLWE.TFHE
