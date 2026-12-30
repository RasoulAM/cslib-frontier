/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGVSchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansionNative
public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Crypto.Computational.RLWE.TreePackNative
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Residue Arithmetic for Exact Packed BGV ↔ TFHE Scheme Switching

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the deterministic bidirectional packed
BGV ↔ TFHE scheme-switching and slotwise lookup-table operations in
`CslibFrontier/Crypto/Computational/RLWE/BGVSchemeSwitch.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [ChenDaiKimSong2021],
[ChillottiGamaGeorgievaIzabachene2016], [SmartVercauteren2014]), reusing
`SlotBatching.fullLinearResidues`, `KeySwitch.ctScalarMulResidues`,
`TreePack.packLWEsScaledResidues`, `SchemeSwitch.lweEvalLUTResidues`,
`SchemeSwitch.sampleExtractAtResidues_eq_schemeSwitch`, `TFHE.sampleExtractAtResidues`,
`CoeffExpansion.expandKeyResidues`, `encCtResidues`, `encKeySwitchKeyResidues`,
`encLWECtResidues`, `encLWEKSKResidues`, `encBKResidues`, and `encIntPolyList` without adding
duplicate encoding aliases or wrapper defs:

1. **`BGV slots → MSB-scaled LWE` (`bgvSlotsToLWEResidues`, `bgvSlotsToLWEResidues_eq`)**: composes
   `SlotBatching.fullLinearResidues`, `ctScalarMulResidues q ((q / t : ℕ) : ℤ)`, and
   `TFHE.sampleExtractAtResidues` over `List.range d`, holding unconditionally for all `m, t, q, b,
   ℓ, n₁, n₂ : ℕ` (including `q = 0`, where `0 / t = 0` collapses both sides to all-zero LWE
   ciphertexts, and `t = 0`, where `q / 0 = 0`).
2. **`MSB-scaled LWE → BGV slots` (`lweToBGVSlotsResidues`, `lweToBGVSlotsResidues_eq`)**: composes
   `TreePack.packLWEsScaledResidues`, `ctScalarMulResidues q (t : ℤ)`, and
   `SlotBatching.fullLinearResidues`, guarded by `n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 0 → 0 < q` and
   `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → ¬ q ∣ t → Odd q` (holding unconditionally when `n₁ = 0`, `n₂ = 0`,
   or `q ∣ t` — including `t = 0`, `q = 0, t = 0`, and `m = 1, q = 2, t = 2` — and for even `q > 0`
   at `m = 0`).
3. **Slotwise LUT evaluation (`bgvEvalLUTResidues`, `bgvEvalLUTResidues_eq`)**: composes
   `bgvSlotsToLWEResidues`, `List.map (SchemeSwitch.lweEvalLUTResidues ...)`, and
   `lweToBGVSlotsResidues`, under the same exact guards as `lweToBGVSlotsResidues_eq`.
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping plaintext modulus `t`, ciphertext modulus `q`, gadget bit-widths, digit
   counts, keys, diagonals, test polynomials, and ciphertexts in binary (`encNat` / `encIntBin`);
   only ring degree `d = 2 ^ m` uses unary `encUnary` (with `n := bk.length` derived inside
   `lweEvalLUTResidues`).

## Scope

This module provides native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `BGVSchemeSwitch.bgvSlotsToLWE`, `BGVSchemeSwitch.lweToBGVSlots`, and
`BGVSchemeSwitch.bgvEvalLUT`. CRT slot encodings, noise-bound proofs, flatness conditions,
non-negacyclic LUT extensions, sampling, and security claims remain outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWEResidues`: native `BGV slots → MSB-scaled LWE`
  switching.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.lweToBGVSlotsResidues`: native `MSB-scaled LWE → BGV slots`
  switching.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvEvalLUTResidues`: native end-to-end slotwise BGV
  negacyclic LUT evaluation.

## Main results

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWEResidues_eq`: unconditional exact algebraic
  agreement theorem for `bgvSlotsToLWEResidues`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.lweToBGVSlotsResidues_eq`,
  `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvEvalLUTResidues_eq`: exact algebraic agreement theorems
  with zero-collapse, divisibility (`q ∣ t`), and odd-modulus guards.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.computableInPolyTime_bgvSlotsToLWEResidues`,
  `Cslib.Crypto.RLWE.BGVSchemeSwitch.computableInPolyTime_lweToBGVSlotsResidues`,
  `Cslib.Crypto.RLWE.BGVSchemeSwitch.computableInPolyTime_bgvEvalLUTResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], Applied Cryptography and Network Security (ACNS 2021),
  Lecture Notes in Computer Science, vol. 12726, pp. 460–479, Springer, 2021.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57–81, Springer, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGVSchemeSwitch

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.SchemeSwitch Cslib.Crypto.RLWE.SlotBatching
open Cslib.Crypto.RLWE.TFHE Cslib.Crypto.RLWE.TreePack Turing.MultiTapeTM

/-! ### 1. Native BGV ↔ TFHE Scheme-Switching and LUT Operations -/

/-- Native `BGV slots → MSB-scaled LWE` switching: applies `SlotBatching.fullLinearResidues`,
scales by `((q / t : ℕ) : ℤ)` via `ctScalarMulResidues`, and extracts all `d` scalar LWE
ciphertexts via `TFHE.sampleExtractAtResidues`. -/
@[expose] def bgvSlotsToLWEResidues (d t q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List (List ℕ × ℕ) :=
  let ct_lin := fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct
  let ct_sc := ctScalarMulResidues q ((q / t : ℕ) : ℤ) ct_lin
  (List.range d).map fun r => sampleExtractAtResidues d q r ct_sc

/-- Native `MSB-scaled LWE → BGV slots` switching: packs `cts` via
`TreePack.packLWEsScaledResidues`, scales by `(t : ℤ)` via `ctScalarMulResidues`, and applies
`SlotBatching.fullLinearResidues`. -/
@[expose] def lweToBGVSlotsResidues (d t q b_pk b ℓ_pk ℓ : ℕ)
    (expKeys babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let packed := packLWEsScaledResidues d q b_pk ℓ_pk expKeys cts
  let scaled := ctScalarMulResidues q (t : ℤ) packed
  fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross scaled

/-- Native end-to-end slotwise BGV LUT evaluation: composes `bgvSlotsToLWEResidues`,
`List.map (SchemeSwitch.lweEvalLUTResidues ...)`, and `lweToBGVSlotsResidues`. -/
@[expose] def bgvEvalLUTResidues (d t q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSameS2C diagCrossS2C : List (List (List ℤ)))
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ)
    (expKeys : List (List (List ℕ × List ℕ)))
    (diagSameC2S diagCrossC2S : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let cts := bgvSlotsToLWEResidues d t q b ℓ babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let evaled := cts.map (lweEvalLUTResidues d q b_g b_ks ℓ_g ℓ_ks bk ksk tv)
  lweToBGVSlotsResidues d t q b_pk b ℓ_pk ℓ expKeys babyKeys giantKeys swapKey
    diagSameC2S diagCrossC2S evaled

/-! ### 2. Exact Semantic Equivalences -/

private theorem ctScalarMulResidues_dvd {q t : ℕ} (hdvd : q ∣ t) (ct : List ℕ × List ℕ) :
    ctScalarMulResidues q (t : ℤ) ct =
      (List.replicate ct.1.length 0, List.replicate ct.2.length 0) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hmap (l : List ℕ) :
      l.map (fun (r : ℕ) => (((q * k : ℕ) : ℤ) * (r : ℤ) % (q : ℤ)).toNat) =
        List.replicate l.length 0 :=
    List.ext_getElem (by simp) fun i hi _ => by
      have hil : i < l.length := by simpa using hi
      have hm : ((q * k : ℕ) : ℤ) * (l[i] : ℤ) % (q : ℤ) = 0 := by
        push_cast
        rw [mul_assoc]
        exact Int.mul_emod_right _ _
      simp only [List.getElem_map, List.getElem_replicate]
      rw [hm]
      rfl
  exact Prod.ext (hmap ct.1) (hmap ct.2)

private theorem fullLinear_zero_ct {m q b ℓ n₁ n₂ : ℕ}
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) :
    fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ⟨0, 0⟩ = ⟨0, 0⟩ := by
  apply Ciphertext.ext <;>
    simp [fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
      Ciphertext.mapAut, Ciphertext.mulConst]

private theorem sampleExtractAtResidues_zero_ct (d q r l₁ l₂ : ℕ) :
    sampleExtractAtResidues d q r (List.replicate l₁ 0, List.replicate l₂ 0) =
      (List.replicate d 0, 0) := by
  apply Prod.ext
  · refine List.ext_getElem (by simp [sampleExtractAtResidues]) fun j _ _ => ?_
    simp [sampleExtractAtResidues, List.getElem?_getD_replicate_default_eq]
  · simp [sampleExtractAtResidues, List.getElem?_getD_replicate_default_eq]

private theorem foldl_addResidues_zero_of_len (d q : ℕ) (l : List (List ℕ))
    (hl : ∀ x ∈ l, x = List.replicate d 0) :
    l.foldl (addResidues q) (List.replicate d 0) = List.replicate d 0 := by
  have hstep : addResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hl x (by simp), hstep]
    exact ih fun y hy => hl y (by simp [hy])

private theorem fullLinearResidues_length (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ)) (diagSame diagCross : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) :
    (fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct).1.length = d ∧
    (fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct).2.length = d := by
  have hfold (acc : List ℕ) (hacc : acc.length = d) (xs : List (List ℕ))
      (hxs : ∀ x ∈ xs, x.length = d) : (xs.foldl (addResidues q) acc).length = d := by
    induction xs generalizing acc with
    | nil => exact hacc
    | cons x xs ih =>
      exact ih _ (by simp [addResidues, hacc, hxs x (by simp)]) fun y hy => hxs y (by simp [hy])
  have hproj (xs : List ℕ) (f : ℕ → List ℕ × List ℕ) (p : List ℕ × List ℕ → List ℕ)
      (hp : ∀ j, (p (f j)).length = d) :
      (((xs.map f).map p).foldl (addResidues q) (List.replicate d 0)).length = d :=
    hfold _ List.length_replicate _ fun _ hx => by
      obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact hp j
  have hrot (j : ℕ) (k : List (List ℕ × List ℕ)) (c : List ℕ × List ℕ)
      (hc : c.1.length = d ∧ c.2.length = d) :
      (rotStepResidues d q b ℓ j k c).1.length = d ∧
      (rotStepResidues d q b ℓ j k c).2.length = d := by
    by_cases hj : j = 0
    · simpa [rotStepResidues, hj] using hc
    · simp [rotStepResidues, hj, automorphKeySwitchResidues, keySwitchResidues,
        keySwitchWithResidues, subResidues, padResidues, negacyclicInnerResidues]
  have hbsgs (diag : List (List (List ℤ))) (c : List ℕ × List ℕ) :
      (bsgsDiagResidues d q b ℓ babyKeys giantKeys diag c).1.length = d ∧
      (bsgsDiagResidues d q b ℓ babyKeys giantKeys diag c).2.length = d :=
    let hg (i : ℕ) := hrot (i * babyKeys.length) (giantKeys.getD i []) _
      ⟨hproj _ _ Prod.fst fun _ => by simp [ctMulConstResidues, negacyclicMulResidues],
       hproj _ _ Prod.snd fun _ => by simp [ctMulConstResidues, negacyclicMulResidues]⟩
    ⟨hproj _ _ Prod.fst fun i => (hg i).1, hproj _ _ Prod.snd fun i => (hg i).2⟩
  exact ⟨by simp [fullLinearResidues, ctAddResidues, addResidues, (hbsgs diagSame ct).1,
      (hbsgs diagCross _).1],
    by simp [fullLinearResidues, ctAddResidues, addResidues, (hbsgs diagSame ct).2,
      (hbsgs diagCross _).2]⟩

private theorem negacyclicMulResidues_zero_of_or (d q n : ℕ) (a b : List ℕ)
    (h : a = List.replicate n 0 ∨ b = List.replicate n 0) :
    negacyclicMulResidues d q a b = List.replicate d 0 := by
  have hz : mulZJet (2 * d) ((a.take d).map Int.ofNat) ((b.take d).map Int.ofNat) =
      List.replicate (2 * d) 0 :=
    List.ext_getElem (by simp [mulZJet, ForMathlib.Polynomial.CoeffList.mulJet]) fun _ _ _ => by
      rcases h with rfl | rfl <;>
        simp [mulZJet, ForMathlib.Polynomial.CoeffList.mulJet,
          ForMathlib.Polynomial.CoeffList.cauchyCoeff, List.take_replicate,
          List.getElem?_getD_replicate_default_eq]
  unfold negacyclicMulResidues
  dsimp only
  rw [hz]
  exact List.ext_getElem (by simp) fun _ _ _ => by
    simp [List.getElem?_getD_replicate_default_eq]

private theorem automorphKeySwitchResidues_zero_ct (d q b ℓ k l₁ l₂ : ℕ)
    (ksk : List (List ℕ × List ℕ)) :
    automorphKeySwitchResidues d q b ℓ k ksk (List.replicate l₁ 0, List.replicate l₂ 0) =
      (List.replicate d 0, List.replicate d 0) := by
  have hgal (k' n : ℕ) :
      galoisAutomorphResidues d q k' (List.replicate n 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [galoisAutomorphResidues]) fun _ _ _ => by
      simp [galoisAutomorphResidues, List.getElem?_getD_replicate_default_eq]
  have hinner (rs : List (List ℕ)) (n : ℕ) :
      negacyclicInnerResidues d q (polyDecompResidues d q b n (List.replicate d 0)) rs =
        List.replicate d 0 :=
    List.ext_getElem (by simp [negacyclicInnerResidues]) fun _ _ _ => by
      simp only [negacyclicInnerResidues, List.getElem_map, List.getElem_range,
        List.getElem_replicate]
      refine Nat.eq_zero_of_le_zero ((Nat.mod_le _ _).trans ?_)
      refine le_of_eq (List.sum_eq_zero fun _ hx => ?_)
      obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, _, hpu⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      have hp1 : p.1 = List.replicate d 0 :=
        hpu.symm.trans <| List.ext_getElem (by simp) fun _ _ _ => by
          simp [List.getElem?_getD_replicate_default_eq]
      rw [negacyclicMulResidues_zero_of_or d q d p.1 p.2 (Or.inl hp1)]
      simp [List.getElem?_getD_replicate_default_eq]
  have hpad (n : ℕ) : padResidues d q (List.replicate n 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [padResidues]) fun _ _ _ => by
      simp [padResidues, List.getElem?_getD_replicate_default_eq]
  have hsub : subResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues]
  simp [automorphKeySwitchResidues, keySwitchResidues, keySwitchWithResidues, hgal, hinner,
    hpad, hsub]

private theorem fullLinearResidues_zero_ct (d q b ℓ l₁ l₂ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ)) (diagSame diagCross : List (List (List ℤ))) :
    fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross
        (List.replicate l₁ 0, List.replicate l₂ 0) =
      (List.replicate d 0, List.replicate d 0) := by
  have hfproj (xs : List (List ℕ × List ℕ))
      (hxs : ∀ p ∈ xs, p = (List.replicate d 0, List.replicate d 0)) :
      ((xs.map Prod.fst).foldl (addResidues q) (List.replicate d 0),
       (xs.map Prod.snd).foldl (addResidues q) (List.replicate d 0)) =
        (List.replicate d 0, List.replicate d 0) :=
    Prod.ext
      (foldl_addResidues_zero_of_len d q _ fun _ hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp [hxs p hp])
      (foldl_addResidues_zero_of_len d q _ fun _ hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp [hxs p hp])
  have hrot (j n₁ n₂ : ℕ) (k : List (List ℕ × List ℕ)) :
      rotStepResidues d q b ℓ j k (List.replicate n₁ 0, List.replicate n₂ 0) =
        (if j = 0 then (List.replicate n₁ 0, List.replicate n₂ 0)
         else (List.replicate d 0, List.replicate d 0)) := by
    by_cases hj : j = 0 <;> simp [rotStepResidues, hj, automorphKeySwitchResidues_zero_ct]
  have hbsgs (diag : List (List (List ℤ))) (n₁ n₂ : ℕ) :
      bsgsDiagResidues d q b ℓ babyKeys giantKeys diag (List.replicate n₁ 0, List.replicate n₂ 0) =
        (List.replicate d 0, List.replicate d 0) :=
    hfproj _ fun _ hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      dsimp only
      rw [hfproj _ fun _ hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        rw [List.getD_eq_getElem?_getD (l := List.map _ _),
          List.getElem?_eq_getElem (by simpa using List.mem_range.mp hj), Option.getD_some,
          List.getElem_map, List.getElem_range, hrot]
        simp only [ctMulConstResidues]
        split_ifs <;>
          exact Prod.ext (negacyclicMulResidues_zero_of_or _ _ _ _ _ (Or.inr rfl))
            (negacyclicMulResidues_zero_of_or _ _ _ _ _ (Or.inr rfl))]
      simp [hrot]
  have hadd : addResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]
  simp [fullLinearResidues, hbsgs, automorphKeySwitchResidues_zero_ct, ctAddResidues, hadd]

/-- `bgvSlotsToLWEResidues` agrees with `bgvSlotsToLWE` unconditionally for all `m, t, q, b, ℓ,
n₁, n₂ : ℕ` (at `q = 0`, `q / t = 0` collapses both sides to all-zero LWE ciphertexts; when
`n₁ = 0` or `n₂ = 0`, `fullLinear` collapses both sides to zero). -/
theorem bgvSlotsToLWEResidues_eq {m t q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    bgvSlotsToLWEResidues (2 ^ m) t q b ℓ
        (List.ofFn fun j => kskResidues (babyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
        (ctResidues ct) =
      List.ofFn fun r : Fin (2 ^ m) =>
        lweCtResidues ((bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSame diagCross ct).get
          r) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [bgvSlotsToLWEResidues]
    dsimp only
    rw [ctScalarMulResidues_dvd (by simp)]
    obtain ⟨hl1, hl2⟩ := fullLinearResidues_length (2 ^ m) 0 b ℓ
      (List.ofFn fun j => kskResidues (babyKeys j))
      (List.ofFn fun i => kskResidues (giantKeys i))
      (kskResidues swapKey)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
      (ctResidues ct)
    rw [hl1, hl2]
    refine List.ext_getElem (by simp) fun r _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, sampleExtractAtResidues_zero_ct, bgvSlotsToLWE,
      Vector.get_ofFn, materializeCiphertext_eq, materializeLWECt_eq, BGV.bgvScalarMul,
      Int.cast_natCast, Nat.zero_div, sampleExtractAt, lweCtResidues]
    rw [show ((0 : ℕ) : ZMod 0) •
        fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct =
        ⟨0, 0⟩ from Ciphertext.ext (by simp) (by simp)]
    split_ifs <;>
      exact Prod.ext (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp only [List.getElem_replicate, polyResidues, List.getElem_ofFn, sampleExtract_mask,
          Ciphertext.mulConst, mul_zero, Negacyclic.coeffs_zero, Pi.zero_apply, neg_zero]
        split_ifs <;> rfl)
        (by simp [sampleExtract_body, Ciphertext.mulConst])
  · have : NeZero q := ⟨hq0⟩
    rw [bgvSlotsToLWEResidues]
    dsimp only
    rw [fullLinearResidues_eq b (fun _ _ => Nat.pos_of_ne_zero hq0) babyKeys giantKeys swapKey
      diagSame diagCross ct, ctScalarMulResidues_eq]
    refine List.ext_getElem (by simp) fun r hr _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, bgvSlotsToLWE,
      Vector.get_ofFn, materializeCiphertext_eq, materializeLWECt_eq, BGV.bgvScalarMul,
      Int.cast_natCast]
    exact sampleExtractAtResidues_eq_schemeSwitch ⟨r, by simpa using hr⟩
      (fun _ => Nat.pos_of_ne_zero hq0) _

/-- `lweToBGVSlotsResidues` agrees with `lweToBGVSlots` on canonical residue representations
whenever `n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 0 → 0 < q` and `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → ¬ q ∣ t → Odd q`
(holding unconditionally when `n₁ = 0`, `n₂ = 0`, or `q ∣ t` — including `t = 0`, `q = 0, t = 0`,
and `m = 1, q = 2, t = 2` — and for even `q > 0` at `m = 0`). -/
theorem lweToBGVSlotsResidues_eq {m t q ℓ_pk ℓ n₁ n₂ : ℕ} (b_pk b : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 0 → 0 < q)
    (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → ¬ q ∣ t → Odd q)
    (expKeys : ExpandKey m m q ℓ_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m)) :
    lweToBGVSlotsResidues (2 ^ m) t q b_pk b ℓ_pk ℓ
        (expandKeyResidues expKeys)
        (List.ofFn fun j => kskResidues (babyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
        (List.ofFn fun r : Fin (2 ^ m) => lweCtResidues (cts.get r)) =
      ctResidues (lweToBGVSlots t b_pk b expKeys babyKeys giantKeys swapKey diagSame
        diagCross cts) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin (c : Ciphertext (2 ^ m) q) :
        fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross c = ⟨0, 0⟩ := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    rw [lweToBGVSlotsResidues, lweToBGVSlots, materializeCiphertext_eq, hlin]
    dsimp only
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;> simp), ctResidues]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    by_cases hdvd : q ∣ t
    · have ht0 : (t : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff t q).mpr hdvd
      rw [lweToBGVSlotsResidues, lweToBGVSlots, materializeCiphertext_eq, BGV.bgvScalarMul,
        materializeCiphertext_eq, Int.cast_natCast, ht0,
        show ∀ c : Ciphertext (2 ^ m) q, (0 : ZMod q) • c = ⟨0, 0⟩ from fun _ =>
          Ciphertext.ext (by simp) (by simp),
        fullLinear_zero_ct]
      dsimp only
      rw [ctScalarMulResidues_dvd hdvd, fullLinearResidues_zero_ct, ctResidues]
      exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
    · have htne : t ≠ 0 := fun h => hdvd (h ▸ dvd_zero q)
      have hqpos : 0 < q := hq hn₁ hn₂ htne
      have : NeZero q := ⟨hqpos.ne'⟩
      have hpk := packLWEsScaledResidues_eq (fun hm => hodd hn₁ hn₂ hm hdvd) b_pk expKeys
        (fun r => cts.get r)
      rw [lweToBGVSlotsResidues, lweToBGVSlots, materializeCiphertext_eq, BGV.bgvScalarMul,
        materializeCiphertext_eq]
      dsimp only
      rw [expandKeyResidues, hpk, ctScalarMulResidues_eq]
      exact fullLinearResidues_eq b (fun _ _ => hqpos) babyKeys giantKeys swapKey
        diagSame diagCross _

/-- `bgvEvalLUTResidues` agrees with `bgvEvalLUT` on canonical residue representations whenever
`n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 0 → 0 < q` and `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → ¬ q ∣ t → Odd q` (matching
`lweToBGVSlotsResidues_eq`). -/
theorem bgvEvalLUTResidues_eq {m t q ℓ n₁ n₂ ℓ_g ℓ_ks ℓ_pk n : ℕ} (b b_g b_ks b_pk : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 0 → 0 < q)
    (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → ¬ q ∣ t → Odd q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : ExpandKey m m q ℓ_pk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    bgvEvalLUTResidues (2 ^ m) t q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk
        (List.ofFn fun j => kskResidues (babyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameS2C i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossS2C i j).coeffs)
        (bkResidues bk) (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs)
        (expandKeyResidues expKeys)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs)
        (ctResidues ct) =
      ctResidues (bgvEvalLUT t b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
        bk ksk f expKeys diagSameC2S diagCrossC2S ct) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin (c : Ciphertext (2 ^ m) q) :
        fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSameC2S diagCrossC2S c = ⟨0, 0⟩ := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    rw [bgvEvalLUTResidues, bgvEvalLUT, lweToBGVSlots, materializeCiphertext_eq, hlin]
    dsimp only [lweToBGVSlotsResidues]
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;> simp), ctResidues]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    by_cases hdvd : q ∣ t
    · have ht0 : (t : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff t q).mpr hdvd
      rw [bgvEvalLUTResidues, bgvEvalLUT, lweToBGVSlots, materializeCiphertext_eq, BGV.bgvScalarMul,
        materializeCiphertext_eq, Int.cast_natCast, ht0,
        show ∀ c : Ciphertext (2 ^ m) q, (0 : ZMod q) • c = ⟨0, 0⟩ from fun _ =>
          Ciphertext.ext (by simp) (by simp),
        fullLinear_zero_ct]
      dsimp only [lweToBGVSlotsResidues]
      rw [ctScalarMulResidues_dvd hdvd, fullLinearResidues_zero_ct, ctResidues]
      exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
    · have htne : t ≠ 0 := fun h => hdvd (h ▸ dvd_zero q)
      have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
      have hqpos : 0 < q := hq hn₁ hn₂ htne
      rw [bgvEvalLUTResidues, bgvEvalLUT]
      dsimp only
      rw [bgvSlotsToLWEResidues_eq b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct,
        List.map_ofFn]
      have hmap : (List.ofFn fun r : Fin (2 ^ m) =>
          lweEvalLUTResidues (2 ^ m) q b_g b_ks ℓ_g ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
            (polyResidues (testPoly f).coeffs)
            (lweCtResidues ((bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
              ct).get r))) =
          List.ofFn fun r : Fin (2 ^ m) =>
            lweCtResidues ((Vector.ofFn fun r : Fin (2 ^ m) =>
              materializeLWECt (lweEvalLUT b_g b_ks bk ksk f
                (bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSameS2C
                  diagCrossS2C ct)[r.val])).get r) :=
        congrArg List.ofFn <| funext fun r => by
          rw [Vector.get_ofFn, materializeLWECt_eq]
          exact lweEvalLUTResidues_eq hqpos b_g b_ks bk ksk f _
      simpa only [Function.comp_def] using
        (congrArg (lweToBGVSlotsResidues (2 ^ m) t q b_pk b ℓ_pk ℓ (expandKeyResidues expKeys)
          (List.ofFn fun j => kskResidues (babyKeys j))
          (List.ofFn fun i => kskResidues (giantKeys i))
          (kskResidues swapKey)
          (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs)
          (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs)) hmap).trans
          (lweToBGVSlotsResidues_eq b_pk b hq hodd expKeys babyKeys giantKeys swapKey
            diagSameC2S diagCrossC2S _)

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bgvSlotsToLWEResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `b`, `ℓ`, keys, diagonals, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvSlotsToLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSame diagCross : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsame : ComputableInPolyTime diagSame enc (encList encIntPolyList))
    (hcross : ComputableInPolyTime diagCross enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvSlotsToLWEResidues (d x) (t x) (q x) (b x) (ℓ x) (babyKeys x) (giantKeys x)
        (swapKey x) (diagSame x) (diagCross x) (ct x))
      enc (encList encLWECtResidues) := by
  unfold bgvSlotsToLWEResidues
  realize_ppt

/-- `lweToBGVSlotsResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `b_pk`, `b`, `ℓ_pk`, `ℓ`, keys, diagonals, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_lweToBGVSlotsResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b_pk b ℓ_pk ℓ : α → ℕ} {expKeys babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSame diagCross : α → List (List (List ℤ))} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb_pk : ComputableInPolyTime b_pk enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hexp : ComputableInPolyTime expKeys enc (encList encKeySwitchKeyResidues))
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsame : ComputableInPolyTime diagSame enc (encList encIntPolyList))
    (hcross : ComputableInPolyTime diagCross enc (encList encIntPolyList))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweToBGVSlotsResidues (d x) (t x) (q x) (b_pk x) (b x) (ℓ_pk x) (ℓ x) (expKeys x)
        (babyKeys x) (giantKeys x) (swapKey x) (diagSame x) (diagCross x) (cts x))
      enc encCtResidues := by
  unfold lweToBGVSlotsResidues
  realize_ppt

/-- `bgvEvalLUTResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, all gadget parameters, keys, diagonals, test polynomial, and ciphertext (`n := bk.length`). -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk : α → ℕ}
    {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSameS2C diagCrossS2C : α → List (List (List ℤ))}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {expKeys : α → List (List (List ℕ × List ℕ))}
    {diagSameC2S diagCrossC2S : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pk : ComputableInPolyTime b_pk enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsameS2C : ComputableInPolyTime diagSameS2C enc (encList encIntPolyList))
    (hcrossS2C : ComputableInPolyTime diagCrossS2C enc (encList encIntPolyList))
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hexp : ComputableInPolyTime expKeys enc (encList encKeySwitchKeyResidues))
    (hsameC2S : ComputableInPolyTime diagSameC2S enc (encList encIntPolyList))
    (hcrossC2S : ComputableInPolyTime diagCrossC2S enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvEvalLUTResidues (d x) (t x) (q x) (b x) (b_g x) (b_ks x) (b_pk x) (ℓ x) (ℓ_g x)
        (ℓ_ks x) (ℓ_pk x) (babyKeys x) (giantKeys x) (swapKey x) (diagSameS2C x) (diagCrossS2C x)
        (bk x) (ksk x) (tv x) (expKeys x) (diagSameC2S x) (diagCrossC2S x) (ct x))
      enc encCtResidues := by
  unfold bgvEvalLUTResidues
  realize_ppt

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- Active non-degenerate `m = 1` (`d = 2, t = 3, q = 17, n₁ = 1, n₂ = 1, n = 1, b = 3, ℓ = 2`,
-- nonzero keys, diagonals, LUT, and ciphertexts) pinning exact outputs for all three operations.
private example :
    let p (a b : ℕ) : Negacyclic (ZMod 17) (2 ^ 1) := Negacyclic.ofCoeffs ![a, b]
    let pz (a b : ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![a, b]
    let ksk0 : KeySwitchKey (2 ^ 1) 17 2 := ⟨![⟨p 1 2, p 3 4⟩, ⟨p 5 6, p 7 8⟩]⟩
    let ksk1 : KeySwitchKey (2 ^ 1) 17 2 := ⟨![⟨p 2 1, p 4 3⟩, ⟨p 6 5, p 8 7⟩]⟩
    let baby : Fin 1 → KeySwitchKey (2 ^ 1) 17 2 := ![ksk0]
    let giant : Fin 1 → KeySwitchKey (2 ^ 1) 17 2 := ![ksk1]
    let expK : ExpandKey 1 1 17 2 := ⟨![ksk0]⟩
    let dS : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![pz 2 (-1)]]
    let dC : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![pz 1 3]]
    let ct : Ciphertext (2 ^ 1) 17 := ⟨p 3 5, p 2 7⟩
    let cts : Vector (LWECiphertext (2 ^ 1) 17) (2 ^ 1) := #v[⟨![4, 9], 11⟩, ⟨![2, 13], 5⟩]
    let bk : Fin 1 → RGSWCiphertext (2 ^ 1) 17 2 := ![⟨ksk0.entries, ksk1.entries⟩]
    let lksk : LWEKeySwitchKey (2 ^ 1) 1 17 2 :=
      ⟨![![⟨![1], 2⟩, ⟨![3], 4⟩], ![⟨![5], 6⟩, ⟨![7], 8⟩]]⟩
    let f : ZMod (2 * 2 ^ 1) → ZMod 17 := ![3, 6, 14, 11]
    let tv := polyResidues (testPoly f).coeffs
    let bR := List.ofFn fun j => kskResidues (baby j)
    let gR := List.ofFn fun i => kskResidues (giant i)
    let dSR := List.ofFn fun i => List.ofFn fun j => List.ofFn (dS i j).coeffs
    let dCR := List.ofFn fun i => List.ofFn fun j => List.ofFn (dC i j).coeffs
    (bgvSlotsToLWEResidues (2 ^ 1) 3 17 3 2 bR gR (kskResidues ksk0) dSR dCR (ctResidues ct) =
        [([12, 11], 13), ([6, 12], 6)] ∧
      bgvSlotsToLWEResidues (2 ^ 1) 3 17 3 2 bR gR (kskResidues ksk0) dSR dCR (ctResidues ct) =
        List.ofFn fun r : Fin (2 ^ 1) =>
          lweCtResidues ((bgvSlotsToLWE 3 3 baby giant ksk0 dS dC ct).get r)) ∧
      (lweToBGVSlotsResidues (2 ^ 1) 3 17 3 3 2 2 (expandKeyResidues expK) bR gR (kskResidues ksk0)
        dSR dCR (List.ofFn fun r => lweCtResidues (cts.get r)) = ([8, 2], [12, 15]) ∧
      lweToBGVSlotsResidues (2 ^ 1) 3 17 3 3 2 2 (expandKeyResidues expK) bR gR (kskResidues ksk0)
        dSR dCR (List.ofFn fun r => lweCtResidues (cts.get r)) =
        ctResidues (lweToBGVSlots 3 3 3 expK baby giant ksk0 dS dC cts)) ∧
      (bgvEvalLUTResidues (2 ^ 1) 3 17 3 3 3 3 2 2 2 2 bR gR (kskResidues ksk0) dSR dCR
        (bkResidues bk) (lweKSKResidues lksk) tv (expandKeyResidues expK) dSR dCR
        (ctResidues ct) = ([12, 1], [13, 0]) ∧
      bgvEvalLUTResidues (2 ^ 1) 3 17 3 3 3 3 2 2 2 2 bR gR (kskResidues ksk0) dSR dCR
        (bkResidues bk) (lweKSKResidues lksk) tv (expandKeyResidues expK) dSR dCR
        (ctResidues ct) =
        ctResidues (bgvEvalLUT 3 3 3 3 3 baby giant ksk0 dS dC bk lksk f expK dS dC ct)) := by
  intro p pz ksk0 ksk1 baby giant expK dS dC ct cts bk lksk f tv bR gR dSR dCR
  exact ⟨⟨by decide +kernel,
      bgvSlotsToLWEResidues_eq (m := 1) (t := 3) 3 baby giant ksk0 dS dC ct⟩,
    ⟨by decide +kernel,
      lweToBGVSlotsResidues_eq (m := 1) (t := 3) 3 3 (fun _ _ _ => by decide)
        (fun _ _ _ _ => ⟨8, by decide⟩) expK baby giant ksk0 dS dC cts⟩,
    ⟨by decide +kernel,
      bgvEvalLUTResidues_eq (m := 1) (t := 3) 3 3 3 3 (fun _ _ _ => by decide)
        (fun _ _ _ _ => ⟨8, by decide⟩) baby giant ksk0 dS dC bk lksk f expK dS dC ct⟩⟩

-- Boundary agreements: `m = 0, t = 1, q = 2` (even `q`), `m = 1, t = 2, q = 2` (`q ∣ t`),
-- `m = 1, t = 0, q = 0` (`t = q = 0`), `m = 1, t = 3, q = 0`, and `n₁ = 0`/`n₂ = 0`.
private example :
    let k0 : KeySwitchKey (2 ^ 0) 2 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 2 0 := ⟨Fin.elim0⟩
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => 0
    let cts0 : Vector (LWECiphertext (2 ^ 0) 2) (2 ^ 0) := #v[⟨![1], 1⟩]
    let bk0 : Fin 0 → RGSWCiphertext (2 ^ 0) 2 0 := Fin.elim0
    let lk0 : LWEKeySwitchKey (2 ^ 0) 0 2 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : Ciphertext (2 ^ 0) 2 := ⟨0, 0⟩
    let k2 : KeySwitchKey (2 ^ 1) 2 0 := ⟨Fin.elim0⟩
    let exp2 : ExpandKey 1 1 2 0 := ⟨fun _ => k2⟩
    let d2 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ _ => 0
    let cts2 : Vector (LWECiphertext (2 ^ 1) 2) (2 ^ 1) := #v[⟨![1, 0], 0⟩, ⟨![0, 0], 0⟩]
    let bk2 : Fin 0 → RGSWCiphertext (2 ^ 1) 2 0 := Fin.elim0
    let lk2 : LWEKeySwitchKey (2 ^ 1) 0 2 0 := ⟨fun _ => Fin.elim0⟩
    let ct2 : Ciphertext (2 ^ 1) 2 := ⟨0, 0⟩
    let kZ : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let expZ : ExpandKey 1 1 0 0 := ⟨fun _ => kZ⟩
    let dZ : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ _ => 0
    let dZ0 : Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 1) := fun _ => Fin.elim0
    let dZ1 : Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 1) := Fin.elim0
    let ctsZ : Vector (LWECiphertext (2 ^ 1) 0) (2 ^ 1) := #v[⟨![0, 0], 0⟩, ⟨![0, 0], 0⟩]
    let bkZ : Fin 0 → RGSWCiphertext (2 ^ 1) 0 0 := Fin.elim0
    let lkZ : LWEKeySwitchKey (2 ^ 1) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ctZ : Ciphertext (2 ^ 1) 0 := ⟨0, 0⟩
    lweToBGVSlotsResidues 1 1 2 0 0 0 0 [] [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[0]]] [[[0]]] (List.ofFn fun r => lweCtResidues (cts0.get r)) =
        ctResidues (lweToBGVSlots 1 0 0 exp0 ![k0] ![k0] k0 d0 d0 cts0) ∧
      bgvEvalLUTResidues 1 1 2 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[0]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
        (polyResidues (testPoly (d := 2 ^ 0) (fun _ => (1 : ZMod 2))).coeffs)
        [] [[[0]]] [[[0]]] (ctResidues ct0) =
        ctResidues (bgvEvalLUT 1 0 0 0 0 ![k0] ![k0] k0 d0 d0 bk0 lk0 (fun _ => (1 : ZMod 2))
          exp0 d0 d0 ct0) ∧
      lweToBGVSlotsResidues 2 2 2 0 0 0 0 (expandKeyResidues exp2) [kskResidues k2]
        [kskResidues k2] (kskResidues k2) [[[0, 0]]] [[[0, 0]]]
        (List.ofFn fun r => lweCtResidues (cts2.get r)) =
        ctResidues (lweToBGVSlots 2 0 0 exp2 ![k2] ![k2] k2 d2 d2 cts2) ∧
      bgvEvalLUTResidues 2 2 2 0 0 0 0 0 0 0 0 [kskResidues k2] [kskResidues k2] (kskResidues k2)
        [[[0, 0]]] [[[0, 0]]] (bkResidues bk2) (lweKSKResidues lk2)
        (polyResidues (testPoly (d := 2 ^ 1) (fun _ => (1 : ZMod 2))).coeffs)
        (expandKeyResidues exp2) [[[0, 0]]] [[[0, 0]]] (ctResidues ct2) =
        ctResidues (bgvEvalLUT 2 0 0 0 0 ![k2] ![k2] k2 d2 d2 bk2 lk2 (fun _ => (1 : ZMod 2))
          exp2 d2 d2 ct2) ∧
      bgvSlotsToLWEResidues 2 3 0 0 0 [kskResidues kZ] [kskResidues kZ] (kskResidues kZ)
        [[[0, 0]]] [[[0, 0]]] (ctResidues ctZ) =
        List.ofFn (fun r => lweCtResidues ((bgvSlotsToLWE 3 0 ![kZ] ![kZ] kZ dZ dZ ctZ).get r)) ∧
      lweToBGVSlotsResidues 2 0 0 0 0 0 0 (expandKeyResidues expZ) [kskResidues kZ]
        [kskResidues kZ] (kskResidues kZ) [[[0, 0]]] [[[0, 0]]]
        (List.ofFn fun r => lweCtResidues (ctsZ.get r)) =
        ctResidues (lweToBGVSlots 0 0 0 expZ ![kZ] ![kZ] kZ dZ dZ ctsZ) ∧
      bgvEvalLUTResidues 2 0 0 0 0 0 0 0 0 0 0 [kskResidues kZ] [kskResidues kZ] (kskResidues kZ)
        [[[0, 0]]] [[[0, 0]]] (bkResidues bkZ) (lweKSKResidues lkZ)
        (polyResidues (testPoly (d := 2 ^ 1) (fun _ => (1 : ZMod 0))).coeffs)
        (expandKeyResidues expZ) [[[0, 0]]] [[[0, 0]]] (ctResidues ctZ) =
        ctResidues (bgvEvalLUT 0 0 0 0 0 ![kZ] ![kZ] kZ dZ dZ bkZ lkZ (fun _ => (1 : ZMod 0))
          expZ dZ dZ ctZ) ∧
      lweToBGVSlotsResidues 2 1 0 0 0 0 0 (expandKeyResidues expZ) [kskResidues kZ] []
        (kskResidues kZ) [] [] (List.ofFn fun r => lweCtResidues (ctsZ.get r)) =
        ctResidues (lweToBGVSlots 1 0 0 expZ ![kZ] Fin.elim0 kZ dZ1 dZ1 ctsZ) ∧
      bgvEvalLUTResidues 2 1 0 0 0 0 0 0 0 0 0 [] [kskResidues kZ] (kskResidues kZ) [[]] [[]]
        (bkResidues bkZ) (lweKSKResidues lkZ)
        (polyResidues (testPoly (d := 2 ^ 1) (fun _ => (1 : ZMod 0))).coeffs)
        (expandKeyResidues expZ) [[]] [[]] (ctResidues ctZ) =
        ctResidues (bgvEvalLUT 1 0 0 0 0 Fin.elim0 ![kZ] kZ dZ0 dZ0 bkZ lkZ
          (fun _ => (1 : ZMod 0)) expZ dZ0 dZ0 ctZ) := by
  intro k0 exp0 d0 cts0 bk0 lk0 ct0 k2 exp2 d2 cts2 bk2 lk2 ct2 kZ expZ dZ dZ0 dZ1 ctsZ bkZ lkZ ctZ
  exact ⟨by
      simpa only [Nat.pow_zero, expandKeyResidues, d0, Negacyclic.coeffs_zero, List.ofFn_succ,
        List.ofFn_zero, Matrix.cons_val_zero, Pi.zero_apply] using
        lweToBGVSlotsResidues_eq (m := 0) (t := 1) 0 0 (fun _ _ _ => by decide)
          (fun _ _ h _ => absurd rfl h) exp0 ![k0] ![k0] k0 d0 d0 cts0,
    by
      simpa only [Nat.pow_zero, expandKeyResidues, d0, Negacyclic.coeffs_zero, List.ofFn_succ,
        List.ofFn_zero, Matrix.cons_val_zero, Pi.zero_apply] using
        bgvEvalLUTResidues_eq (m := 0) (t := 1) 0 0 0 0 (fun _ _ _ => by decide)
          (fun _ _ h _ => absurd rfl h) ![k0] ![k0] k0 d0 d0 bk0 lk0 (fun _ => (1 : ZMod 2))
          exp0 d0 d0 ct0,
    by
      simpa only [pow_one, d2, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        lweToBGVSlotsResidues_eq (m := 1) (t := 2) 0 0 (fun _ _ _ => by decide)
          (fun _ _ _ h => absurd (dvd_refl 2) h) exp2 ![k2] ![k2] k2 d2 d2 cts2,
    by
      simpa only [pow_one, d2, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        bgvEvalLUTResidues_eq (m := 1) (t := 2) 0 0 0 0 (fun _ _ _ => by decide)
          (fun _ _ _ h => absurd (dvd_refl 2) h) ![k2] ![k2] k2 d2 d2 bk2 lk2
          (fun _ => (1 : ZMod 2)) exp2 d2 d2 ct2,
    by
      simpa only [pow_one, dZ, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        bgvSlotsToLWEResidues_eq (m := 1) (t := 3) 0 ![kZ] ![kZ] kZ dZ dZ ctZ,
    by
      simpa only [pow_one, dZ, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        lweToBGVSlotsResidues_eq (m := 1) (t := 0) 0 0 (fun _ _ h => absurd rfl h)
          (fun _ _ _ h => absurd (dvd_zero 0) h) expZ ![kZ] ![kZ] kZ dZ dZ ctsZ,
    by
      simpa only [pow_one, dZ, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        bgvEvalLUTResidues_eq (m := 1) (t := 0) 0 0 0 0 (fun _ _ h => absurd rfl h)
          (fun _ _ _ h => absurd (dvd_zero 0) h) ![kZ] ![kZ] kZ dZ dZ bkZ lkZ
          (fun _ => (1 : ZMod 0)) expZ dZ dZ ctZ,
    by
      simpa only [pow_one, dZ1, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero] using
        lweToBGVSlotsResidues_eq (m := 1) (t := 1) 0 0 (fun _ h _ => absurd rfl h)
          (fun _ h _ _ => absurd rfl h) expZ ![kZ] Fin.elim0 kZ dZ1 dZ1 ctsZ,
    by
      simpa only [pow_one, dZ0, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero] using
        bgvEvalLUTResidues_eq (m := 1) (t := 1) 0 0 0 0 (fun h _ _ => absurd rfl h)
          (fun h _ _ _ => absurd rfl h) Fin.elim0 ![kZ] kZ dZ0 dZ0 bkZ lkZ
          (fun _ => (1 : ZMod 0)) expZ dZ0 dZ0 ctZ⟩

-- Separation counterexample backing `t ≠ 0 → 0 < q` in `lweToBGVSlotsResidues_eq` (`m = 0, t = 1,
-- q = 0`).
private example :
    let k0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let dm : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![-1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![0]]
    let cts : Vector (LWECiphertext (2 ^ 0) 0) (2 ^ 0) := #v[⟨![0], 1⟩]
    lweToBGVSlotsResidues 1 1 0 0 0 0 0 (expandKeyResidues exp0) [kskResidues k0] [kskResidues k0]
        (kskResidues k0) [[[-1]]] [[[0]]] (List.ofFn fun r => lweCtResidues (cts.get r)) ≠
      ctResidues (lweToBGVSlots 1 0 0 exp0 ![k0] ![k0] k0 dm d0 cts) := by
  intro k0 exp0 dm d0 cts h
  have hb := congrArg (fun p : List ℕ × List ℕ => p.2.getD 0 0) h
  have hL : (lweToBGVSlotsResidues 1 1 0 0 0 0 0 (expandKeyResidues exp0) [kskResidues k0]
      [kskResidues k0] (kskResidues k0) [[[-1]]] [[[0]]]
      (List.ofFn fun r => lweCtResidues (cts.get r))).2.getD 0 0 = 0 := by decide +kernel
  have hR : (ctResidues (lweToBGVSlots 1 0 0 exp0 ![k0] ![k0] k0 dm d0 cts)).2.getD 0 0 = 1 := by
    simp [lweToBGVSlots, materializeCiphertext_eq, BGV.bgvScalarMul, fullLinear, bsgsDiag,
      rotStep, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      Ciphertext.mulConst, packLWEsScaled, packLWEs, packLWEsSparse_eq_traceDown_packTree,
      traceDown_zero, packTree_zero, lweToRLWE, materializeLWECt_eq, ctResidues, polyResidues,
      dm, d0, cts, k0, exp0]
  rw [hL, hR] at hb
  omega

-- Separation counterexample backing `t ≠ 0 → 0 < q` in `bgvEvalLUTResidues_eq` (`m = 0, t = 1,
-- q = 0`).
private example :
    let k0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![0]]
    let bk0 : Fin 0 → RGSWCiphertext (2 ^ 0) 0 0 := Fin.elim0
    let lk0 : LWEKeySwitchKey (2 ^ 0) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let f0 : ZMod (2 * 2 ^ 0) → ZMod 0 := fun _ => 1
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, 0⟩
    bgvEvalLUTResidues 1 1 0 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[1]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
        (polyResidues (testPoly f0).coeffs) (expandKeyResidues exp0) [[[1]]] [[[0]]]
        (ctResidues ct0) ≠
      ctResidues (bgvEvalLUT 1 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0 ct0) := by
  intro k0 exp0 d1 d0 bk0 lk0 f0 ct0 h
  have hb := congrArg (fun p : List ℕ × List ℕ => p.2.getD 0 0) h
  have hL : (bgvEvalLUTResidues 1 1 0 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0]
      (kskResidues k0) [[[1]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
      (polyResidues (testPoly f0).coeffs) (expandKeyResidues exp0) [[[1]]] [[[0]]]
      (ctResidues ct0)).2.getD 0 0 = 0 := by decide +kernel
  have hR : (ctResidues (bgvEvalLUT 1 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0
      ct0)).2.getD 0 0 = 1 := by
    have hbgv0 : (bgvSlotsToLWE 1 0 ![k0] ![k0] k0 d1 d0 ct0)[0] = ⟨0, 0⟩ := by
      unfold bgvSlotsToLWE
      dsimp only
      rw [materializeCiphertext_eq, fullLinear_zero_ct, BGV.bgvScalarMul, materializeCiphertext_eq]
      simp only [Vector.getElem_ofFn, materializeLWECt_eq, sampleExtractAt, ↓reduceIte]
      exact LWECiphertext.ext (funext fun _ => by simp [sampleExtract_mask])
        (by simp [sampleExtract_body])
    have hks0 : lweKeySwitch 0 lk0 ⟨0, 0⟩ = ⟨0, 0⟩ :=
      LWECiphertext.ext (funext fun j => j.elim0) (by simp [lweKeySwitch_body, lk0])
    have hmono : (Negacyclic.negacyclicMonomial (R := ZMod 0) (d := 2 ^ 0) (2 * 2 ^ 0)) = 1 := by
      rw [Negacyclic.negacyclicMonomial_eq_pow]
      exact Negacyclic.negacyclicX_pow_two_mul_d
    have hlut0 :
        (lweEvalLUT 0 0 bk0 lk0 f0 (bgvSlotsToLWE 1 0 ![k0] ![k0] k0 d1 d0 ct0)[0]).body = 1 := by
      rw [hbgv0]
      unfold lweEvalLUT
      dsimp only
      rw [hks0, blindRotate_eq]
      simp only [Fin.foldl_zero, sampleExtract_body, lweModSwitch_body, ZMod.modulusSwitch,
        ZMod.valMinAbs_zero, Int.cast_zero, mul_zero, round_zero, ZMod.val_zero, Nat.sub_zero]
      rw [hmono, one_mul, coeffs_testPoly]
    have hfull (c : Ciphertext (2 ^ 0) 0) :
        (fullLinear 0 0 1 1 ![k0] ![k0] k0 d1 d0 c).body = c.body := by
      simp [fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
        Ciphertext.mapAut, Ciphertext.mulConst, d1, d0, k0]
    have hpack0 :
        (bgvEvalLUT 1 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0 ct0).body.coeffs 0 = 1 :=
      by
      unfold bgvEvalLUT lweToBGVSlots
      rw [materializeCiphertext_eq, hfull, BGV.bgvScalarMul, materializeCiphertext_eq]
      simp only [packLWEsScaled, packLWEs, packLWEsSparse_eq_traceDown_packTree, Nat.sub_self,
        traceDown_zero, packTree_zero, materializeCiphertext_eq, materializeLWECt_eq, lweToRLWE,
        pow_zero, Vector.getElem_ofFn]
      rw [show (1 : ZMod 0)⁻¹ = 1 by decide, one_mul]
      simpa only [Nat.cast_one, Int.cast_one, Ciphertext.body_smul, Negacyclic.coeffs_smul,
        Pi.smul_apply, smul_eq_mul, one_mul, Fin.val_zero, ↓reduceIte] using hlut0
    rw [ctResidues]
    dsimp only
    rw [polyResidues, List.getD_ofFn_of_lt _ (by decide), show (⟨0, _⟩ : Fin (2 ^ 0)) = 0 from rfl,
      hpack0]
    rfl
  rw [hL, hR] at hb
  omega

-- Separation counterexample backing `¬ q ∣ t → Odd q` in `lweToBGVSlotsResidues_eq` (`m = 1,
-- t = 3, q = 2`).
private example :
    let kz : KeySwitchKey (2 ^ 1) 2 1 := ⟨![⟨0, 0⟩]⟩
    let expK : ExpandKey 1 1 2 1 := ⟨![kz]⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![0]]
    let cts : Vector (LWECiphertext (2 ^ 1) 2) (2 ^ 1) := #v[⟨![1, 0], 0⟩, ⟨![0, 0], 0⟩]
    lweToBGVSlotsResidues 2 3 2 1 1 1 1 (expandKeyResidues expK) [kskResidues kz] [kskResidues kz]
        (kskResidues kz) [[[1, 0]]] [[[0, 0]]] (List.ofFn fun r => lweCtResidues (cts.get r)) ≠
      ctResidues (lweToBGVSlots 3 1 1 expK ![kz] ![kz] kz d1 d0 cts) := by
  intro kz expK d1 d0 cts h
  have hm := congrArg (fun p : List ℕ × List ℕ => p.1.getD 0 0) h
  have hL : (lweToBGVSlotsResidues 2 3 2 1 1 1 1 (expandKeyResidues expK) [kskResidues kz]
      [kskResidues kz] (kskResidues kz) [[[1, 0]]] [[[0, 0]]]
      (List.ofFn fun r => lweCtResidues (cts.get r))).1.getD 0 0 = 1 := by decide +kernel
  have hR : (ctResidues (lweToBGVSlots 3 1 1 expK ![kz] ![kz] kz d1 d0 cts)).1.getD 0 0 = 0 := by
    have hinv : (2 : ZMod 2)⁻¹ = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, ZMod.inv_zero]
    simp [lweToBGVSlots, materializeCiphertext_eq, materializeLWECt_eq, BGV.bgvScalarMul,
      fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
      Ciphertext.mapAut, Ciphertext.mulConst, packLWEsScaled, packLWEs,
      packLWEsSparse_eq_traceDown_packTree, traceDown_zero, packTree_succ, packTree_zero,
      packStep, lweToRLWE, hinv, ctResidues, polyResidues, d1, d0, cts, kz, expK]
  rw [hL, hR] at hm
  omega

-- Separation counterexample backing `¬ q ∣ t → Odd q` in `bgvEvalLUTResidues_eq` (`m = 2,
-- t = 3, q = 4`).
private example :
    let kz : KeySwitchKey (2 ^ 2) 4 1 := ⟨![⟨0, 0⟩]⟩
    let expK : ExpandKey 2 2 4 1 := ⟨![kz, kz]⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 2) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 2) := ![![0]]
    let bk : Fin 1 → RGSWCiphertext (2 ^ 2) 4 1 :=
      ![⟨kz.entries, ![⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩]⟩]
    let lk : LWEKeySwitchKey (2 ^ 2) 1 4 1 :=
      ⟨![![⟨![1], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩]]⟩
    let f : ZMod (2 * 2 ^ 2) → ZMod 4 := ![1, 0, 0, 0, 3, 0, 0, 0]
    let ct : Ciphertext (2 ^ 2) 4 := ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩
    bgvEvalLUTResidues 4 3 4 1 1 1 1 1 1 1 1 [kskResidues kz] [kskResidues kz] (kskResidues kz)
        [[[1, 0, 0, 0]]] [[[0, 0, 0, 0]]] (bkResidues bk) (lweKSKResidues lk)
        (polyResidues (testPoly f).coeffs) (expandKeyResidues expK) [[[1, 0, 0, 0]]]
        [[[0, 0, 0, 0]]] (ctResidues ct) ≠
      ctResidues (bgvEvalLUT 3 1 1 1 1 ![kz] ![kz] kz d1 d0 bk lk f expK d1 d0 ct) := by
  intro kz expK d1 d0 bk lk f ct h
  have hm := congrArg (fun p : List ℕ × List ℕ => p.1.getD 0 0) h
  have hL : (bgvEvalLUTResidues 4 3 4 1 1 1 1 1 1 1 1 [kskResidues kz] [kskResidues kz]
      (kskResidues kz) [[[1, 0, 0, 0]]] [[[0, 0, 0, 0]]] (bkResidues bk) (lweKSKResidues lk)
      (polyResidues (testPoly f).coeffs) (expandKeyResidues expK) [[[1, 0, 0, 0]]]
      [[[0, 0, 0, 0]]] (ctResidues ct)).1.getD 0 0 = 3 := by decide +kernel
  have hR : (ctResidues (bgvEvalLUT 3 1 1 1 1 ![kz] ![kz] kz d1 d0 bk lk f expK d1 d0
      ct)).1.getD 0 0 = 0 := by
    have hinv : (2 ^ 2 : ZMod 4)⁻¹ = 0 := by
      rw [show (2 ^ 2 : ZMod 4) = 0 by decide, ZMod.inv_zero]
    simp [bgvEvalLUT, lweToBGVSlots, bgvSlotsToLWE, materializeCiphertext_eq, materializeLWECt_eq,
      BGV.bgvScalarMul, fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch,
      keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst, packLWEsScaled, packLWEs,
      packLWEsSparse_eq_traceDown_packTree, traceDown_zero, packTree_succ, packTree_zero,
      packStep, lweToRLWE, hinv, ctResidues, polyResidues, d1, d0, bk, lk, f, ct, kz, expK]
  rw [hL, hR] at hm
  omega

end Cslib.Crypto.RLWE.BGVSchemeSwitch
