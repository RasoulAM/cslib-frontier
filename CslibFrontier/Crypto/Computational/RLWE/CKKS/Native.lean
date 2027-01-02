/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for CKKS Homomorphic Encryption

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for deterministic CKKS operations over
`Negacyclic (ZMod q) d`, reusing `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`,
`CslibFrontier/Crypto/Computational/SIS/Native.lean`, and `Turing.MultiTapeTM.powMod`:

1. **Encryption and centered decryption** (`ckksEncryptResidues`, `ckksDecryptIntResidues`):
   canonical residue-list realization of `CKKS.encrypt` (`⟨a, a * s + m + e⟩ mod q`) and integer
   phase centering via `valMinAbsResidue` (with `decode_ckksDecryptIntResidues_eq_decrypt` bridging
   directly to `CKKS.decrypt`). The residue theorems require `d ≠ 0 → q ≠ 0` (holding
   unconditionally at `d = 0`), while the decode bridge requires `2 ≤ d → Δ ≠ 0 → q ≠ 0`.
2. **Fused multiplication and rescaling** (`ckksMulRescaleResidues`): composes
   `RLWE.mulRelinResidues` with `RLWE.ctModSwitchResidues` to match `CKKS.mulRescaleWith`
   (`rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)`) unconditionally for all `d, q, q', b, ℓ : ℕ`
   (including `d = 0`, `q = 0`, and `q' = 0`).
3. **Homomorphic diagonal linear transforms** (`ckksSparseDiagLinearResidues`,
   `ckksDiagLinearResidues`): realize `CKKS.sparseDiagLinear` and `CKKS.diagLinear` using
   `Turing.MultiTapeTM.powMod (2 * d) 5 k`, `RLWE.automorphKeySwitchResidues`,
   `RLWE.ctMulConstResidues`, and coordinatewise list summation modulo `q` (keeping `offsets`,
   `q`, `b`, `ℓ` binary and only `d` unary).
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   witnesses keeping all moduli `q, q'`, gadget parameters `b, ℓ`, rotation offsets, and residues
   in binary `encNat` / `encIntBin` (only polynomial degree `d` uses unary `encUnary`), plus closed
   non-degenerate and boundary `private example` witnesses.

## Scope

This module supplies native word-level arithmetic and uniform efficiency certificates for the
deterministic CKKS operations in `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`. Standalone
CKKS rescaling (`CKKS.rescale`) and 1-slot rotation (`CKKS.rotate`) are already realized directly
by `RLWE.ctModSwitchResidues` (`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`)
and `RLWE.automorphKeySwitchResidues`
(`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`), so no wrapper aliases are
redefined here. `CKKS.decode` operates over `ℂ` and remains outside the computable word layer;
`decode_ckksDecryptIntResidues_eq_decrypt` bridges the native integer phase output to
`CKKS.decrypt`. No security, sampling, hardness, noise-bound, or NTT optimization claim is made.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksEncryptResidues`: native residue-list CKKS encryption realizing
  `CKKS.encrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksDecryptIntResidues`: native centered integer decryption phase
  realizing `centerLiftPoly (ct.phase s)`.
* `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues`: native fused multiplication, relinearization,
  and rescaling realizing `CKKS.mulRescaleWith`.
* `Cslib.Crypto.RLWE.CKKS.ckksSparseDiagLinearResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDiagLinearResidues`: native sparse and full homomorphic diagonal
  linear transforms realizing `CKKS.sparseDiagLinear` and `CKKS.diagLinear`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksEncryptResidues_len`,
  `Cslib.Crypto.RLWE.CKKS.ckksEncryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDecryptInt_q1_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.ckksDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.decode_eq_of_centerLift`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksDecryptIntResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues_zero_q`,
  `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksSparseDiagLinearResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDiagLinearResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDecryptIntResidues_zero_ct`,
  `Cslib.Crypto.RLWE.CKKS.ckksDecryptIntResidues_zero_pair`,
  `Cslib.Crypto.RLWE.CKKS.ciphertextModSwitch_eq_rescale`: exact algebraic agreement theorems,
  zero-input collapse lemmas, `CKKS.rescale` identification, and `CKKS.decrypt` bridge.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEncryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMulRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSparseDiagLinearResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDiagLinearResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, Lecture Notes in
  Computer Science, vol. 6110, pp. 1–23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native CKKS Operations -/

/-- Native residue-list CKKS encryption realizing `CKKS.encrypt`: computes
`⟨a, a * s + m + e⟩ mod q` on mask `a`, secret `s`, signed message `m`, and signed error `e`. -/
@[expose] def ckksEncryptResidues (d q : ℕ) (s a : List ℕ) (m e : List ℤ) : List ℕ × List ℕ :=
  let asProd := negacyclicMulResidues d q (padResidues d q a) (padResidues d q s)
  let body := (List.range d).map fun i =>
    (((asProd.getD i 0 : ℤ) + m.getD i 0 + e.getD i 0) % (q : ℤ)).toNat
  (padResidues d q a, body)

/-- Native centered integer CKKS decryption phase realizing `centerLiftPoly (ct.phase s)`:
computes `b - a * s mod q` and applies `valMinAbsResidue q` coefficientwise. -/
@[expose] def ckksDecryptIntResidues (d q : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℤ :=
  let ph := subResidues q (padResidues d q ct.2)
    (negacyclicMulResidues d q (padResidues d q ct.1) (padResidues d q s))
  ph.map (valMinAbsResidue q)

/-- Native fused CKKS multiplication, relinearization, and rescaling realizing `CKKS.mulRescaleWith`
by composing `RLWE.mulRelinResidues` with `RLWE.ctModSwitchResidues`. -/
@[expose] def ckksMulRescaleResidues (d q q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctModSwitchResidues q q' (mulRelinResidues d q b ℓ rlk ct₁ ct₂)

/-- Native active-subset homomorphic diagonal linear transform realizing `CKKS.sparseDiagLinear`:
uses `Turing.MultiTapeTM.powMod (2 * d) 5 k`, `RLWE.automorphKeySwitchResidues`,
`RLWE.ctMulConstResidues`, and coordinatewise list summation modulo `q`. -/
@[expose] def ckksSparseDiagLinearResidues (d q b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagPts : List (List ℤ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let terms := offsets.map fun k =>
    let exp := powMod (2 * d) 5 k
    let c := (List.range d).map fun i => (((diagPts.getD k []).getD i 0) % (q : ℤ)).toNat
    ctMulConstResidues d q c (automorphKeySwitchResidues d q b ℓ exp (rotPows.getD k []) ct)
  ((List.range d).map fun i => (terms.map fun t => t.1.getD i 0).sum % q,
   (List.range d).map fun i => (terms.map fun t => t.2.getD i 0).sum % q)

/-- Native full homomorphic diagonal linear transform realizing `CKKS.diagLinear` by invoking
`ckksSparseDiagLinearResidues` on `List.range (d / 2)`. -/
@[expose] def ckksDiagLinearResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagPts : List (List ℤ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ckksSparseDiagLinearResidues d q b ℓ (List.range (d / 2)) rotPows diagPts ct

/-! ### 2. Exact Semantic Equivalences -/

/-- `ckksEncryptResidues` computes `ctResidues (CKKS.encrypt s a m e)` for all `d, q : ℕ` with
`d ≠ 0 → q ≠ 0` (holding unconditionally at `d = 0`, including `q = 0`). -/
theorem ckksEncryptResidues_eq {d q : ℕ} (hq : d ≠ 0 → q ≠ 0)
    (s a : Negacyclic (ZMod q) d) (m e : Negacyclic ℤ d) :
    ckksEncryptResidues d q (polyResidues s.coeffs) (polyResidues a.coeffs)
        (List.ofFn m.coeffs) (List.ofFn e.coeffs) =
      ctResidues (encrypt s a m e) := by
  by_cases hd : d = 0
  · subst hd
    simp [ckksEncryptResidues, ctResidues, padResidues, polyResidues]
  · have : NeZero q := ⟨hq hd⟩
    have has : negacyclicMulResidues d q (polyResidues a.coeffs) (polyResidues s.coeffs) =
        polyResidues (a * s).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs s.coeffs
    dsimp only [ckksEncryptResidues, ctResidues]
    rw [encrypt_eq]
    simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      Negacyclic.ofCoeffs_coeffs]
    rw [has]
    refine Prod.ext rfl (List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_)
    have hid : i < d := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some,
      Negacyclic.coeffs_add, Pi.add_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    push_cast
    simp [add_assoc]

/-- `ckksDecryptIntResidues` computes `List.ofFn (centerLiftPoly (ct.phase s)).coeffs` for all
`d, q : ℕ` with `d ≠ 0 → q ≠ 0` (holding unconditionally at `d = 0`, including `q = 0`). -/
theorem ckksDecryptIntResidues_eq {d q : ℕ} (hq : d ≠ 0 → q ≠ 0)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    ckksDecryptIntResidues d q (polyResidues s.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly (ct.phase s)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [ckksDecryptIntResidues, ctResidues, subResidues, padResidues, polyResidues]
  · have : NeZero q := ⟨hq hd⟩
    have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs)
        (polyResidues s.coeffs) = polyResidues (ct.mask * s).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (NeZero.pos q) ct.mask.coeffs s.coeffs
    dsimp only [ckksDecryptIntResidues, ctResidues]
    simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      Negacyclic.ofCoeffs_coeffs]
    rw [hmul, subResidues_polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly,
        Ciphertext.phase, Negacyclic.coeffs_sub, Pi.sub_apply]

/-- Both ciphertext components returned by `ckksEncryptResidues` have length `d`. -/
theorem ckksEncryptResidues_len (d q : ℕ) (s a : List ℕ) (m e : List ℤ) :
    (ckksEncryptResidues d q s a m e).1.length = d ∧
      (ckksEncryptResidues d q s a m e).2.length = d := by
  simp [ckksEncryptResidues, padResidues]

/-- At modulus `q = 1`, `ckksDecryptIntResidues` collapses to `List.replicate d 0`. -/
theorem ckksDecryptInt_q1_eq_zero (d : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) :
    ckksDecryptIntResidues d 1 s ct = List.replicate d 0 := by
  simp [ckksDecryptIntResidues, subResidues, padResidues, negacyclicMulResidues,
    valMinAbsResidue]

/-- Applying `CKKS.decode` to a residue list `xs` equal to
`List.ofFn (centerLiftPoly (ct.phase s)).coeffs` (whenever `2 ≤ d` and `Δ ≠ 0`) recovers
`CKKS.decrypt hd Δ s ct`. -/
theorem decode_eq_of_centerLift {d q : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (xs : List ℤ)
    (h : 2 ≤ d → Δ ≠ 0 → xs = List.ofFn (centerLiftPoly (ct.phase s)).coeffs) :
    decode hd Δ (Negacyclic.ofCoeffs fun i => xs.getD i.val 0) = decrypt hd Δ s ct := by
  by_cases hd2 : 2 ≤ d
  · by_cases hΔ : Δ = 0
    · subst hΔ
      exact funext fun j => by simp [decrypt_apply, decode_apply]
    · have heq : (Negacyclic.ofCoeffs fun i : Fin d => xs.getD i.val 0) =
          centerLiftPoly (ct.phase s) := by
        rw [h hd2 hΔ]
        ext i
        simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [heq]
      exact funext fun j => (decrypt_apply hd Δ s ct j).symm
  · exact funext fun j => Fin.elim0 ((by omega : d / 2 = 0) ▸ j)

/-- Applying `CKKS.decode` to the integer polynomial read from `ckksDecryptIntResidues` recovers
`CKKS.decrypt hd Δ s ct` exactly for all `d, q : ℕ` with `d ≠ 0` and `2 ≤ d → Δ ≠ 0 → q ≠ 0`
(holding unconditionally at `d = 1` or `Δ = 0`, including `q = 0`). -/
theorem decode_ckksDecryptIntResidues_eq_decrypt {d q : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (hq : 2 ≤ d → Δ ≠ 0 → q ≠ 0) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    decode hd Δ (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues d q (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) =
      decrypt hd Δ s ct :=
  decode_eq_of_centerLift hd Δ s ct _ fun hd2 hΔ =>
    ckksDecryptIntResidues_eq (fun _ => hq hd2 hΔ) s ct

/-- `ckksMulRescaleResidues` collapses to `(List.replicate d 0, List.replicate d 0)` at `q = 0`
for all `d, q', b, ℓ : ℕ` and arbitrary residue-list inputs. -/
theorem ckksMulRescaleResidues_zero_q (d q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) :
    ckksMulRescaleResidues d 0 q' b ℓ rlk ct₁ ct₂ =
      (List.replicate d 0, List.replicate d 0) := by
  have hlen (l : List ℕ) (hl : l.length = d) :
      l.map (fun r : ℕ => ZMod.modulusSwitchResidue 0 q' (r : ℤ)) = List.replicate d 0 := by
    refine List.ext_getElem (by simp [hl]) fun _ _ _ => ?_
    simp [ZMod.modulusSwitchResidue]
  have hmul_len : (mulRelinResidues d 0 b ℓ rlk ct₁ ct₂).1.length = d ∧
      (mulRelinResidues d 0 b ℓ rlk ct₁ ct₂).2.length = d := by
    simp [mulRelinResidues, relinResidues, ctSubResidues, keySwitchResidues,
      keySwitchWithResidues, ctTensorResidues, subResidues, padResidues,
      negacyclicMulResidues, negacyclicInnerResidues]
  exact Prod.ext (hlen _ hmul_len.1) (hlen _ hmul_len.2)

/-- `ckksMulRescaleResidues` computes `ctResidues (CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂))`
(and hence `CKKS.mulRescaleWith`) unconditionally for all `d, q, q', b, ℓ : ℕ` (including `d = 0`,
`q = 0`, and `q' = 0`). -/
theorem ckksMulRescaleResidues_eq {d q q' ℓ : ℕ} (b : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) :
    ckksMulRescaleResidues d q q' b ℓ (kskResidues rlk) (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)) := by
  cases q with
  | zero =>
    rw [ckksMulRescaleResidues_zero_q]
    refine Prod.ext ?_ ?_ <;>
      exact List.ext_getElem (by simp [ctResidues, polyResidues]) fun _ _ _ => by
        simp [ctResidues, polyResidues, rescale_mask_coeffs, rescale_body_coeffs,
          ZMod.modulusSwitch]
  | succ q =>
    have : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
    rw [ckksMulRescaleResidues, mulRelinResidues_eq, ctModSwitchResidues_eq]
    refine Prod.ext ?_ ?_
    · refine congrArg (fun p : Negacyclic (ZMod q') d => polyResidues p.coeffs) ?_
      ext i
      simp [rescale_mask_coeffs, polyModSwitch_coeffs]
    · refine congrArg (fun p : Negacyclic (ZMod q') d => polyResidues p.coeffs) ?_
      ext i
      simp [rescale_body_coeffs, polyModSwitch_coeffs]

private theorem list_sum_getD_mod_eq {d q ℓ : ℕ} [NeZero q] (offsets : List ℕ) (hnd : offsets.Nodup)
    (S : Finset (Fin ℓ)) (hmem : ∀ k, k ∈ offsets ↔ ∃ hk : k < ℓ, ⟨k, hk⟩ ∈ S)
    (f : Fin ℓ → Negacyclic (ZMod q) d) (g : ℕ → List ℕ)
    (hg : ∀ k (hk : k < ℓ), g k = polyResidues (f ⟨k, hk⟩).coeffs) :
    (List.range d).map (fun i => (offsets.map fun k => (g k).getD i 0).sum % q) =
      polyResidues (∑ k ∈ S, f k).coeffs := by
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa using hi
  have hcoeff : (∑ k ∈ S, f k).coeffs ⟨i, hid⟩ = ∑ k ∈ S, (f k).coeffs ⟨i, hid⟩ := by
    rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, hcoeff]
  rw [← List.sum_toFinset _ hnd]
  have hbij : (∑ k ∈ offsets.toFinset, (g k).getD i 0) =
      ∑ k ∈ S, ((f k).coeffs ⟨i, hid⟩).val :=
    Finset.sum_bij (fun k hk => ⟨k, ((hmem k).mp (List.mem_toFinset.mp hk)).1⟩)
      (fun k hk => ((hmem k).mp (List.mem_toFinset.mp hk)).2)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun k hk => ⟨k.val, List.mem_toFinset.mpr ((hmem k.val).mpr ⟨k.isLt, hk⟩), rfl⟩)
      (fun k hk => by
        have hklt := ((hmem k).mp (List.mem_toFinset.mp hk)).1
        rw [hg k hklt, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_left hid, Option.getD_some])
  rw [← ZMod.val_natCast, hbij, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

private theorem sparseDiagLinear_term_eq {m q ℓ : ℕ} [NeZero q] (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (k : ℕ) (hk : k < 2 ^ m / 2) :
    let exp := powMod (2 * 2 ^ m) 5 k
    let c := (List.range (2 ^ m)).map fun i =>
      ((((List.ofFn fun j => List.ofFn (diagPt j).coeffs).getD k []).getD i 0) % (q : ℤ)).toNat
    ctMulConstResidues (2 ^ m) q c
        (automorphKeySwitchResidues (2 ^ m) q b ℓ exp
          ((kskFamilyResidues rotPow).getD k []) (ctResidues ct)) =
      ctResidues
        ((automorphKeySwitch b ℓ (5 ^ k) (Odd.pow odd_five)
          (rotPow ⟨k, hk⟩) ct).mulConst (castPoly (diagPt ⟨k, hk⟩))) := by
  have hexp : powMod (2 * 2 ^ m) 5 k = Nat.powMod 5 k (2 * 2 ^ m) := by
    rw [powMod_of_ne_zero (Nat.mul_ne_zero two_ne_zero (pow_ne_zero m two_ne_zero)), Nat.powMod_def]
  have hc : ((List.range (2 ^ m)).map fun i =>
      ((((List.ofFn fun j => List.ofFn (diagPt j).coeffs).getD k []).getD i 0) % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) (diagPt ⟨k, hk⟩)).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have hid : i < 2 ^ m := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hk, hid, ↓reduceDIte, Option.getD_some, polyResidues,
      List.getElem_ofFn, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  have hrot : (kskFamilyResidues rotPow).getD k [] = kskResidues (rotPow ⟨k, hk⟩) :=
    kskFamilyResidues_getD rotPow hk []
  dsimp only
  rw [hexp, hc, hrot, automorphKeySwitchResidues_eq _ _ (odd_powMod_five m k),
    ctMulConstResidues_eq]
  simp only [automorphKeySwitch, Ciphertext.mapAut, galoisAutomorph_powMod_five]

/-- `ckksSparseDiagLinearResidues` computes
`ctResidues (CKKS.sparseDiagLinear b S rotPow diagPt ct)`, requiring `q ≠ 0` only when
`S.Nonempty` and requiring `offsets` to be a duplicate-free enumeration of `S` only when `q ≠ 1`
(holding unconditionally at `q = 1`, and at `S = ∅` / `m = 0` including `q = 0`). -/
theorem ckksSparseDiagLinearResidues_eq {m q ℓ : ℕ}
    (b : ℕ) (S : Finset (Fin (2 ^ m / 2))) (hq : S.Nonempty → q ≠ 0)
    (offsets : List ℕ) (hnd : q ≠ 1 → offsets.Nodup)
    (hmem : q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    ckksSparseDiagLinearResidues (2 ^ m) q b ℓ offsets
        (kskFamilyResidues rotPow)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (ctResidues ct) =
      ctResidues (sparseDiagLinear b S rotPow diagPt ct) := by
  dsimp only [ckksSparseDiagLinearResidues, ctResidues]
  rw [sparseDiagLinear_mask, sparseDiagLinear_body]
  by_cases hq1 : q = 1
  · subst hq1
    exact Prod.ext
      (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim (α := ZMod 1) _ 0, Nat.mod_one])
      (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim (α := ZMod 1) _ 0, Nat.mod_one])
  · by_cases hS : S.Nonempty
    · have : NeZero q := ⟨hq hS⟩
      simp only [List.map_map, Function.comp_def]
      exact Prod.ext
        (list_sum_getD_mod_eq offsets (hnd hq1) S (hmem hq1) _ _
          fun k hk => congrArg Prod.fst (sparseDiagLinear_term_eq b rotPow diagPt ct k hk))
        (list_sum_getD_mod_eq offsets (hnd hq1) S (hmem hq1) _ _
          fun k hk => congrArg Prod.snd (sparseDiagLinear_term_eq b rotPow diagPt ct k hk))
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hoff : offsets = [] := by
        cases offsets with
        | nil => rfl
        | cons k _ =>
          obtain ⟨_, hmem'⟩ := (hmem hq1 k).mp (List.mem_cons_self ..)
          exact absurd (hSe ▸ hmem') (Finset.notMem_empty _)
      subst hSe
      subst hoff
      simp only [List.map_nil, List.sum_nil, Nat.zero_mod, Finset.sum_empty]
      have h0 : (List.range (2 ^ m)).map (fun _ => 0) =
          polyResidues (0 : Negacyclic (ZMod q) (2 ^ m)).coeffs :=
        List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
      exact Prod.ext h0 h0

/-- `ckksDiagLinearResidues` computes `ctResidues (CKKS.diagLinear b rotPow diagPt ct)` for all
`m, q, ℓ : ℕ` with `m ≠ 0 → q ≠ 0` (holding unconditionally at `m = 0`, including `q = 0`). -/
theorem ckksDiagLinearResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → q ≠ 0)
    (b : ℕ) (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    ckksDiagLinearResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotPow)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (ctResidues ct) =
      ctResidues (diagLinear b rotPow diagPt ct) :=
  ckksSparseDiagLinearResidues_eq b Finset.univ
    (fun hne => hq fun hm => by
      subst hm
      exact Fin.elim0 hne.choose)
    (List.range (2 ^ m / 2)) (fun _ => List.nodup_range)
    (fun _ k => ⟨fun hk => ⟨List.mem_range.mp hk, Finset.mem_univ _⟩,
      fun ⟨hk, _⟩ => List.mem_range.mpr hk⟩)
    rotPow diagPt ct

/-- `ckksDecryptIntResidues` returns `List.replicate d 0` whenever both ciphertext components have
only zero entries. -/
theorem ckksDecryptIntResidues_zero_ct (d Q : ℕ) (s' : List ℕ) (ct : List ℕ × List ℕ)
    (h1 : ∀ x ∈ ct.1, x = 0) (h2 : ∀ x ∈ ct.2, x = 0) :
    ckksDecryptIntResidues d Q s' ct = List.replicate d 0 := by
  have hp1 := padResidues_eq_replicate_zero d Q ct.1 h1
  have hp2 := padResidues_eq_replicate_zero d Q ct.2 h2
  have hmul : negacyclicMulResidues d Q (List.replicate d 0) (padResidues d Q s') =
      List.replicate d 0 :=
    negacyclicMulResidues_zero_of_or d Q _ _ (Or.inl fun _ hx => List.eq_of_mem_replicate hx)
  simp [ckksDecryptIntResidues, hp1, hp2, hmul, subResidues, valMinAbsResidue]

/-- `ckksDecryptIntResidues` returns `List.replicate d 0` on `(List.replicate d 0,
List.replicate d 0)`. -/
theorem ckksDecryptIntResidues_zero_pair (d Q : ℕ) (s' : List ℕ) :
    ckksDecryptIntResidues d Q s' (List.replicate d 0, List.replicate d 0) =
      List.replicate d 0 :=
  ckksDecryptIntResidues_zero_ct d Q s' _
    (fun _ h => List.eq_of_mem_replicate h) (fun _ h => List.eq_of_mem_replicate h)

/-- `RLWE.ciphertextModSwitch` agrees with `CKKS.rescale` for all `d, q, q' : ℕ`. -/
theorem ciphertextModSwitch_eq_rescale {d q q' : ℕ} (ct : Ciphertext d q) :
    ciphertextModSwitch q' ct = rescale q q' ct :=
  Ciphertext.ext
    (Negacyclic.ext (funext fun _ => by simp [rescale_mask_coeffs, polyModSwitch_coeffs]))
    (Negacyclic.ext (funext fun _ => by simp [rescale_body_coeffs, polyModSwitch_coeffs]))

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksEncryptResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
secret key, mask, message, and error coefficients. -/
@[fun_prop]
theorem computableInPolyTime_ckksEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s a : α → List ℕ} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => ckksEncryptResidues (d x) (q x) (s x) (a x) (m x) (e x))
      enc encCtResidues := by
  have hf := ComputableInPolyTime.fst enc encUnary
  have hs' := ComputableInPolyTime.snd enc encUnary
  have hpa : ComputableInPolyTime (fun x => padResidues (d x) (q x) (a x))
      enc (encList encNat) := by realize_ppt
  have has : ComputableInPolyTime
      (fun x => negacyclicMulResidues (d x) (q x) (padResidues (d x) (q x) (a x))
        (padResidues (d x) (q x) (s x)))
      enc (encList encNat) := by realize_ppt
  have hsum : ComputableInPolyTime
      (fun p : α × ℕ =>
        ((negacyclicMulResidues (d p.1) (q p.1) (padResidues (d p.1) (q p.1) (a p.1))
          (padResidues (d p.1) (q p.1) (s p.1))).getD p.2 0 : ℤ) +
          (m p.1).getD p.2 0 + (e p.1).getD p.2 0)
      (encProd enc encUnary) encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.listGetDWithInput (has.comp hf) hs' 0))
        (ComputableInPolyTime.listGetDWithInput (hm.comp hf) hs' 0))
      (ComputableInPolyTime.listGetDWithInput (he.comp hf) hs' 0)
  have hq1 : ComputableInPolyTime (fun p : α × ℕ => q p.1) (encProd enc encUnary) encNat :=
    hq.comp hf
  have hbody := ComputableInPolyTime.mapWith (ComputableInPolyTime.intBin_emodNat' hsum hq1)
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hd)
  exact hpa.prod hbody

/-- `ckksDecryptIntResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
secret key, and ciphertext residues, outputting signed binary integers (`encList encIntBin`). -/
@[fun_prop]
theorem computableInPolyTime_ckksDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDecryptIntResidues (d x) (q x) (s x) (ct x))
      enc (encList encIntBin) := by
  have hph : ComputableInPolyTime
      (fun x => subResidues (q x) (padResidues (d x) (q x) (ct x).2)
        (negacyclicMulResidues (d x) (q x) (padResidues (d x) (q x) (ct x).1)
          (padResidues (d x) (q x) (s x))))
      enc (encList encNat) := by realize_ppt
  have hz : ComputableInPolyTime (fun p : α × ℕ => valMinAbsResidue (q p.1) p.2)
      (encProd enc encNat) encIntBin :=
    ComputableInPolyTime.valMinAbsResidue (by polytime) (by polytime)
  exact ComputableInPolyTime.mapWith hz (by polytime) hph

/-- `ckksMulRescaleResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`q'`, `b`, `ℓ`, relinearization key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_ckksMulRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksMulRescaleResidues (d x) (q x) (q' x) (b x) (ℓ x) (rlk x) (ct₁ x) (ct₂ x))
      enc encCtResidues :=
  computableInPolyTime_ctModSwitchResidues hq hq'
    (computableInPolyTime_mulRelinResidues hd hq hb hℓ hrlk h₁ h₂)

private theorem computableInPolyTime_ckksDiagTerm {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ k : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x =>
        let exp := powMod (2 * d x) 5 (k x)
        let c := (List.range (d x)).map fun i =>
          ((((diagPts x).getD (k x) []).getD i 0) % (q x : ℤ)).toNat
        ctMulConstResidues (d x) (q x) c
          (automorphKeySwitchResidues (d x) (q x) (b x) (ℓ x) exp
            ((rotPows x).getD (k x) []) (ct x)))
      enc encCtResidues := by
  have h2d : ComputableInPolyTime (fun x => 2 * d x) enc encNat := by realize_ppt
  have hexp : ComputableInPolyTime (fun x => powMod (2 * d x) 5 (k x)) enc encNat :=
    computableInPolyTime_powMod h2d (by polytime) hk
  have hrow : ComputableInPolyTime (fun x => (diagPts x).getD (k x) [])
      enc (encList encIntBin) :=
    ComputableInPolyTime.listGetD_binary [] hdiag hk
  have hrange : ComputableInPolyTime (fun x => List.range (d x)) enc (encList encUnary) := by
    realize_ppt
  have hc_step : ComputableInPolyTime
      (fun p : α × ℕ => ((((diagPts p.1).getD (k p.1) []).getD p.2 0) % (q p.1 : ℤ)).toNat)
      (encProd enc encUnary) encNat :=
    ComputableInPolyTime.intBin_emodNat'
      (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0) (by polytime)
  have hc := ComputableInPolyTime.mapWith hc_step ComputableInPolyTime.id' hrange
  have hrotk : ComputableInPolyTime (fun x => (rotPows x).getD (k x) [])
      enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary [] hrot hk
  have haks := computableInPolyTime_automorphKeySwitchResidues hd hq hb hℓ hexp hrotk hct
  exact computableInPolyTime_ctMulConstResidues hd hq hc haks

private theorem computableInPolyTime_sumCoords {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {terms : α → List (List ℕ × List ℕ)} {proj : List ℕ × List ℕ → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hterms : ComputableInPolyTime terms enc (encList encCtResidues))
    (hproj : ComputableInPolyTime proj encCtResidues (encList encNat)) :
    ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i =>
        ((terms x).map fun t => (proj t).getD i 0).sum % q x)
      enc (encList encNat) := by
  have hcol : ComputableInPolyTime
      (fun p : (α × ℕ) × (List ℕ × List ℕ) => (proj p.2).getD p.1.2 0)
      (encProd (encProd enc encUnary) encCtResidues) encNat :=
    ComputableInPolyTime.listGetDWithInput
      (hproj.comp (by polytime)) (by polytime) 0
  have hmapped : ComputableInPolyTime
      (fun p : α × ℕ => (terms p.1).map fun t => (proj t).getD p.2 0)
      (encProd enc encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWith hcol ComputableInPolyTime.id' (by polytime)
  have hrange : ComputableInPolyTime (fun x => List.range (d x)) enc (encList encUnary) := by
    realize_ppt
  exact ComputableInPolyTime.mapWith
    (by realize_ppt : ComputableInPolyTime
      (fun p : α × ℕ => ((terms p.1).map fun t => (proj t).getD p.2 0).sum % q p.1)
      (encProd enc encUnary) encNat)
    ComputableInPolyTime.id' hrange

/-- `ckksSparseDiagLinearResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b`, `ℓ`, `offsets`, rotation keys, signed diagonal polynomials, and ciphertext
residues. -/
@[fun_prop]
theorem computableInPolyTime_ckksSparseDiagLinearResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List ℕ × List ℕ))} {diagPts : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSparseDiagLinearResidues (d x) (q x) (b x) (ℓ x) (offsets x)
        (rotPows x) (diagPts x) (ct x))
      enc encCtResidues := by
  have hstep := computableInPolyTime_ckksDiagTerm
    (enc := encProd enc encNat) (d := fun p => d p.1) (q := fun p => q p.1)
    (b := fun p => b p.1) (ℓ := fun p => ℓ p.1) (k := Prod.snd)
    (rotPows := fun p => rotPows p.1) (diagPts := fun p => diagPts p.1) (ct := fun p => ct p.1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hterms := ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hoff
  exact (computableInPolyTime_sumCoords hd hq hterms (by polytime)).prod
    (computableInPolyTime_sumCoords hd hq hterms (by polytime))

/-- `ckksDiagLinearResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, rotation keys, signed diagonal polynomials, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_ckksDiagLinearResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {rotPows : α → List (List (List ℕ × List ℕ))} {diagPts : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksDiagLinearResidues (d x) (q x) (b x) (ℓ x) (rotPows x) (diagPts x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_ckksSparseDiagLinearResidues hd hq hb hℓ
    (ComputableInPolyTime.range_binary' ((ComputableInPolyTime.unary_div_const 2).comp hd))
    hrot hdiag hct

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `m = 2` (`d = 4`), `q = 257`, `q' = 65`, `b = 3`, `ℓ = 3`
-- (`2 ^ 9 = 512 ≥ 257`) with nonzero secret, masks, messages, error, relinearization key,
-- rotation keys, and diagonal polynomials verifying all five native operations and `CKKS.decrypt`.
private example :
    let s : Negacyclic (ZMod 257) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 256, 1, 0]
    let a₁ : Negacyclic (ZMod 257) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let a₂ : Negacyclic (ZMod 257) (2 ^ 2) := Negacyclic.ofCoeffs ![2, 4, 6, 8]
    let m₁ : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![10, -5, 3, -2]
    let m₂ : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![4, 1, -3, 2]
    let e : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let ct₁ := encrypt s a₁ m₁ e
    let ct₂ := encrypt s a₂ m₂ e
    let rlk : KeySwitchKey (2 ^ 2) 257 3 :=
      ⟨fun j =>
        let a : Negacyclic (ZMod 257) (2 ^ 2) := Negacyclic.ofCoeffs ![j.val + 2, j.val + 1, 1, 0]
        ⟨a, a * s + ((2 ^ (j.val * 3) : ℕ) : ZMod 257) • (s ^ 2) +
          castPoly (1 : Negacyclic ℤ (2 ^ 2))⟩⟩
    let rotPow : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 257 3 := fun _ => rlk
    let diagPt : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![2, -1, 3, 0], Negacyclic.ofCoeffs ![1, 2, -1, 1]]
    let S : Finset (Fin (2 ^ 2 / 2)) := {⟨1, by decide⟩}
    let sr := polyResidues s.coeffs
    let c₁ := ctResidues ct₁
    let c₂ := ctResidues ct₂
    let rlkr := kskResidues rlk
    let rotr := kskFamilyResidues rotPow
    let diagr := List.ofFn fun j => List.ofFn (diagPt j).coeffs
    ckksEncryptResidues (2 ^ 2) 257 sr (polyResidues a₁.coeffs) (List.ofFn m₁.coeffs)
        (List.ofFn e.coeffs) = c₁ ∧
      ckksDecryptIntResidues (2 ^ 2) 257 sr c₁ = [11, -6, 4, -2] ∧
      decode (by decide : (2 ^ 2 : ℕ) ≠ 0) (1 : ℝ) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues (2 ^ 2) 257 sr c₁).getD i.val 0) =
        decrypt (by decide : (2 ^ 2 : ℕ) ≠ 0) (1 : ℝ) s ct₁ ∧
      ckksMulRescaleResidues (2 ^ 2) 257 65 3 3 rlkr c₁ c₂ =
        ctResidues (rescale 257 65 (mulRelin 3 3 rlk ct₁ ct₂)) ∧
      ckksSparseDiagLinearResidues (2 ^ 2) 257 3 3 [1] rotr diagr c₁ =
        ctResidues (sparseDiagLinear 3 S rotPow diagPt ct₁) ∧
      ckksDiagLinearResidues (2 ^ 2) 257 3 3 rotr diagr c₁ =
        ctResidues (diagLinear 3 rotPow diagPt ct₁) := by
  intro s a₁ a₂ m₁ m₂ e ct₁ ct₂ rlk rotPow diagPt S sr c₁ c₂ rlkr rotr diagr
  have hdec : ckksDecryptIntResidues (2 ^ 2) 257 sr c₁ = [11, -6, 4, -2] := by
    rw [ckksDecryptIntResidues_eq (fun _ => by decide) s ct₁, phase_encrypt]
    simp only [m₁, e]
    decide
  exact ⟨ckksEncryptResidues_eq (fun _ => by decide) s a₁ m₁ e,
    hdec,
    decode_ckksDecryptIntResidues_eq_decrypt (by decide) 1 (fun _ _ => by decide) s ct₁,
    ckksMulRescaleResidues_eq 3 rlk ct₁ ct₂,
    ckksSparseDiagLinearResidues_eq 3 S (fun _ => by decide) [1] (fun _ => by decide)
      (fun _ k => by
        simp only [S, List.mem_singleton, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => ⟨by simp [h], h⟩, fun ⟨_, h⟩ => h⟩) rotPow diagPt ct₁,
    ckksDiagLinearResidues_eq (fun _ => by decide) 3 rotPow diagPt ct₁⟩

-- W2: degenerate boundaries (`d = 0`, `d = 1` / `Δ = 0` at `q = 0`, `m = 0`, `q = 1` with
-- duplicate `offsets = [0, 0]`, `q' = 0`, `offsets = []`, `q = 0`).
private example :
    let rot1 : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 1 0 := fun _ => ⟨Fin.elim0⟩
    let diag1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := fun _ => 0
    let S1 : Finset (Fin (2 ^ 1 / 2)) := {⟨0, by decide⟩}
    ckksEncryptResidues 0 0 [] [] [] [] = ([], []) ∧
      ckksDecryptIntResidues 0 0 [] ([], []) = [] ∧
      ckksDecryptIntResidues 2 1 [0, 0] ([0, 0], [0, 0]) = [0, 0] ∧
      decode (by decide : (1 : ℕ) ≠ 0) (1 : ℝ) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues 1 0 (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
          (ctResidues (⟨0, 0⟩ : Ciphertext 1 0))).getD i.val 0) =
        decrypt (by decide : (1 : ℕ) ≠ 0) (1 : ℝ) (0 : Negacyclic (ZMod 0) 1)
          (⟨0, 0⟩ : Ciphertext 1 0) ∧
      decode (by decide : (2 : ℕ) ≠ 0) (0 : ℝ) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues 2 0 (polyResidues (0 : Negacyclic (ZMod 0) 2).coeffs)
          (ctResidues (⟨0, 0⟩ : Ciphertext 2 0))).getD i.val 0) =
        decrypt (by decide : (2 : ℕ) ≠ 0) (0 : ℝ) (0 : Negacyclic (ZMod 0) 2)
          (⟨0, 0⟩ : Ciphertext 2 0) ∧
      ckksMulRescaleResidues 0 0 0 0 0 [] ([], []) ([], []) = ([], []) ∧
      ckksMulRescaleResidues 2 0 65 3 3 [] ([1, 2], [3, 4]) ([5, 6], [7, 8]) =
        ([0, 0], [0, 0]) ∧
      ckksMulRescaleResidues 2 257 0 3 3 [] ([1, 2], [3, 4]) ([5, 6], [7, 8]) =
        ([0, 0], [0, 0]) ∧
      ckksSparseDiagLinearResidues 1 0 3 3 [] [] [] ([0], [0]) = ([0], [0]) ∧
      ckksSparseDiagLinearResidues (2 ^ 1) 1 3 0 [0, 0]
          (kskFamilyResidues rot1)
          (List.ofFn fun j => List.ofFn (diag1 j).coeffs) (ctResidues (⟨0, 0⟩ : Ciphertext 2 1)) =
        ctResidues (sparseDiagLinear 3 S1 rot1 diag1 ⟨0, 0⟩) ∧
      ckksDiagLinearResidues 1 0 3 3 [] [] ([0], [0]) = ([0], [0]) ∧
      ckksDiagLinearResidues 4 1 3 3 [] [] ([0, 0, 0, 0], [0, 0, 0, 0]) =
        ([0, 0, 0, 0], [0, 0, 0, 0]) := by
  intro rot1 diag1 S1
  refine ⟨by decide, by decide, by decide,
    decode_ckksDecryptIntResidues_eq_decrypt (by decide) 1 (fun h _ => by omega) 0 ⟨0, 0⟩,
    decode_ckksDecryptIntResidues_eq_decrypt (by decide) 0 (fun _ h => absurd rfl h) 0 ⟨0, 0⟩,
    by decide, by decide, by decide, by decide,
    ckksSparseDiagLinearResidues_eq 3 S1 (fun _ => by decide) [0, 0] (fun h => absurd rfl h)
      (fun h => absurd rfl h) rot1 diag1 ⟨0, 0⟩,
    by decide, ?_⟩
  simp only [ckksDiagLinearResidues, ckksSparseDiagLinearResidues, Nat.mod_one]
  decide

end Cslib.Crypto.RLWE.CKKS
