/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Crypto.Computational.RLWE.TreePack
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Packed BFV ↔ TFHE Bidirectional Scheme Switching

Formalizes deterministic bidirectional switching between packed BFV ciphertexts over the
`2 × (2 ^ m / 2)` CRT slot encoding (`SlotBatching.batchEquiv` in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`) and `Vector`-materialized
dimension-`2 ^ m` scalar LWE/TFHE ciphertexts (`LWECiphertext`), yielding exact slotwise
non-polynomial lookup-table (`LUT`) evaluation on packed BFV ciphertexts (background:
[ChenDaiKimSong2021, ChillottiGamaGeorgievaIzabachene2016, FanVercauteren2012,
SmartVercauteren2014]):

1. **Exact CRT `SlotToCoeff` and `CoeffToSlot` matrices over `ZMod t`** (`bfvSlotToCoeffMat`,
   `bfvCoeffToSlotMat`, `bfvCenterDiag`): encodes the forward slot-to-coefficient map via
   `batchEquiv` evaluated on monomials `X ^ (slotIndex m row' col').val` and the inverse
   coefficient-to-slot map via `batchEquiv.symm` on slot indicators, with centered
   `centerLiftPoly` BSGS diagonals (`B_d = t / 2`).
2. **Exact `BFV slots → LWE`** (`bfvSlotsToLWENoiseBound`, `bfvSlotsToLWE`,
   `bfvSlotsToLWE_phase_and_noise_le`): applies `SlotBatching.fullLinear` with
   `bfvSlotToCoeffMat` and extracts all `2 ^ m` coefficients via `SchemeSwitch.sampleExtractAt`
   into a `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)` (materialized via `materializeLWECt`),
   tracking the exact `(q % t)` BFV wrap term (vanishing when `t ∣ q`).
3. **Exact `LWE → BFV slots`** (`lweToBFVSlotsNoiseBound`, `lweToBFVSlots`,
   `bfv_batchEquiv_decrypt_lweToBFVSlots`): packs `2 ^ m` scalar LWE ciphertexts under `s.coeffs`
   via `TreePack.packLWEsScaled` (`m` expansion keys, odd `q`, unit gain) and applies
   `SlotBatching.fullLinear` with `bfvCoeffToSlotMat`, recovering every slot exactly via
   `SlotBatching.bfv_batchEquiv_decrypt_fullLinear`.
4. **End-to-end exact slotwise LUT evaluation** (`bfvEvalLUT`,
   `bfv_batchEquiv_decrypt_bfvEvalLUT`): composes `bfvSlotsToLWE`, per-slot
   `SchemeSwitch.lweEvalLUT` (directly under `s.coeffs`, no round-trip LWE key switch), and
   `lweToBFVSlots` to recover exact `g row col : ZMod t` simultaneously in every slot `(row, col)`
   with zero approximation error for any negacyclic LUT `f` satisfying the slotwise flatness
   condition (covering non-polynomial functions on half-range `[0, t / 2)` that are locally
   constant across each slot's flatness neighborhood modulo `2 * 2 ^ m`, e.g. threshold /
   piecewise-constant functions or arbitrary functions on sufficiently separated inputs).

## Scope

All results are deterministic algebraic identities and worst-case `ℓ_∞` noise bounds for the
`2 × (2 ^ m / 2)` CRT slot layout (`1 ≤ m`, prime `t`, primitive `2 * 2 ^ m`-th root `ζ : ZMod t`,
and odd `q` for `lweToBFVSlots` / `bfvEvalLUT` via `TreePack.packLWEsScaled`). Every public
definition is computable (`0` `noncomputable` definitions), `fullLinear` intermediates are
materialized via `materializeCiphertext` to avoid repeated BSGS re-evaluation under coefficient
reads, and multi-ciphertext outputs are materialized in `Vector` via `materializeLWECt`;
`bfvSlotsToLWE` and `lweToBFVSlots` accept precomputed BSGS diagonals `diagSame, diagCross`, and
`bfvEvalLUT` invokes `bfvSlotsToLWE`, per-slot `lweEvalLUT`, and `lweToBFVSlots` directly with no
asymptotic runtime claim proved.

This module is the exact-arithmetic BFV counterpart to approximate CKKS switching in
`CslibFrontier/Crypto/Computational/RLWE/SchemeSwitch.lean` (which uses `InspiRING.pack` and
canonical-embedding error bounds). It uses `TreePack.packLWEsScaled` (online `m`-key tree packing
with no offline CRS preprocessing) rather than `InspiRING.pack`. Because blind rotation shares ring
dimension `2 ^ m ≤ t / 2` and nonzero binary secrets enforce flatness radius `≥ 1`, arbitrary
pointwise functions on `[0, t / 2)` without local flatness are not covered; full-domain
non-negacyclic LUTs on `[0, t)`, security reductions, prime-power plaintext moduli, and native
runtime certificates are also out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotToCoeffMat`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvCoeffToSlotMat`: exact `2 × 2` block matrices of
  `h × h` matrices over `ZMod t` moving CRT slots to coefficients and back.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvCenterDiag`: centered `centerLiftPoly` lift of
  `SlotBatching.diagPoly` (`B_d = t / 2`), with interface lemmas `castPoly_bfvCenterDiag` and
  `abs_bfvCenterDiag_le`.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotsToLWENoiseBound`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.lweToBFVSlotsNoiseBound`: closed-form worst-case `ℓ_∞` noise
  bounds (including the exact `(q % t)` wrap term for `bfvSlotsToLWE`).
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotsToLWE`: forward `BFV slots → LWE` switch returning a
  materialized `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)`.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.lweToBFVSlots`: inverse `LWE → BFV slots` switch via
  `TreePack.packLWEsScaled` and `SlotBatching.fullLinear`.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvEvalLUT`: end-to-end exact slotwise LUT evaluation
  composing `bfvSlotsToLWE`, per-slot `SchemeSwitch.lweEvalLUT`, and `lweToBFVSlots`.

## Main results

* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotToCoeffMat_mulVec`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvCoeffToSlotMat_mulVec`: exact matrix–vector identities
  over `SlotBatching.batchEquiv` and `SlotBatching.slotIndex`.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotsToLWE_phase_and_noise_le`: exact BFV-scaled LWE
  phases and worst-case `ℓ_∞` noise bound (with exact `(q % t)` wrap term) across all `2 ^ m`
  extracted ciphertexts.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfv_batchEquiv_decrypt_lweToBFVSlots`: exact slotwise BFV
  decryption recovery for `lweToBFVSlots` (`0 < q` derived from `hdec`).
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfv_batchEquiv_decrypt_bfvEvalLUT`: end-to-end exact
  slotwise BFV decryption recovering `g row col` simultaneously in every slot `(row, col)` under
  the modulo-`2 * 2 ^ m` approximation, flatness, and noise-budget guards (`0 < q` derived from
  `hdec`).

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BFVSchemeSwitch

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open Cslib.Crypto.RLWE.SlotBatching Cslib.Crypto.RLWE.SchemeSwitch
open Cslib.Crypto.RLWE.TreePack Cslib.Crypto.RLWE.TFHE

/-! ### 1. Exact CRT `SlotToCoeff` and `CoeffToSlot` Matrices over `ZMod t` -/

/-- Exact `2 × 2` block matrix over `ZMod t` mapping CRT slot vector `u` to the polynomial whose
coefficients store `u ((slotIndexEquiv hm).symm r)`. -/
@[expose] def bfvSlotToCoeffMat {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t) :=
  fun row row' => Matrix.of fun col col' =>
    batchEquiv hm ζ hprim (negacyclicMonomial (slotIndex m row' col').val) row col

/-- Exact `2 × 2` block matrix over `ZMod t` mapping CRT slots of `w` to the slot vector storing
`w.coeffs (slotIndex m row col)` at slot `(row, col)`. -/
@[expose] def bfvCoeffToSlotMat {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t) :=
  fun row row' => Matrix.of fun col col' =>
    ((batchEquiv hm ζ hprim).symm fun r c => if r = row' ∧ c = col' then 1 else 0).coeffs
      (slotIndex m row col)

/-- Centered integer lift (`B_d = t / 2`) of the `(i, j)` BSGS diagonal polynomial for a per-row
matrix pair `M` over `ZMod t`. -/
@[expose] def bfvCenterDiag {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n₁ n₂ : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)) :
    Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) :=
  fun i j => centerLiftPoly (diagPoly hm ζ hprim n₁ i.val j.val M)

/-- Reducing `bfvCenterDiag` modulo `t` recovers `SlotBatching.diagPoly`. -/
@[simp] theorem castPoly_bfvCenterDiag {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n₁ n₂ : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (i : Fin n₂) (j : Fin n₁) :
    castPoly (q := t) (bfvCenterDiag hm ζ hprim n₁ n₂ M i j) =
      diagPoly hm ζ hprim n₁ i.val j.val M :=
  castPoly_centerLiftPoly _

/-- Every coefficient of `bfvCenterDiag` has magnitude at most `t / 2`. -/
theorem abs_bfvCenterDiag_le {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n₁ n₂ : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m)) :
    |(bfvCenterDiag hm ζ hprim n₁ n₂ M i j).coeffs idx| ≤ ((t / 2 : ℕ) : ℤ) :=
  abs_centerLiftPoly_le _ idx

/-- Applying `bfvSlotToCoeffMat` to slot vector `u` yields the CRT slots of the polynomial whose
`r`-th coefficient is `u ((slotIndexEquiv hm).symm r)`. -/
theorem bfvSlotToCoeffMat_mulVec {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    ∑ row' : Fin 2, (bfvSlotToCoeffMat hm ζ hprim row row').mulVec (u row') col =
      batchEquiv hm ζ hprim
        (Negacyclic.ofCoeffs fun r =>
          u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2) row col := by
  let p : Negacyclic (ZMod t) (2 ^ m) :=
    Negacyclic.ofCoeffs fun r => u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2
  have hp_sum : p = ∑ r : Fin (2 ^ m), p.coeffs r • negacyclicMonomial r.val := by
    simpa only [galoisAutomorph_one, mul_one] using galoisAutomorph_apply 1 ⟨0, rfl⟩ p
  have hp : p = ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2),
      u r c • negacyclicMonomial (slotIndex m r c).val := by
    rw [hp_sum, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (slotIndexEquiv hm) _ _ fun rc => ?_).symm
    simp only [p, slotIndexEquiv_apply]
    rw [← slotIndexEquiv_apply hm rc, Equiv.symm_apply_apply]
  change (∑ row' : Fin 2, (bfvSlotToCoeffMat hm ζ hprim row row').mulVec (u row') col) =
    batchEquiv hm ζ hprim p row col
  rw [hp, map_sum]
  simp only [Finset.sum_apply, map_sum, Matrix.mulVec, dotProduct, bfvSlotToCoeffMat,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun row' _ => Finset.sum_congr rfl fun col' _ => ?_
  have hsmul : ∀ (a : ZMod t) (q : Negacyclic (ZMod t) (2 ^ m)),
      batchEquiv hm ζ hprim (a • q) row col = batchEquiv hm ζ hprim q row col * a := fun a q => by
    rw [Algebra.smul_def, map_mul, mul_comm]
    simp [Algebra.algebraMap_eq_smul_one]
  exact (hsmul (u row' col') (negacyclicMonomial (slotIndex m row' col').val)).symm

/-- Applying `bfvCoeffToSlotMat` to the CRT slots of `w` extracts `w.coeffs (slotIndex m row col)`
at slot `(row, col)`. -/
theorem bfvCoeffToSlotMat_mulVec {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (w : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    ∑ row' : Fin 2,
      (bfvCoeffToSlotMat hm ζ hprim row row').mulVec (batchEquiv hm ζ hprim w row') col =
      w.coeffs (slotIndex m row col) := by
  let e : Fin 2 → Fin (2 ^ m / 2) → (Fin 2 → Fin (2 ^ m / 2) → ZMod t) :=
    fun row' col' r c => if r = row' ∧ c = col' then 1 else 0
  have hdecomp : batchEquiv hm ζ hprim w =
      ∑ row' : Fin 2, ∑ col' : Fin (2 ^ m / 2),
        batchEquiv hm ζ hprim w row' col' • e row' col' := by
    funext r c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        simp [hc'.symm]
      · intro h
        exact absurd (Finset.mem_univ c) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun _ _ => by simp [hr'.symm]
    · intro h
      exact absurd (Finset.mem_univ r) h
  have hw : w = ∑ row' : Fin 2, ∑ col' : Fin (2 ^ m / 2),
      batchEquiv hm ζ hprim w row' col' • (batchEquiv hm ζ hprim).symm (e row' col') := by
    apply (batchEquiv hm ζ hprim).injective
    rw [map_sum]
    conv_lhs => rw [hdecomp]
    refine Finset.sum_congr rfl fun row' _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun col' _ => ?_
    funext r c
    symm
    rw [Algebra.smul_def, map_mul, RingEquiv.apply_symm_apply]
    simp [Algebra.algebraMap_eq_smul_one]
  conv_rhs => rw [hw]
  simp only [Negacyclic.coeffs_sum, Negacyclic.coeffs_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, bfvCoeffToSlotMat, Matrix.of_apply, e]
  refine Finset.sum_congr rfl fun row' _ => Finset.sum_congr rfl fun col' _ => mul_comm _ _

/-! ### 2. Exact `BFV slots → LWE` Switching -/

/-- Closed-form worst-case `ℓ_∞` noise bound for `bfvSlotsToLWE`, including the exact `(q % t)`
BFV wrap term (which vanishes whenever `t ∣ q`). -/
@[expose] def bfvSlotsToLWENoiseBound (m t q b ℓ n₁ n₂ B_ksk B_d B_m B_in : ℕ) : ℕ :=
  2 * (n₂ * n₁ * 2 ^ m * B_d * B_in) +
    (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
      (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
    (q % t) * ((2 * (n₂ * n₁ * 2 ^ m * B_d * B_m) + (t - 1)) / t)

/-- Forward `BFV slots → LWE` switch: applies `SlotBatching.fullLinear` with precomputed BSGS
diagonals `diagSame, diagCross` and extracts all `2 ^ m` coefficients via
`SchemeSwitch.sampleExtractAt` into a materialized `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)`. -/
@[expose] def bfvSlotsToLWE {m q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Vector (LWECiphertext (2 ^ m) q) (2 ^ m) :=
  let ct_c := materializeCiphertext
    (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct)
  Vector.ofFn fun r => materializeLWECt (sampleExtractAt r ct_c)

private theorem castPoly_bfvSlotToCoeff_bsgs_eq {m t n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r.rev))
    (p : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hp : castPoly (q := t) p = (batchEquiv hm ζ hprim).symm u) :
    castPoly (q := t) (bsgsPoly diagSame p +
        bsgsPoly diagCross (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p)) =
      Negacyclic.ofCoeffs fun r =>
        u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2 := by
  apply (batchEquiv hm ζ hprim).injective
  funext row col
  rw [map_add, castPoly, mapPoly_bsgsPoly, mapPoly_bsgsPoly, mapPoly_galoisAutomorph, hp,
    map_add, Pi.add_apply, Pi.add_apply,
    show (fun i j => castPoly (q := t) (diagSame i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r)
      from funext fun i => funext fun j => hSame_mod i j,
    show (fun i j => castPoly (q := t) (diagCross i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r.rev)
      from funext fun i => funext fun j => hCross_mod i j,
    batchEquiv_bsgsPoly hm ζ hprim hn, batchEquiv_bsgsPoly hm ζ hprim hn]
  simp only [batchEquiv_galois_swap, RingEquiv.apply_symm_apply]
  rw [← bfvSlotToCoeffMat_mulVec hm ζ hprim u row col]
  fin_cases row <;> simp [Fin.sum_univ_two, Fin.rev, add_comm]

/-- Phase and worst-case `ℓ_∞` noise bound for `bfvSlotsToLWE`: every extracted LWE ciphertext
`cts[r.val]` has phase `(BFV.delta q t : ℤ) * (u ((slotIndexEquiv hm).symm r)).val + e_r` modulo
`q` with `|e_r| ≤ bfvSlotsToLWENoiseBound`, accepting any plaintext lift `m0` bounded by `B_m`. -/
theorem bfvSlotsToLWE_phase_and_noise_le {m t q b ℓ n₁ n₂ B_ksk B_d B_m B_in : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      e_swap)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (m0 v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • m0 + v))
    (hmu : castPoly (q := t) m0 = (batchEquiv hm ζ hprim).symm u)
    (hm0 : ∀ i : Fin (2 ^ m), |m0.coeffs i| ≤ B_m)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_in) :
    let cts := bfvSlotsToLWE b babyKeys giantKeys swapKey diagSame diagCross ct
    ∀ r : Fin (2 ^ m), ∃ e_r : ℤ,
      cts[r.val].phase s.coeffs =
        ((BFV.delta q t : ℤ) *
            ((u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
          e_r : ZMod q) ∧
      |e_r| ≤ (bfvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_m B_in : ℤ) := by
  intro cts
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  obtain ⟨e_ks, hp, he_ks⟩ := fullLinear_phase_and_noise_le b ℓ n₁ n₂ 1 B_ksk B_d hq s babyKeys
    e_baby (fun j hj => by simpa using hbaby j hj) he_baby giantKeys e_giant
    (fun i hi => by simpa using hgiant i hi) he_giant swapKey e_swap (by simpa using hswap) he_swap
    diagSame diagCross hSame_bd hCross_bd ct _ hph
  let sw (p : Negacyclic ℤ (2 ^ m)) :=
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p
  let mOut : Negacyclic ℤ (2 ^ m) := bsgsPoly diagSame m0 + bsgsPoly diagCross (sw m0)
  let vOut : Negacyclic ℤ (2 ^ m) := bsgsPoly diagSame v + bsgsPoly diagCross (sw v)
  let target : Negacyclic (ZMod t) (2 ^ m) :=
    Negacyclic.ofCoeffs fun r => u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2
  have hmOut_cast : castPoly (q := t) mOut = target :=
    castPoly_bfvSlotToCoeff_bsgs_eq hm ζ hprim hn diagSame diagCross hSame_mod hCross_mod m0 u hmu
  obtain ⟨k, hk⟩ := exists_quot_of_castPoly_eq t mOut (BFV.plainLift target)
    (by rw [hmOut_cast, BFV.castPoly_plainLift])
  have hbd_pair (x : Negacyclic ℤ (2 ^ m)) (B : ℕ) (hx : ∀ i, |x.coeffs i| ≤ B) (r : Fin (2 ^ m)) :
      |(bsgsPoly diagSame x + bsgsPoly diagCross (sw x)).coeffs r| ≤
        (2 * (n₂ * n₁ * 2 ^ m * B_d * B) : ℕ) := by
    have hcop := (Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m
    simpa only [← two_mul, Nat.cast_mul, Nat.cast_ofNat] using Negacyclic.abs_add_coeffs_le
      (abs_bsgsPoly_le hSame_bd hx) (abs_bsgsPoly_le hCross_bd
        (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m) hcop hx)) r
  have hk_bd (r : Fin (2 ^ m)) :
      |k.coeffs r| ≤ (((2 * (n₂ * n₁ * 2 ^ m * B_d * B_m) + (t - 1)) / t : ℕ) : ℤ) := by
    rw [Int.natCast_ediv]
    refine Int.le_ediv_of_mul_le (Nat.cast_pos.mpr (Fact.out : t.Prime).pos) ?_
    rw [mul_comm, ← abs_of_nonneg (Nat.cast_nonneg (α := ℤ) t), ← abs_mul,
      show (t : ℤ) * k.coeffs r = mOut.coeffs r - (BFV.plainLift target).coeffs r by
        have := congrArg (fun p => p.coeffs r) hk
        simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at this
        linarith, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hbd_pair m0 B_m hm0 r) (BFV.abs_plainLift_le target r))
  have hph_final :
      (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift target +
        (vOut + e_ks - ((q % t : ℕ) : ℤ) • k)) := by
    rw [hp, show bsgsPoly diagSame ((BFV.delta q t : ℤ) • m0 + v) +
        bsgsPoly diagCross (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
          ((BFV.delta q t : ℤ) • m0 + v)) + ((1 : ℕ) : ℤ) • e_ks =
        (BFV.delta q t : ℤ) • mOut + (vOut + e_ks) by
      simp only [sw, mOut, vOut, map_add, map_zsmul, bsgsPoly_add, bsgsPoly_zsmul, smul_add,
        Nat.cast_one, one_zsmul]
      abel, hk, smul_add, map_add, map_add, BFV.castPoly_delta_mul_t]
    simp only [map_add, map_sub]
    abel
  refine fun r => ⟨vOut.coeffs r + e_ks.coeffs r - ((q % t : ℕ) : ℤ) * k.coeffs r, ?_, ?_⟩
  · simp only [cts, bfvSlotsToLWE, Vector.getElem_ofFn, materializeLWECt_eq,
      materializeCiphertext_eq, phase_sampleExtractAt, hph_final, coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift, target,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  · have hwrap : |((q % t : ℕ) : ℤ) * k.coeffs r| ≤
        (((q % t) * ((2 * (n₂ * n₁ * 2 ^ m * B_d * B_m) + (t - 1)) / t) : ℕ) : ℤ) := by
      simpa only [abs_mul, Int.natCast_natAbs, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (q % t)),
        Nat.cast_mul] using mul_le_mul_of_nonneg_left (hk_bd r) (Nat.cast_nonneg (q % t))
    simp only [bfvSlotsToLWENoiseBound, Nat.cast_add]
    linarith [abs_sub (vOut.coeffs r + e_ks.coeffs r) (((q % t : ℕ) : ℤ) * k.coeffs r),
      abs_add_le (vOut.coeffs r) (e_ks.coeffs r), hbd_pair v B_in hv r, he_ks r, hwrap]

/-! ### 3. Exact `LWE → BFV slots` Switching -/

/-- Closed-form worst-case `ℓ_∞` noise bound for `lweToBFVSlots` (prior to the final `(q % t)`
wrap term in `bfv_batchEquiv_decrypt_lweToBFVSlots`). -/
@[expose] def lweToBFVSlotsNoiseBound
    (m b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) : ℕ :=
  2 * (n₂ * n₁ * 2 ^ m * B_d * packLWEsScaledNoiseBound m b_pk ℓ_pk B_pk B_in) +
    (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
      (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)

/-- Inverse `LWE → BFV slots` switch: packs `2 ^ m` scalar LWE ciphertexts under `s.coeffs` via
`TreePack.packLWEsScaled` (`m` expansion keys, odd `q`, unit gain) and applies
`SlotBatching.fullLinear` with precomputed BSGS diagonals `diagSame, diagCross`. -/
@[expose] def lweToBFVSlots {m q ℓ_pk ℓ n₁ n₂ : ℕ} (b_pk b : ℕ)
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let packed := packLWEsScaled b_pk expKeys fun r => cts[r.val]
  materializeCiphertext (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross packed)

/-- Exact slotwise BFV decryption correctness for `lweToBFVSlots`: recovers
`w (slotIndex m row col)` simultaneously in every slot `(row, col)` under `hdec` (`0 < q` is
derived from `hdec`). -/
theorem bfv_batchEquiv_decrypt_lweToBFVSlots
    {m t q b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (hq_odd : Odd q) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (hexp : CoeffExpansion.IsExpandKey le_rfl b_pk s expKeys B_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      e_swap)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvCoeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvCoeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m))
    (w : Fin (2 ^ m) → ZMod t) (eIn : Fin (2 ^ m) → ℤ)
    (hph : ∀ r : Fin (2 ^ m),
      cts[r.val].phase s.coeffs = ((BFV.delta q t : ℤ) * ((w r).val : ℤ) + eIn r : ZMod q))
    (he : ∀ r : Fin (2 ^ m), |eIn r| ≤ (B_in : ℤ))
    (hdec : 2 * (t * lweToBFVSlotsNoiseBound m b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BFV.decrypt t s
      (lweToBFVSlots b_pk b expKeys babyKeys giantKeys swapKey diagSame diagCross cts)) row col =
      w (slotIndex m row col) := by
  let wPoly : Negacyclic (ZMod t) (2 ^ m) := Negacyclic.ofCoeffs w
  obtain ⟨e_pack, hph_pack, he_pack⟩ := packLWEsScaled_phase_and_noise_le (fun _ => hq_odd) b_pk
    (fun _ => hq_pk) s expKeys hexp (fun r => cts[r.val])
    (fun r => ((BFV.delta q t : ℤ) * ((w r).val : ℤ) : ZMod q)) eIn hph he
  have hph_bfv : (packLWEsScaled b_pk expKeys fun r => cts[r.val]).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift
        ((batchEquiv hm ζ hprim).symm (batchEquiv hm ζ hprim wPoly)) + e_pack) := by
    rw [RingEquiv.symm_apply_apply, hph_pack]
    ext r
    simp only [Negacyclic.coeffs_add, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift, wPoly,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hdec_eq := bfv_batchEquiv_decrypt_fullLinear hm ζ hprim hn hq_lin s babyKeys e_baby he_baby
    giantKeys e_giant he_giant hbaby hgiant swapKey e_swap hswap he_swap
    (bfvCoeffToSlotMat hm ζ hprim) diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd
    _ (batchEquiv hm ζ hprim wPoly) e_pack hph_bfv he_pack hdec row col
  simpa only [lweToBFVSlots, materializeCiphertext_eq, bfvCoeffToSlotMat_mulVec hm ζ hprim wPoly
    row col, wPoly, Negacyclic.coeffs_ofCoeffs] using hdec_eq

/-! ### 4. End-to-End Exact Slotwise LUT Evaluation -/

/-- End-to-end exact slotwise non-polynomial LUT evaluation on packed BFV ciphertexts: switches
slots to `2 ^ m` scalar LWE ciphertexts (`bfvSlotsToLWE`), evaluates `SchemeSwitch.lweEvalLUT` on
each ciphertext (returning directly under `s.coeffs`), and packs back into CRT slots
(`lweToBFVSlots`). -/
@[expose] def bfvEvalLUT {m q ℓ n₁ n₂ ℓ_g ℓ_ks ℓ_pk n : ℕ}
    (b b_g b_ks b_pk : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let cts := bfvSlotsToLWE b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let evaled := Vector.ofFn fun r => materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val])
  lweToBFVSlots b_pk b expKeys babyKeys giantKeys swapKey diagSameC2S diagCrossC2S evaled

/-- **End-to-end exact `bfvEvalLUT` decryption correctness**: under the modulo-`2 * 2 ^ m` slot
approximation, flatness covering `bfvSlotsToLWENoiseBound`, LWE key switching, and modulus-switch
rounding, and the `lweToBFVSlots` noise budget (`0 < q` derived from `hdec`), `BFV.decrypt`
recovers `g row col` exactly in every slot `(row, col)`. -/
theorem bfv_batchEquiv_decrypt_bfvEvalLUT
    {m t q b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk n B_ksk B_d B_m B_in B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      e_swap)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvSlotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g s s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) s.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hfg : ∀ row col, f (mSlot row col) = ((BFV.delta q t * (g row col).val : ℕ) : ZMod q))
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (hexp : CoeffExpansion.IsExpandKey le_rfl b_pk s expKeys B_exp)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvCoeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => bfvCoeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (m0 v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • m0 + v))
    (hmu : castPoly (q := t) m0 = (batchEquiv hm ζ hprim).symm u)
    (hm0 : ∀ i : Fin (2 ^ m), |m0.coeffs i| ≤ B_m)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_in)
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (BFV.delta q t * (u row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bfvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_m B_in +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * (t * lweToBFVSlotsNoiseBound m b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
          (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BFV.decrypt t s
      (bfvEvalLUT b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
        bk ksk f expKeys diagSameC2S diagCrossC2S ct)) row col =
      g row col := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let cts := bfvSlotsToLWE b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let E_s2c := bfvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_m B_in
  have hmid := bfvSlotsToLWE_phase_and_noise_le hm ζ hprim hn hq_lin s babyKeys e_baby hbaby
    he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap diagSameS2C diagCrossS2C
    hSameS2C_mod hCrossS2C_mod hSameS2C_bd hCrossS2C_bd ct u m0 v hph hmu hm0 hv
  have hslot (r : Fin (2 ^ m)) : ∃ e_r : ℤ,
      (materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val])).phase s.coeffs =
        ((BFV.delta q t : ℤ) *
            ((g ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
          e_r : ZMod q) ∧
      |e_r| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℤ) := by
    let rc := (slotIndexEquiv hm).symm r
    obtain ⟨e_s, hph_s, hbd_s⟩ := hmid r
    obtain ⟨k, htol_k⟩ := htol rc.1 rc.2
    let μ_q : ℤ := (BFV.delta q t : ℤ) * ((u rc.1 rc.2).val : ℤ) + e_s
    have htol_q : ∃ k : ℤ, |(2 * (2 ^ m : ℕ) : ℝ) / q * (μ_q : ℝ) -
        (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤
        tol + (2 * (2 ^ m : ℕ) : ℝ) / q * (E_s2c : ℝ) := by
      refine ⟨k, ?_⟩
      set α : ℝ := (2 * (2 ^ m : ℕ) : ℝ) / q
      have hmul : |α * (e_s : ℝ)| ≤ α * (E_s2c : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbd_s) (by positivity)
      rw [show α * (μ_q : ℝ) - (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ)) =
        (α * (BFV.delta q t * (u rc.1 rc.2).val : ℝ) -
          (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))) + α * (e_s : ℝ) by
          simp only [μ_q, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          ring]
      exact (abs_add_le _ _).trans (add_le_add htol_k hmul)
    obtain ⟨e_r, hph_e, hbd_e⟩ := lweEvalLUT_phase_and_error_le b_g b_ks B_rgsw B_lweks hq_g hq_ks
      s s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf cts[r.val] (mSlot rc.1 rc.2) μ_q
      (tol + (2 * (2 ^ m : ℕ) : ℝ) / q * (E_s2c : ℝ))
      (by simpa only [μ_q, rc, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hph_s) htol_q
      (fun δ hδ => hflat rc.1 rc.2 δ (by
        rw [Nat.cast_add, mul_add]
        linarith))
    refine ⟨e_r, ?_, hbd_e⟩
    rw [materializeLWECt_eq, hph_e, hfg rc.1 rc.2]
    simp only [rc, Nat.cast_mul, Int.cast_natCast]
  choose e_lut he_ph he_bd using hslot
  have hdec_eq := bfv_batchEquiv_decrypt_lweToBFVSlots hm hq_odd ζ hprim hn hq_pk hq_lin s
    expKeys hexp babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap
    hswap he_swap diagSameC2S diagCrossC2S hSameC2S_mod hCrossC2S_mod hSameC2S_bd hCrossC2S_bd
    (Vector.ofFn fun r => materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val]))
    (fun r => g ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2) e_lut
    (fun r => by simpa only [Vector.getElem_ofFn] using he_ph r) he_bd hdec row col
  have hinv : (slotIndexEquiv hm).symm (slotIndex m row col) = (row, col) := by
    rw [← slotIndexEquiv_apply hm (row, col), Equiv.symm_apply_apply]
  simpa only [bfvEvalLUT, hinv] using hdec_eq

/-! ### 5. Non-Vacuous and Boundary Witnesses -/

-- Witness W1: `m = 3` (`d = 8, h = 4, n₁ = 2, n₂ = 2`), `t = 17`, `ζ = 3` (`3^8 ≡ -1 mod 17`),
-- odd `q = 17 * (2 ^ 50 + 1)` (`q % 17 = 0`), `b = 10, ℓ = 6`, nonzero secret `S = X`, nonzero
-- binary secret `s_in = ![true]`, nonzero masks `1` on ALL ciphertexts and keys, nonzero errors
-- `1`, 4 distinct slot values `{1, 2, 5, 6}`, and a non-polynomial threshold LUT `x ≥ 4 ? 1 : 0`
-- on `[0, 8)`, exercising end-to-end `bfv_batchEquiv_decrypt_bfvEvalLUT`.
private def wit1Q : ℕ := 17 * (2 ^ 50 + 1)
private def wit1S : Negacyclic (ZMod wit1Q) 8 := negacyclicX
private def wit1KSK (s' : Negacyclic (ZMod wit1Q) 8) : KeySwitchKey 8 wit1Q 6 :=
  kskEncrypt 10 wit1S s' (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8))
private def wit1U : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 5, 6], ![6, 5, 2, 1]]
private def wit1G : Fin 2 → Fin 4 → ZMod 17 := ![![0, 0, 1, 1], ![1, 1, 0, 0]]
private def wit1MSlot : Fin 2 → Fin 4 → ZMod 16 := ![![1, 2, 5, 6], ![6, 5, 2, 1]]
private def wit1LUT (x : ZMod 16) : ZMod wit1Q :=
  if x.val < 4 then 0 else if x.val < 8 then (BFV.delta wit1Q 17 : ZMod wit1Q)
  else if x.val < 12 then 0 else -(BFV.delta wit1Q 17 : ZMod wit1Q)

private theorem wit1_lut_negacyclic : IsNegacyclicLUT 8 wit1Q wit1LUT := by
  have h1 : ∀ x : ZMod 16,
      (if (x + 8).val < 4 then (0 : ℤ) else if (x + 8).val < 8 then 1
       else if (x + 8).val < 12 then 0 else -1) =
      -(if x.val < 4 then 0 else if x.val < 8 then 1 else if x.val < 12 then 0 else -1) := by
    decide
  have hmul : ∀ y : ZMod 16, wit1LUT y = (BFV.delta wit1Q 17 : ZMod wit1Q) *
      ((if y.val < 4 then (0 : ℤ) else if y.val < 8 then 1
        else if y.val < 12 then 0 else -1 : ℤ) : ZMod wit1Q) := fun y => by
    unfold wit1LUT
    split_ifs <;> simp
  intro x
  change wit1LUT (x + 8) = -wit1LUT x
  rw [hmul (x + 8), hmul x, h1 x, Int.cast_neg, mul_neg]

private theorem wit1_htol (r : Fin 2) (c : Fin 4) : ∃ k : ℤ,
    |(2 * (2 ^ 3 : ℕ) : ℝ) / wit1Q * (BFV.delta wit1Q 17 * (wit1U r c).val : ℝ) -
      (((wit1MSlot r c).val : ℝ) + (k : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ))| ≤ 2 / 5 := by
  refine ⟨0, ?_⟩
  have hv : (wit1U r c).val = (wit1MSlot r c).val := by
    revert r c
    decide
  have hb : ((wit1MSlot r c).val : ℝ) ≤ 6 := by
    exact_mod_cast (show (wit1MSlot r c).val ≤ 6 by
      revert r c
      decide)
  have hq : (2 * (2 ^ 3 : ℕ) : ℝ) / wit1Q * (BFV.delta wit1Q 17 : ℝ) = 16 / 17 := by
    norm_num [wit1Q, BFV.delta]
  rw [hv, ← mul_assoc, hq, Int.cast_zero, zero_mul, add_zero,
    show (16 : ℝ) / 17 * ((wit1MSlot r c).val : ℝ) - ((wit1MSlot r c).val : ℝ) =
      -((wit1MSlot r c).val : ℝ) / 17 by ring,
    abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 17)]
  linarith

private theorem wit1_hflat (r : Fin 2) (c : Fin 4) (δ : ℤ) (hbd : |(δ : ℝ)| ≤ 3 / 2) :
    wit1LUT (wit1MSlot r c + (δ : ZMod 16)) = wit1LUT (wit1MSlot r c) := by
  have ⟨hlo, hhi⟩ := abs_le.mp hbd
  have h1 : -1 ≤ δ := by
    have : (-2 : ℤ) < δ := by exact_mod_cast (by linarith : (-2 : ℝ) < δ)
    omega
  have h2 : δ ≤ 1 := by
    have : δ < (2 : ℤ) := by exact_mod_cast (by linarith : (δ : ℝ) < 2)
    omega
  have hfin : ∀ k : Fin 3, ∀ r' : Fin 2, ∀ c' : Fin 4,
      wit1LUT (wit1MSlot r' c' + (((k.val : ℤ) - 1 : ℤ) : ZMod 16)) =
        wit1LUT (wit1MSlot r' c') := by decide
  simpa only [show (((δ + 1).toNat : ℕ) : ℤ) - 1 = δ by omega] using
    hfin ⟨(δ + 1).toNat, by omega⟩ r c

private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let baby : Fin 2 → KeySwitchKey 8 wit1Q 6 := fun j =>
      wit1KSK (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) wit1S)
    let giant : Fin 2 → KeySwitchKey 8 wit1Q 6 := fun i =>
      wit1KSK (galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) wit1S)
    let swap : KeySwitchKey 8 wit1Q 6 :=
      wit1KSK (galoisAutomorph 15 (odd_two_mul_two_pow_sub_one 3) wit1S)
    let expK : CoeffExpansion.ExpandKey 3 3 wit1Q 6 :=
      ⟨fun r => wit1KSK (CoeffExpansion.stepAutomorph le_rfl r wit1S)⟩
    let bk : Fin 1 → RGSWCiphertext 8 wit1Q 6 := fun i =>
      rgswEncrypt 10 wit1S (if (![true] : Fin 1 → Bool) i then 1 else 0)
        (fun _ => 1) (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8)) (fun _ => (1 : Negacyclic ℤ 8))
    let ksk : LWEKeySwitchKey 8 1 wit1Q 6 :=
      ⟨fun j r => ⟨fun _ => 1, (fun _ => (1 : ZMod wit1Q)) ⬝ᵥ binarySecret wit1Q ![true] +
        (2 ^ (r.val * 10) : ZMod wit1Q) * wit1S.coeffs j + (1 : ℤ)⟩⟩
    let m0 := centerLiftPoly ((batchEquiv (by decide : 1 ≤ 3) 3 hprim).symm wit1U)
    let ct : Ciphertext 8 wit1Q :=
      ⟨1, 1 * wit1S + castPoly ((BFV.delta wit1Q 17 : ℤ) • m0 + (1 : Negacyclic ℤ 8))⟩
    let s2cS := bfvCenterDiag (by decide : 1 ≤ 3) 3 hprim 2 2
      (fun r => bfvSlotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r)
    let s2cC := bfvCenterDiag (by decide : 1 ≤ 3) 3 hprim 2 2
      (fun r => bfvSlotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r.rev)
    let c2sS := bfvCenterDiag (by decide : 1 ≤ 3) 3 hprim 2 2
      (fun r => bfvCoeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r)
    let c2sC := bfvCenterDiag (by decide : 1 ≤ 3) 3 hprim 2 2
      (fun r => bfvCoeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r.rev)
    galoisAutomorph 5 odd_five wit1S ≠ wit1S ∧
    (∀ row col, batchEquiv (by decide : 1 ≤ 3) 3 hprim (BFV.decrypt 17 wit1S
      (bfvEvalLUT 10 10 10 10 baby giant swap s2cS s2cC bk ksk wit1LUT expK c2sS c2sC ct))
        row col = wit1G row col) := by
  intro hprim baby giant swap expK bk ksk m0 ct s2cS s2cC c2sS c2sC
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hne : galoisAutomorph 5 odd_five wit1S ≠ wit1S := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod wit1Q) 8 => p.coeffs ⟨5, by decide⟩) h
    have : (1 : ZMod wit1Q) = 0 := by
      simpa [wit1S, galoisAutomorph_X, negacyclicX] using h1
    exact absurd this (by decide)
  have hodd : Odd wit1Q := ⟨17 * 2 ^ 49 + 8, by decide⟩
  have hksk_lwe : IsLWEKeySwitchKey 10 (binarySecret wit1Q ![true]) wit1S.coeffs ksk
      (fun _ _ => (1 : ℤ)) := fun j r => by
    simp [ksk, LWECiphertext.phase]
    ring
  have hbk : IsBootstrappingKey 10 wit1S ![true] bk (fun _ _ => (1 : Negacyclic ℤ 8))
      (fun _ _ => (1 : Negacyclic ℤ 8)) := fun i => by
      dsimp only [bk]
      simpa using isRGSW_rgswEncrypt 10 wit1S (if (![true] : Fin 1 → Bool) i then 1 else 0)
        (fun _ => 1) (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8)) (fun _ => (1 : Negacyclic ℤ 8))
  refine ⟨hne, fun row col => bfv_batchEquiv_decrypt_bfvEvalLUT (b := 10) (ℓ := 6) (n₁ := 2)
    (n₂ := 2) (b_g := 10) (ℓ_g := 6) (b_ks := 10) (ℓ_ks := 6) (b_pk := 10) (ℓ_pk := 6)
    (B_ksk := 1) (B_d := 8) (B_m := 8) (B_in := 1) (B_rgsw := 1) (B_lweks := 1) (B_exp := 1)
    (by decide) hodd 3 hprim (by decide) (by decide) (by decide) (by decide) (by decide)
    wit1S ![true] baby (fun _ _ => 1) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ => abs_one_coeffs_le) giant (fun _ _ => 1) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ => abs_one_coeffs_le) swap (fun _ => 1) (isKSK_kskEncrypt _ _ _ _ _)
    (fun _ => abs_one_coeffs_le) s2cS s2cC (fun _ _ => castPoly_bfvCenterDiag ..)
    (fun _ _ => castPoly_bfvCenterDiag ..) (fun _ _ _ => abs_bfvCenterDiag_le ..)
    (fun _ _ _ => abs_bfvCenterDiag_le ..) bk (fun _ _ => 1) (fun _ _ => 1) hbk
    (fun _ _ => abs_one_coeffs_le) (fun _ _ => abs_one_coeffs_le) ksk (fun _ _ => 1) hksk_lwe
    (fun _ _ => by decide) wit1LUT wit1_lut_negacyclic wit1MSlot wit1G (2 / 5 : ℝ)
    (fun r c => by fin_cases r <;> fin_cases c <;> decide)
    expK (fun _ => ⟨fun _ => 1, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_one_coeffs_le⟩)
    c2sS c2sC (fun _ _ => castPoly_bfvCenterDiag ..) (fun _ _ => castPoly_bfvCenterDiag ..)
    (fun _ _ _ => abs_bfvCenterDiag_le ..) (fun _ _ _ => abs_bfvCenterDiag_le ..)
    ct wit1U m0 1
    (by
      simp only [ct, Ciphertext.phase]
      ring) (castPoly_centerLiftPoly _)
    (abs_centerLiftPoly_le _) abs_one_coeffs_le wit1_htol
    (fun r c δ hδ => wit1_hflat r c δ (hδ.trans (by
      norm_num [bfvSlotsToLWENoiseBound, bsgsKsFactor, BitString.weight, wit1Q])))
    (by decide) row col⟩

-- Witness W2: `m = 1` (`d = 2, h = 1, n₁ = 1, n₂ = 1`, zero baby/giant rotations needed), `t = 5`,
-- `ζ = 2` (`2^2 ≡ -1 mod 5`), odd `q = 2 ^ 25 + 1` (`q % 5 = 3 ≠ 0`, activating the `(q % t)` wrap
-- term in `bfvSlotsToLWENoiseBound`), nonzero secret `S = X`, nonzero masks `1`, and nonzero error
-- `1`, exercising both `bfvSlotsToLWE_phase_and_noise_le` and
-- `bfv_batchEquiv_decrypt_lweToBFVSlots`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let s : Negacyclic (ZMod q) 2 := negacyclicX
    let ksk (s' : Negacyclic (ZMod q) 2) : KeySwitchKey 2 q 4 :=
      kskEncrypt 10 s s' (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 2))
    let swap := ksk (galoisAutomorph 3 (odd_two_mul_two_pow_sub_one 1) s)
    let baby : Fin 1 → KeySwitchKey 2 q 4 := fun j =>
      ksk (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)
    let giant : Fin 1 → KeySwitchKey 2 q 4 := fun i =>
      ksk (galoisAutomorph (5 ^ (i.val * 1)) (Odd.pow odd_five) s)
    let expK : CoeffExpansion.ExpandKey 1 1 q 4 :=
      ⟨fun r => ksk (CoeffExpansion.stepAutomorph le_rfl r s)⟩
    let u : Fin 2 → Fin 1 → ZMod 5 := ![![1], ![4]]
    let m0 := centerLiftPoly ((batchEquiv (by decide : 1 ≤ 1) 2 hprim).symm u)
    let ct : Ciphertext 2 q :=
      ⟨1, 1 * s + castPoly ((BFV.delta q 5 : ℤ) • m0 + (1 : Negacyclic ℤ 2))⟩
    let s2cS := bfvCenterDiag (by decide : 1 ≤ 1) 2 hprim 1 1
      (fun r => bfvSlotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r)
    let s2cC := bfvCenterDiag (by decide : 1 ≤ 1) 2 hprim 1 1
      (fun r => bfvSlotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r.rev)
    let c2sS := bfvCenterDiag (by decide : 1 ≤ 1) 2 hprim 1 1
      (fun r => bfvCoeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r)
    let c2sC := bfvCenterDiag (by decide : 1 ≤ 1) 2 hprim 1 1
      (fun r => bfvCoeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r.rev)
    let cts := bfvSlotsToLWE 10 baby giant swap s2cS s2cC ct
    q % 5 ≠ 0 ∧
    (∀ row col, batchEquiv (by decide : 1 ≤ 1) 2 hprim (BFV.decrypt 5 s
      (lweToBFVSlots 10 10 expK baby giant swap c2sS c2sC cts)) row col =
      u row col) := by
  intro q hprim s ksk swap baby giant expK u m0 ct s2cS s2cC c2sS c2sC cts
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero q := ⟨by decide⟩
  have hodd : Odd q := ⟨2 ^ 24, by decide⟩
  have hmid := bfvSlotsToLWE_phase_and_noise_le (b := 10) (ℓ := 4) (n₁ := 1) (n₂ := 1)
    (B_ksk := 1) (B_d := 2) (B_m := 2) (B_in := 1) (by decide) 2 hprim (by decide) (by decide)
    s baby (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
    giant (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
    swap (fun _ => 1) (isKSK_kskEncrypt _ _ _ _ _) (fun _ => abs_one_coeffs_le)
    s2cS s2cC (fun _ _ => castPoly_bfvCenterDiag ..) (fun _ _ => castPoly_bfvCenterDiag ..)
    (fun _ _ _ => abs_bfvCenterDiag_le ..) (fun _ _ _ => abs_bfvCenterDiag_le ..)
    ct u m0 1 (by
      simp only [ct, Ciphertext.phase]
      ring) (castPoly_centerLiftPoly _)
    (abs_centerLiftPoly_le _) abs_one_coeffs_le
  choose e_r he_ph he_bd using hmid
  refine ⟨by decide, fun row col => ?_⟩
  simpa only [← slotIndexEquiv_apply (by decide : 1 ≤ 1) (row, col),
    Equiv.symm_apply_apply] using
    bfv_batchEquiv_decrypt_lweToBFVSlots (b_pk := 10) (ℓ_pk := 4)
      (B_pk := 1) (b := 10) (ℓ := 4) (n₁ := 1) (n₂ := 1) (B_ksk := 1) (B_d := 2)
      (B_in := bfvSlotsToLWENoiseBound 1 5 q 10 4 1 1 1 2 2 1)
      (by decide) hodd 2 hprim (by decide) (by decide) (by decide) s expK
      (fun _ => ⟨fun _ => 1, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_one_coeffs_le⟩)
      baby (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
      giant (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
      swap (fun _ => 1) (isKSK_kskEncrypt _ _ _ _ _) (fun _ => abs_one_coeffs_le)
      c2sS c2sC (fun _ _ => castPoly_bfvCenterDiag ..) (fun _ _ => castPoly_bfvCenterDiag ..)
      (fun _ _ _ => abs_bfvCenterDiag_le ..) (fun _ _ _ => abs_bfvCenterDiag_le ..)
      cts (fun r => u ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).1
        ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).2) e_r he_ph he_bd (by decide) row col

end Cslib.Crypto.RLWE.BFVSchemeSwitch
