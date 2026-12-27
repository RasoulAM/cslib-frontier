/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Tactic.Ring

/-!
# Exact Packed BFV and BGV Encrypted Matrix Multiplication

Formalizes the Jiang–Kim–Lauter–Song packed square matrix multiplication algorithm
([JiangKimLauterSong2018]) over the `2 × (2 ^ m / 2)` CRT slot layout of
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean` for both BFV ([FanVercauteren2012])
and BGV ([BrakerskiGentryVaikuntanathan2014]), multiplying **two** independent `r × r` matrix pairs
simultaneously in the two hypercube rows of one ciphertext pair `(ctA, ctB)` at multiplicative depth
`1`, reusing the polymorphic diagonal algebra of
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean` directly over `ZMod t` (background:
[GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Computable sparse diagonal linear transforms** (`slotSparseDiagPt`, `slotSparseDiagLinear`,
   `slotSparseDiagNoise`, `slotSparseDiagLinear_phase_and_noise_le`): encodes each diagonal `δ ∈ S`
   via `centerLiftPoly` (bounded by `t / 2`), iterates over `Fin (2 ^ m / 2)` via `Fin.foldl`
   skipping `δ ∉ S` and skipping key switching at `δ = 0` via `RLWE.rotStep`, and proves a unified
   `(c, η)`-scaled phase and worst-case `ℓ_∞` noise bound guarding `0 < q`, `q ≤ 2 ^ (ℓ * b)`, and
   rotation keys on `∃ δ ∈ S, δ.val ≠ 0` and input phase/noise hypotheses on `S.Nonempty`.
2. **Depth-1 packed BGV and BFV matrix multiplication** (`slotMatMulBGV`, `slotMatMulBFV`,
   `slotMatMulBGVNoise`, `slotMatMulBFVNoise`, `bgv_batchEquiv_decrypt_slotMatMul`,
   `bfv_batchEquiv_decrypt_slotMatMul`): precomputes the `σ` and `τ` transforms once, evaluates the
   `r` `(φ_k, ψ_k)` shifts and depth-1 relinearized products (`RLWE.mulRelin` for BGV, `BFV.mul`
   for BFV), materializes every intermediate ciphertext, and recovers `(A row * B row) i j` in both
   rows `row : Fin 2` simultaneously whenever `r * r = 2 ^ m / 2`.

## Scope

All results are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
`Negacyclic (ZMod q) (2 ^ m)`, with zero `noncomputable` definitions, no sampling laws, no security
reductions, and no runtime claims. Matrices are fully packed into all `2 ^ m / 2` column slots per
row (`1 ≤ m`, `hr : r * r = 2 ^ m / 2`, forcing odd `m` and power-of-two `r ≥ 1`, with zero
padding); prime plaintext moduli `t` with a primitive `2 * 2 ^ m`-th root `ζ : ZMod t` are assumed.
Both `slotMatMulBGV` and `slotMatMulBFV` require rotation keys only on active nonzero offsets
`δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)` with `δ.val ≠ 0` (so zero rotation keys are read at
`m = 1, r = 1`); `slotSparseDiagLinear_phase_and_noise_le` also guards its input phase and noise
hypotheses on `S.Nonempty`. Both decryption theorems omit `[NeZero q]` and derive `0 < q` from
`hdec`. For BFV, both linear-transform stages keep the scaled integer message polynomial unreduced
and convert to `BFV.plainLift` once before `BFV.mul` (incurring remainder wrap penalty vanishing
when `t ∣ q`). Unlike `CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean` (approximate
complex slots at depth `3` with rescaling), results here are exact over `ZMod t` at multiplicative
depth `1`; for the `k = 0` shift, `phiDiags r 0` and `psiDiags r 0` include the identity offset
`δ = 0` directly without key switching. Baby-step / giant-step optimization inside each sparse
stage and rectangular/padded packing are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagPt`: centered-lifted diagonal plaintext polynomial
  replicating `M j (j + δ)` across both hypercube rows.
* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagLinear`: materialized sparse diagonal homomorphic
  linear transform built on `RLWE.rotStep`.
* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagNoise`: worst-case `ℓ_∞` noise bound for
  `slotSparseDiagLinear` (zero key-switching contribution when `S ⊆ {0}`).
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBFV`: depth-1 packed BGV and BFV square matrix
  multiplication over both hypercube rows.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBGVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotMatMulBFVNoise`: closed-form worst-case `ℓ_∞` noise bounds
  for `slotMatMulBGV` and `slotMatMulBFV`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotSparseDiagLinear_phase_and_noise_le`: unified `(c, η)`-scaled
  phase identity and `ℓ_∞` noise bound for `slotSparseDiagLinear`, guarded on nonzero active
  offsets.
* `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotMatMul`: exact packed BGV matrix
  multiplication decryption across both rows `row : Fin 2` simultaneously.
* `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotMatMul`: exact packed BFV matrix
  multiplication decryption across both rows `row : Fin 2` simultaneously.

## References

Background references only.

* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014, pp. 57–81.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-! ### 1. Computable Sparse Diagonal Linear Transforms over `ZMod t` -/

/-- Centered-lifted plaintext polynomial encoding diagonal `δ` of a matrix `M` over `ZMod t`
identically across both hypercube rows (coefficients bounded in magnitude by `t / 2`). -/
@[expose] def slotSparseDiagPt {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)) (δ : Fin (2 ^ m / 2)) :
    Negacyclic ℤ (2 ^ m) :=
  materializePoly (centerLiftPoly ((batchEquiv hm ζ hprim).symm fun _ j => M j (j + δ)))

/-- Computable sparse diagonal homomorphic linear transform over `S : Finset (Fin (2 ^ m / 2))`,
materializing every diagonal polynomial and intermediate accumulator and skipping key switching at
`δ = 0` via `RLWE.rotStep`. -/
@[expose] def slotSparseDiagLinear {m q ℓ : ℕ} (b : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  Fin.foldl (2 ^ m / 2)
    (fun acc δ =>
      if δ ∈ S then
        let pt := materializePoly (castPoly (q := q) (diagPt δ))
        materializeCiphertext (acc + (rotStep b ℓ δ.val (rotKeys δ) ct).mulConst pt)
      else acc)
    0

/-- Worst-case `ℓ_∞` noise bound for `slotSparseDiagLinear`:
`S.card * 2 ^ m * B_d * B_in + (S.filter (·.val ≠ 0)).card * 2 ^ m * B_d * η * ks`. -/
@[expose] def slotSparseDiagNoise (m b ℓ B_ksk B_d η : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (B_in : ℕ) : ℕ :=
  S.card * 2 ^ m * B_d * B_in +
    (S.filter fun δ => δ.val ≠ 0).card * 2 ^ m * B_d * η * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)

private theorem coprime_five_pow (k m : ℕ) : Nat.Coprime (5 ^ k) (2 ^ m) :=
  (Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m

private theorem abs_slotSparseDiagPt_le {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)) (δ : Fin (2 ^ m / 2))
    (i : Fin (2 ^ m)) : |(slotSparseDiagPt hm ζ hprim M δ).coeffs i| ≤ (t / 2 : ℕ) := by
  simp only [slotSparseDiagPt, materializePoly_eq]
  exact abs_centerLiftPoly_le _ i

private theorem slotSparseDiagNoise_insert_lt {m b ℓ B_ksk B_d η B_in : ℕ}
    (S : Finset (Fin (2 ^ m / 2))) (k : ℕ) (hk : k < 2 ^ m / 2) (hδ : (⟨k, hk⟩ : Fin _) ∈ S) :
    slotSparseDiagNoise m b ℓ B_ksk B_d η (S.filter fun x => x.val < k + 1) B_in =
      slotSparseDiagNoise m b ℓ B_ksk B_d η (S.filter fun x => x.val < k) B_in +
        2 ^ m * B_d * (B_in + η * (if k = 0 then 0 else ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) := by
  have hc1 : (S.filter fun x => x.val < k + 1).card = (S.filter fun x => x.val < k).card + 1 := by
    rw [Fin.card_filter_val_lt_succ hk S, ite_eq_left hδ]
  have hcomm (j : ℕ) : (S.filter fun x => x.val < j).filter (fun x => x.val ≠ 0) =
      (S.filter fun x => x.val ≠ 0).filter fun x => x.val < j := by
    ext x
    simp [and_right_comm]
  have hc2 : ((S.filter fun x => x.val < k + 1).filter fun x => x.val ≠ 0).card =
      ((S.filter fun x => x.val < k).filter fun x => x.val ≠ 0).card +
        (if k = 0 then 0 else 1) := by
    rw [hcomm (k + 1), hcomm k, Fin.card_filter_val_lt_succ hk]
    by_cases h0 : k = 0
    · simp [h0]
    · simp [h0, hδ]
  simp only [slotSparseDiagNoise, hc1, hc2]
  split_ifs <;> ring

private theorem phase_foldl_sparseDiag {m q ℓ B_ksk B_d η B_in : ℕ} (b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (hq_pos : (∃ δ ∈ S, δ.val ≠ 0) → 0 < q)
    (hq_decomp : (∃ δ ∈ S, δ.val ≠ 0) → q ≤ 2 ^ (ℓ * b)) (c : ℤ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ δ ∈ S, δ.val ≠ 0 → ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
        (fun j => (η : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ δ ∈ S, ∀ i, |(diagPt δ).coeffs i| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (M v : Negacyclic ℤ (2 ^ m))
    (hph : S.Nonempty → ct.phase s = castPoly (c • M + v))
    (hv : S.Nonempty → ∀ i, |v.coeffs i| ≤ B_in)
    (k : ℕ) (hk : k ≤ 2 ^ m / 2) :
    let T : Finset (Fin (2 ^ m / 2)) := S.filter fun δ => δ.val < k
    ∃ e_v e_k : Negacyclic ℤ (2 ^ m),
      (Fin.foldl k (fun acc (j : Fin k) =>
        let δ : Fin (2 ^ m / 2) := ⟨j.val, j.isLt.trans_le hk⟩
        if δ ∈ S then
          let pt := materializePoly (castPoly (q := q) (diagPt δ))
          materializeCiphertext (acc + (rotStep b ℓ δ.val (rotKeys δ) ct).mulConst pt)
        else acc) 0).phase s =
          castPoly (c • (∑ δ ∈ T, diagPt δ * galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) M) +
            (e_v + (η : ℤ) • e_k)) ∧
      (v = 0 → e_v = 0) ∧
      ∀ i, |(e_v + (η : ℤ) • e_k).coeffs i| ≤ slotSparseDiagNoise m b ℓ B_ksk B_d η T B_in := by
  induction k with
  | zero =>
    refine ⟨0, 0, by simp, fun _ => rfl, fun _ => by simp [slotSparseDiagNoise]⟩
  | succ k ih =>
    obtain ⟨e_vp, e_kp, hph_prev, hzero_prev, hbd_prev⟩ := ih (Nat.le_of_succ_le hk)
    let δ : Fin (2 ^ m / 2) := ⟨k, hk⟩
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hδ : δ ∈ S
    · obtain ⟨e_ks, hrot_ph, hrot_bd⟩ := rotStep_phase_and_noise_le (m := m) (q := q) (b := b)
        (ℓ := ℓ) (η := η) (B_ksk := B_ksk) δ.val (fun hne => hq_pos ⟨δ, hδ, hne⟩)
        (fun hne => hq_decomp ⟨δ, hδ, hne⟩) s (rotKeys δ) ct (c • M + v) (hph ⟨δ, hδ⟩)
        (hrot δ hδ)
      refine ⟨e_vp + diagPt δ * galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) v,
        e_kp + diagPt δ * e_ks, ?_, fun hv0 => by simp [hzero_prev hv0, hv0], fun i => ?_⟩
      · have hf (j : ℕ) : (S.filter fun x => x.val < j) =
            Finset.univ.filter fun x => x.val < j ∧ x ∈ S :=
          Finset.ext fun _ => by simp [and_comm]
        rw [ite_eq_left hδ, materializeCiphertext_eq, materializePoly_eq, Ciphertext.phase_add,
          Ciphertext.phase_mulConst, hph_prev, hrot_ph, hf (k + 1), hf k,
          Fin.sum_filter_val_lt_succ hk (· ∈ S), ite_eq_left hδ, ← map_mul, ← map_add]
        apply congrArg castPoly
        rw [map_add (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)),
          map_zsmul (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)),
          smul_add, smul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm]
        abel
      · have hbd_e r : |(galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) v +
            (η : ℤ) • e_ks).coeffs r| ≤
            ((B_in + η * (if k = 0 then 0 else ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
          rw [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
            smul_eq_mul, Nat.cast_add, Nat.cast_mul]
          refine (abs_add_le _ _).trans (add_le_add
            (abs_galoisAutomorph_le (Odd.pow odd_five) (coprime_five_pow k m) (hv ⟨δ, hδ⟩) r) ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hrot_bd r) (Nat.cast_nonneg η)
        have ht := abs_negacyclicMul_le (hdiag δ hδ) hbd_e i
        rw [← Negacyclic.coeffs_mul] at ht
        have heq_e : e_vp + diagPt δ * galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) v +
            (η : ℤ) • (e_kp + diagPt δ * e_ks) = (e_vp + (η : ℤ) • e_kp) +
              diagPt δ * (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) v + (η : ℤ) • e_ks) := by
          rw [smul_add, mul_add, mul_smul_comm]
          abel
        rw [heq_e, slotSparseDiagNoise_insert_lt S k hk hδ, Nat.cast_add,
          Negacyclic.coeffs_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (hbd_prev i) ht)
    · have hfeq : S.filter (fun x => x.val < k + 1) = S.filter (fun x => x.val < k) :=
        Finset.ext fun x => by
          simp only [Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_right fun e =>
              hδ ((show x = δ from Fin.ext e) ▸ hx)⟩, fun ⟨hx, h⟩ => ⟨hx, Or.inl h⟩⟩
      refine ⟨e_vp, e_kp, ?_, hzero_prev, fun i => by simpa only [hfeq] using hbd_prev i⟩
      rw [ite_eq_right hδ, hfeq]
      exact hph_prev

/-- Unified `(c, η)`-scaled phase identity and worst-case `ℓ_∞` noise bound for
`slotSparseDiagLinear`: guards `hq_pos`, `hq_decomp` on `(∃ δ ∈ S, δ.val ≠ 0) →`, `hrot` on
`δ.val ≠ 0 →`, and `hph`, `hv` on `S.Nonempty →` (so `S = ∅` and `S = {0}` need zero rotation
keys and permit `q = 0`). -/
theorem slotSparseDiagLinear_phase_and_noise_le {m q ℓ B_ksk B_d η B_in : ℕ} (b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (hq_pos : (∃ δ ∈ S, δ.val ≠ 0) → 0 < q)
    (hq_decomp : (∃ δ ∈ S, δ.val ≠ 0) → q ≤ 2 ^ (ℓ * b)) (c : ℤ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ δ ∈ S, δ.val ≠ 0 → ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
        (fun j => (η : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ δ ∈ S, ∀ i, |(diagPt δ).coeffs i| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (M v : Negacyclic ℤ (2 ^ m))
    (hph : S.Nonempty → ct.phase s = castPoly (c • M + v))
    (hv : S.Nonempty → ∀ i, |v.coeffs i| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (slotSparseDiagLinear b S rotKeys diagPt ct).phase s =
        castPoly (c • (∑ δ ∈ S, diagPt δ * galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) M) +
          e_out) ∧
      ∀ i, |e_out.coeffs i| ≤ slotSparseDiagNoise m b ℓ B_ksk B_d η S B_in := by
  have hS : S.filter (fun δ => δ.val < 2 ^ m / 2) = S :=
    Finset.filter_true_of_mem fun δ _ => δ.isLt
  obtain ⟨e_v, e_k, h1, _, h2⟩ := phase_foldl_sparseDiag b S hq_pos hq_decomp c s
    rotKeys hrot diagPt hdiag ct M v hph hv (2 ^ m / 2) le_rfl
  exact ⟨e_v + (η : ℤ) • e_k, by simpa only [slotSparseDiagLinear, hS] using h1,
    by simpa only [hS] using h2⟩

private theorem batchEquiv_sparseDiagPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin (2 ^ m / 2)))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (hzero : ∀ j δ, δ ∉ S → M j (j + δ) = 0) (p : Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) :
    batchEquiv hm ζ hprim
        (∑ δ ∈ S, castPoly (q := t) (slotSparseDiagPt hm ζ hprim M δ) *
          galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) p) row =
      M.mulVec (batchEquiv hm ζ hprim p row) := by
  funext j
  have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt j.pos⟩
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, slotSparseDiagPt,
    materializePoly_eq, castPoly_centerLiftPoly, RingEquiv.apply_symm_apply,
    batchEquiv_galois_five_pow]
  have hrot (δ : Fin (2 ^ m / 2)) : rotCol δ.val j = j + δ :=
    Fin.ext (by simp [rotCol_val, Fin.val_add])
  simp_rw [hrot]
  rw [Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => by rw [hzero j δ hδ, zero_mul]]
  exact Fintype.sum_equiv (Equiv.addLeft j)
    (fun δ => M j (j + δ) * batchEquiv hm ζ hprim p row (j + δ))
    (fun i => M j i * batchEquiv hm ζ hprim p row i) fun _ => rfl

/-! ### 2. Depth-1 Packed BGV and BFV Matrix Multiplication -/

/-- Depth-1 packed BGV matrix multiplication multiplying two independent `r × r` matrix pairs
stored in the two rows of `ctA` and `ctB` (`r * r = 2 ^ m / 2`). -/
@[expose] def slotMatMulBGV {m t q ℓ : ℕ} [Fact t.Prime] {r : ℕ} (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (ctA ctB : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let ctA₀ := slotSparseDiagLinear b (castDiags hr (sigmaDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r))) ctA
  let ctB₀ := slotSparseDiagLinear b (castDiags hr (tauDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matTau r))) ctB
  Fin.foldl r
    (fun acc k =>
      let ctAk := slotSparseDiagLinear b (castDiags hr (phiDiags r k)) rotKeys
        (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k))) ctA₀
      let ctBk := slotSparseDiagLinear b (castDiags hr (psiDiags r k)) rotKeys
        (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k))) ctB₀
      materializeCiphertext (acc + mulRelin b ℓ rlk ctAk ctBk))
    0

/-- Depth-1 packed BFV matrix multiplication multiplying two independent `r × r` matrix pairs
stored in the two rows of `ctA` and `ctB` (`r * r = 2 ^ m / 2`). -/
@[expose] def slotMatMulBFV {m t q ℓ : ℕ} [Fact t.Prime] {r : ℕ} (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (ctA ctB : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let ctA₀ := slotSparseDiagLinear b (castDiags hr (sigmaDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r))) ctA
  let ctB₀ := slotSparseDiagLinear b (castDiags hr (tauDiags r)) rotKeys
    (slotSparseDiagPt hm ζ hprim (castMat hr (matTau r))) ctB
  Fin.foldl r
    (fun acc k =>
      let ctAk := slotSparseDiagLinear b (castDiags hr (phiDiags r k)) rotKeys
        (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k))) ctA₀
      let ctBk := slotSparseDiagLinear b (castDiags hr (psiDiags r k)) rotKeys
        (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k))) ctB₀
      materializeCiphertext (acc + BFV.mul t b ℓ rlk ctAk ctBk))
    0

/-- Closed-form worst-case `ℓ_∞` noise bound for `slotMatMulBGV` (zero rotation-key noise at
`r = 1`). -/
@[expose] def slotMatMulBGVNoise (m r t b ℓ B_ksk B_in : ℕ) : ℕ :=
  let d := 2 ^ m
  let B_d := t / 2
  let ks := ℓ * d * (2 ^ b - 1) * B_ksk
  let bA0 := (2 * r - 1) * d * B_d * B_in + (2 * r - 2) * d * B_d * t * ks
  let bB0 := r * d * B_d * B_in + (r - 1) * d * B_d * t * ks
  let bA1 := min r 2 * d * B_d * bA0 + (if r ≤ 1 then 0 else 2) * d * B_d * t * ks
  let bB1 := d * B_d * bB0 + (if r ≤ 1 then 0 else 1) * d * B_d * t * ks
  r * (d * bA1 * bB1 + t * ks)

/-- Closed-form worst-case `ℓ_∞` noise bound for `slotMatMulBFV` (zero rotation-key noise at
`r = 1`; remainder wrap terms vanish when `t ∣ q`). -/
@[expose] def slotMatMulBFVNoise (m r t q b ℓ B_ksk B_s B_in : ℕ) : ℕ :=
  let d := 2 ^ m
  let B_d := t / 2
  let ks := ℓ * d * (2 ^ b - 1) * B_ksk
  let mA1 := min r 2 * d * B_d * ((2 * r - 1) * d * B_d * (t - 1))
  let mB1 := d * B_d * (r * d * B_d * (t - 1))
  let fA0 := (2 * r - 1) * d * B_d * B_in + (2 * r - 2) * d * B_d * ks
  let fB0 := r * d * B_d * B_in + (r - 1) * d * B_d * ks
  let fA1 := min r 2 * d * B_d * fA0 + (if r ≤ 1 then 0 else 2) * d * B_d * ks +
    (q % t) * ((mA1 + t - 1) / t)
  let fB1 := d * B_d * fB0 + (if r ≤ 1 then 0 else 1) * d * B_d * ks +
    (q % t) * ((mB1 + t - 1) / t)
  r * BFV.mulNoise d t q b ℓ B_ksk B_s fA1 fB1

private theorem card_castDiags_nz {r m : ℕ} (hr : r * r = 2 ^ m / 2)
    (S : Finset (Fin (r * r))) :
    ((castDiags hr S).filter fun δ => δ.val ≠ 0).card = (S.filter fun δ => δ.val ≠ 0).card := by
  unfold castDiags
  rw [Finset.filter_map, Finset.card_map]
  rfl

private theorem card_sigmaDiags_nz_le (r : ℕ) :
    ((sigmaDiags r).filter fun δ => δ.val ≠ 0).card ≤ 2 * r - 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [sigmaDiags]
  · have hz : (⟨0, Nat.mul_pos hr hr⟩ : Fin (r * r)) ∈ sigmaDiags r :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩)
    have hf : ((sigmaDiags r).filter fun δ => δ.val ≠ 0) =
        (sigmaDiags r).erase ⟨0, Nat.mul_pos hr hr⟩ := by
      ext x
      simp [Fin.ext_iff, and_comm]
    rw [hf, Finset.card_erase_of_mem hz, card_sigmaDiags]
    omega

private theorem card_tauDiags_nz_le (r : ℕ) :
    ((tauDiags r).filter fun δ => δ.val ≠ 0).card ≤ r - 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [tauDiags]
  · have hz : (⟨0, Nat.mul_pos hr hr⟩ : Fin (r * r)) ∈ tauDiags r :=
      Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, Fin.ext (Nat.zero_mul r)⟩
    have hf : ((tauDiags r).filter fun δ => δ.val ≠ 0) =
        (tauDiags r).erase ⟨0, Nat.mul_pos hr hr⟩ := by
      ext x
      simp [Fin.ext_iff, and_comm]
    rw [hf, Finset.card_erase_of_mem hz, card_tauDiags]

private theorem card_phiDiags_nz_le (r : ℕ) (k : Fin r) :
    ((phiDiags r k).filter fun δ => δ.val ≠ 0).card ≤ if r ≤ 1 then 0 else 2 := by
  by_cases hr : r ≤ 1
  · have hk0 : k.val = 0 := by omega
    rw [ite_eq_left hr]
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
    intro x hx
    simp only [phiDiags, hk0, ↓reduceIte, Finset.mem_singleton] at hx
    simp [hx]
  · rw [ite_eq_right hr]
    exact (Finset.card_filter_le _ _).trans ((card_phiDiags_le r k).trans (min_le_right r 2))

private theorem card_psiDiags_nz_le (r : ℕ) (k : Fin r) :
    ((psiDiags r k).filter fun δ => δ.val ≠ 0).card ≤ if r ≤ 1 then 0 else 1 := by
  by_cases hr : r ≤ 1
  · have hk0 : k.val = 0 := by omega
    rw [ite_eq_left hr]
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
    intro x hx
    simp only [psiDiags, Finset.mem_singleton] at hx
    simp [hx, hk0]
  · rw [ite_eq_right hr]
    exact (Finset.card_filter_le _ _).trans (card_psiDiags r k).le

private theorem slotSparseDiagNoise_phi_sigma_le {m r b ℓ B_ksk B_d η B_in : ℕ}
    (hr : r * r = 2 ^ m / 2) (k : Fin r) :
    slotSparseDiagNoise m b ℓ B_ksk B_d η (castDiags hr (phiDiags r k))
        (slotSparseDiagNoise m b ℓ B_ksk B_d η (castDiags hr (sigmaDiags r)) B_in) ≤
      min r 2 * 2 ^ m * B_d *
          ((2 * r - 1) * 2 ^ m * B_d * B_in +
            (2 * r - 2) * 2 ^ m * B_d * η * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (if r ≤ 1 then 0 else 2) * 2 ^ m * B_d * η * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) := by
  simp only [slotSparseDiagNoise, card_castDiags_nz]
  have h1 : (castDiags hr (phiDiags r k)).card ≤ min r 2 := by
    simpa [castDiags] using card_phiDiags_le r k
  have h2 := card_phiDiags_nz_le r k
  have h3 : (castDiags hr (sigmaDiags r)).card = 2 * r - 1 := by
    simp [castDiags, card_sigmaDiags]
  have h4 := card_sigmaDiags_nz_le r
  rw [h3]
  gcongr

private theorem slotSparseDiagNoise_psi_tau_le {m r b ℓ B_ksk B_d η B_in : ℕ}
    (hr : r * r = 2 ^ m / 2) (k : Fin r) :
    slotSparseDiagNoise m b ℓ B_ksk B_d η (castDiags hr (psiDiags r k))
        (slotSparseDiagNoise m b ℓ B_ksk B_d η (castDiags hr (tauDiags r)) B_in) ≤
      2 ^ m * B_d *
          (r * 2 ^ m * B_d * B_in +
            (r - 1) * 2 ^ m * B_d * η * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (if r ≤ 1 then 0 else 1) * 2 ^ m * B_d * η * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) := by
  simp only [slotSparseDiagNoise, card_castDiags_nz]
  have h1 : (castDiags hr (psiDiags r k)).card = 1 := by simp [castDiags, card_psiDiags]
  have h2 := card_psiDiags_nz_le r k
  have h3 : (castDiags hr (tauDiags r)).card = r := by simp [castDiags, card_tauDiags]
  have h4 := card_tauDiags_nz_le r
  rw [h1, one_mul, h3]
  gcongr

private theorem castMat_diag_eq_zero {R : Type*} [Zero R] {r m : ℕ} (hr : r * r = 2 ^ m / 2)
    (M : Matrix (Fin (r * r)) (Fin (r * r)) R) (S : Finset (Fin (r * r)))
    (hzero : ∀ idx δ, δ ∉ S → M idx (idx + δ) = 0)
    (j δ : Fin (2 ^ m / 2)) (hδ : δ ∉ castDiags hr S) :
    castMat hr M j (j + δ) = 0 := by
  let e := finCongr hr
  have hadd : e.symm (j + δ) = e.symm j + e.symm δ := Fin.ext (by simp [e, Fin.val_add, hr])
  have hnot : e.symm δ ∉ S := fun hm =>
    hδ (Finset.mem_map.mpr ⟨e.symm δ, hm, e.apply_symm_apply δ⟩)
  change M (e.symm j) (e.symm (j + δ)) = 0
  rw [hadd]
  exact hzero (e.symm j) (e.symm δ) hnot

private theorem batchEquiv_castMat_stage {m t r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (S : Finset (Fin (r * r))) (M : Matrix (Fin (r * r)) (Fin (r * r)) (ZMod t))
    (hzero : ∀ idx δ, δ ∉ S → M idx (idx + δ) = 0) (P : Negacyclic ℤ (2 ^ m)) (row : Fin 2) :
    batchEquiv hm ζ hprim
        (castPoly (q := t) (∑ δ ∈ castDiags hr S,
          slotSparseDiagPt hm ζ hprim (castMat hr M) δ *
            galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P)) row =
      (castMat hr M).mulVec (batchEquiv hm ζ hprim (castPoly (q := t) P) row) := by
  have h := batchEquiv_sparseDiagPoly hm ζ hprim (castDiags hr S) (castMat hr M)
    (castMat_diag_eq_zero hr M S hzero) (castPoly (q := t) P) row
  simpa only [map_sum, map_mul, mapPoly_galoisAutomorph] using h

private theorem matToVec_mul_eq_sum {m t r : ℕ} (hr : r * r = 2 ^ m / 2)
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t)) (row : Fin 2) :
    (∑ k : Fin r, fun j : Fin (2 ^ m / 2) =>
      (castMat hr (matPhi r k)).mulVec
        ((castMat hr (matSigma r)).mulVec (matToVec (A row) ∘ (finCongr hr).symm)) j *
      (castMat hr (matPsi r k)).mulVec
        ((castMat hr (matTau r)).mulVec (matToVec (B row) ∘ (finCongr hr).symm)) j) =
      matToVec (A row * B row) ∘ (finCongr hr).symm := by
  have hmul (M : Matrix (Fin (r * r)) (Fin (r * r)) (ZMod t)) (v : Fin (r * r) → ZMod t) :
      (castMat hr M).mulVec (v ∘ (finCongr hr).symm) = M.mulVec v ∘ (finCongr hr).symm := by
    funext j
    simp only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
      Function.comp_apply]
    exact Fintype.sum_equiv (finCongr hr).symm _ _ fun _ => rfl
  simp_rw [hmul]
  funext j
  simpa only [Finset.sum_apply, Function.comp_apply] using
    congrFun (diagMatMul_eq_mul (A row) (B row)) ((finCongr hr).symm j)

private theorem bfv_to_plainLift {d t q B_M B_v : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (M v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • M + v))
    (hM : ∀ i, |M.coeffs i| ≤ B_M) (hv : ∀ i, |v.coeffs i| ≤ B_v) :
    ∃ v', BFV.PhaseRel t s ct (BFV.plainLift (castPoly (q := t) M)) v' ∧
      ∀ i, |v'.coeffs i| ≤ (B_v + (q % t) * ((B_M + t - 1) / t) : ℕ) := by
  let m : Negacyclic (ZMod t) d := castPoly (q := t) M
  obtain ⟨w, hw⟩ := exists_quot_of_castPoly_eq t M (BFV.plainLift m)
    (by simp [m, BFV.castPoly_plainLift])
  refine ⟨v - ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
  · rw [BFV.PhaseRel, hph]
    change castPoly ((BFV.delta q t : ℤ) • M + v) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + (v - ((q % t : ℕ) : ℤ) • w))
    rw [hw, smul_add, add_assoc, map_add, map_add, BFV.castPoly_delta_mul_t w,
      ← map_neg, ← map_add, ← map_add]
    exact congrArg castPoly (by abel)
  · have htw : t * (w.coeffs i).natAbs ≤ B_M + t - 1 := by
      have h1 := abs_sub (M.coeffs i) ((BFV.plainLift m).coeffs i)
      rw [← quot_coeff_eq hw i, abs_mul, abs_of_pos (Int.natCast_pos.mpr (NeZero.pos t))] at h1
      have h2 := h1.trans (add_le_add (hM i) (BFV.abs_plainLift_le m i))
      have ht1 := NeZero.pos t
      zify [ht1]
      omega
    have hw_bd : |w.coeffs i| ≤ (((B_M + t - 1) / t : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos t)).mpr (by rw [mul_comm]; exact htw)
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_mul]
    exact (abs_sub _ _).trans (add_le_add (hv i) (by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hw_bd (Nat.cast_nonneg _)))

private theorem abs_slotSparseDiagSum_le {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin (2 ^ m / 2)))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (P : Negacyclic ℤ (2 ^ m)) {B_P : ℕ} (hP : ∀ i, |P.coeffs i| ≤ B_P) (i : Fin (2 ^ m)) :
    |(∑ δ ∈ S, slotSparseDiagPt hm ζ hprim M δ *
      galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P).coeffs i| ≤
      (S.card * 2 ^ m * (t / 2) * B_P : ℕ) :=
  (Negacyclic.abs_sum_coeffs_le S _ i fun δ _ => by
    simpa only [← Negacyclic.coeffs_mul, Nat.cast_mul] using
      abs_negacyclicMul_le (abs_slotSparseDiagPt_le hm ζ hprim M δ)
        (abs_galoisAutomorph_le (Odd.pow odd_five) (coprime_five_pow δ.val m) hP) i).trans_eq
    (by simp [Nat.cast_mul, mul_assoc])

private theorem slotSparseDiag_sub {m t q ℓ B_ksk η B_in : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (S U : Finset (Fin (2 ^ m / 2))) (hsub : S ⊆ U) (c : ℤ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hpos : 0 < q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hrot : ∀ δ ∈ U, δ.val ≠ 0 → ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
        (fun j => (η : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (ct : Ciphertext (2 ^ m) q) (P v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (c • P + v)) (hv : ∀ i, |v.coeffs i| ≤ B_in) :
    ∃ e : Negacyclic ℤ (2 ^ m),
      (slotSparseDiagLinear b S rotKeys (slotSparseDiagPt hm ζ hprim M) ct).phase s =
        castPoly (c • (∑ δ ∈ S, slotSparseDiagPt hm ζ hprim M δ *
          galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P) + e) ∧
      ∀ i, |e.coeffs i| ≤ slotSparseDiagNoise m b ℓ B_ksk (t / 2) η S B_in :=
  slotSparseDiagLinear_phase_and_noise_le b S (fun _ => hpos) (fun _ => hq_decomp) c s rotKeys
    (fun δ hδ hne => hrot δ (hsub hδ) hne) (slotSparseDiagPt hm ζ hprim M)
    (fun δ _ i => abs_slotSparseDiagPt_le hm ζ hprim M δ i) ct P v (fun _ => hph) (fun _ => hv)

private theorem slotSparseDiag_sub_bgv {m t q ℓ B_ksk B_in : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (S U : Finset (Fin (2 ^ m / 2))) (hsub : S ⊆ U)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hpos : 0 < q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hrot : ∀ δ ∈ U, δ.val ≠ 0 → ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
        (fun j => (t : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (ct : Ciphertext (2 ^ m) q) (P : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly P) (hP : ∀ i, |P.coeffs i| ≤ B_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (slotSparseDiagLinear b S rotKeys (slotSparseDiagPt hm ζ hprim M) ct).phase s =
        castPoly v_out ∧
      castPoly (q := t) v_out = castPoly (q := t) (∑ δ ∈ S, slotSparseDiagPt hm ζ hprim M δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P) ∧
      ∀ i, |v_out.coeffs i| ≤ slotSparseDiagNoise m b ℓ B_ksk (t / 2) t S B_in := by
  have hS : S.filter (fun δ => δ.val < 2 ^ m / 2) = S :=
    Finset.filter_true_of_mem fun δ _ => δ.isLt
  obtain ⟨e_v, e_k, h1, hz, hb⟩ := phase_foldl_sparseDiag (B_in := 0) b S
    (fun _ => hpos) (fun _ => hq_decomp) 1 s rotKeys (fun δ hδ hne => hrot δ (hsub hδ) hne)
    (slotSparseDiagPt hm ζ hprim M) (fun δ _ i => abs_slotSparseDiagPt_le hm ζ hprim M δ i)
    ct P 0 (fun _ => by simpa using hph) (fun _ _ => by simp) (2 ^ m / 2) le_rfl
  rw [hz rfl, zero_add, one_smul] at h1
  rw [hz rfl, zero_add] at hb
  simp only [hS] at h1 hb
  refine ⟨(∑ δ ∈ S, slotSparseDiagPt hm ζ hprim M δ *
    galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P) + (t : ℤ) • e_k, h1, ?_, fun i => ?_⟩
  · rw [map_add, castPoly_smul_self, add_zero]
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add
      (abs_slotSparseDiagSum_le hm ζ hprim S M P hP i) (hb i)).trans_eq ?_)
    simp only [slotSparseDiagNoise, mul_zero, zero_add, Nat.cast_add]

private theorem phase_foldl_materialize_add {d q r : ℕ} (s : Negacyclic (ZMod q) d)
    (f : Fin r → Ciphertext d q) :
    (Fin.foldl r (fun acc k => materializeCiphertext (acc + f k)) 0).phase s =
      ∑ k : Fin r, (f k).phase s := by
  have haux : ∀ n (hn : n ≤ r),
      (Fin.foldl n (fun acc (k : Fin n) =>
        materializeCiphertext (acc + f ⟨k.val, k.isLt.trans_le hn⟩)) 0).phase s =
        ∑ k : Fin n, (f ⟨k.val, k.isLt.trans_le hn⟩).phase s := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ_last, materializeCiphertext_eq, Ciphertext.phase_add]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.sum_univ_castSucc]
      rw [ih (Nat.le_of_succ_le hn)]
  exact haux r le_rfl

private theorem batchEquiv_phi_psi_mul {m t : ℕ} [Fact t.Prime] {r : ℕ} (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t)) (k : Fin r)
    (vA vB vA₀ vB₀ : Negacyclic ℤ (2 ^ m))
    (hmA : batchEquiv hm ζ hprim (castPoly (q := t) vA) =
      fun row => matToVec (A row) ∘ (finCongr hr).symm)
    (hmB : batchEquiv hm ζ hprim (castPoly (q := t) vB) =
      fun row => matToVec (B row) ∘ (finCongr hr).symm)
    (hmA₀ : castPoly (q := t) vA₀ = castPoly (q := t) (∑ δ ∈ castDiags hr (sigmaDiags r),
      slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r)) δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) vA))
    (hmB₀ : castPoly (q := t) vB₀ = castPoly (q := t) (∑ δ ∈ castDiags hr (tauDiags r),
      slotSparseDiagPt hm ζ hprim (castMat hr (matTau r)) δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) vB))
    (row : Fin 2) :
    batchEquiv hm ζ hprim
        (castPoly (q := t) (∑ δ ∈ castDiags hr (phiDiags r k),
          slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k)) δ *
            galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) vA₀) *
         castPoly (q := t) (∑ δ ∈ castDiags hr (psiDiags r k),
          slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k)) δ *
            galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) vB₀)) row =
      fun j =>
        (castMat hr (matPhi r k)).mulVec
          ((castMat hr (matSigma r)).mulVec (matToVec (A row) ∘ (finCongr hr).symm)) j *
        (castMat hr (matPsi r k)).mulVec
          ((castMat hr (matTau r)).mulVec (matToVec (B row) ∘ (finCongr hr).symm)) j := by
  rw [map_mul, Pi.mul_apply,
    batchEquiv_castMat_stage hm hr ζ hprim _ _ (matPhi_diag_eq_zero k) vA₀ row, hmA₀,
    batchEquiv_castMat_stage hm hr ζ hprim _ _ matSigma_diag_eq_zero vA row, hmA,
    batchEquiv_castMat_stage hm hr ζ hprim _ _ (matPsi_diag_eq_zero k) vB₀ row, hmB₀,
    batchEquiv_castMat_stage hm hr ζ hprim _ _ matTau_diag_eq_zero vB row, hmB]
  rfl

private theorem bfv_sparseDiag_phaseRel {m t q ℓ B_ksk B_in K₀ K F : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (S₀ S U : Finset (Fin (2 ^ m / 2))) (hsub : S ⊆ U)
    (s : Negacyclic ℤ (2 ^ m)) (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hpos : 0 < q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hrot : ∀ δ ∈ U, δ.val ≠ 0 → ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s))
        (rotKeys δ) (fun j => ((1 : ℕ) : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (M₀ M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (ct : Ciphertext (2 ^ m) q) (m₀ : Negacyclic (ZMod t) (2 ^ m)) (e₀ : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) = castPoly ((BFV.delta q t : ℤ) •
      (∑ δ ∈ S₀, slotSparseDiagPt hm ζ hprim M₀ δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (BFV.plainLift m₀)) + e₀))
    (hb₀ : ∀ i, |e₀.coeffs i| ≤ slotSparseDiagNoise m b ℓ B_ksk (t / 2) 1 S₀ B_in)
    (hc₀ : S₀.card = K₀) (hcard : S.card ≤ K)
    (hF : slotSparseDiagNoise m b ℓ B_ksk (t / 2) 1 S
      (slotSparseDiagNoise m b ℓ B_ksk (t / 2) 1 S₀ B_in) ≤ F) :
    let P := ∑ δ ∈ S₀, slotSparseDiagPt hm ζ hprim M₀ δ *
      galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (BFV.plainLift m₀)
    let P' := ∑ δ ∈ S, slotSparseDiagPt hm ζ hprim M δ *
      galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) P
    ∃ v', BFV.PhaseRel t (castPoly s)
        (slotSparseDiagLinear b S rotKeys (slotSparseDiagPt hm ζ hprim M) ct)
        (BFV.plainLift (castPoly (q := t) P')) v' ∧
      ∀ i, |v'.coeffs i| ≤
        (F + (q % t) * ((K * 2 ^ m * (t / 2) * (K₀ * 2 ^ m * (t / 2) * (t - 1)) + t - 1) / t) :
          ℕ) := by
  have hP : ∀ i, |(∑ δ ∈ S₀, slotSparseDiagPt hm ζ hprim M₀ δ *
      galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (BFV.plainLift m₀)).coeffs i| ≤
      (K₀ * 2 ^ m * (t / 2) * (t - 1) : ℕ) := fun i =>
    (abs_slotSparseDiagSum_le hm ζ hprim S₀ M₀ _ (BFV.abs_plainLift_le m₀) i).trans_eq
      (by simp only [hc₀, Nat.cast_mul])
  obtain ⟨e, he, hb⟩ := slotSparseDiag_sub hm ζ hprim b S U hsub (BFV.delta q t : ℤ) (castPoly s)
    rotKeys hpos hq_decomp hrot M ct _ e₀ hph hb₀
  exact bfv_to_plainLift (castPoly s) _ _ e he
    (fun i => (abs_slotSparseDiagSum_le hm ζ hprim S M _ hP i).trans (by
      have h1 := Nat.mul_le_mul_right (2 ^ m * (t / 2) * (K₀ * 2 ^ m * (t / 2) * (t - 1))) hcard
      have h2 : S.card * 2 ^ m * (t / 2) * (K₀ * 2 ^ m * (t / 2) * (t - 1)) ≤
          K * 2 ^ m * (t / 2) * (K₀ * 2 ^ m * (t / 2) * (t - 1)) := by
        simpa only [mul_assoc] using h1
      exact_mod_cast h2))
    (fun i => (hb i).trans (by exact_mod_cast hF))

/-- **Exact packed BGV matrix multiplication**: multiplies two `r × r` matrix pairs `(A 0, B 0)` and
`(A 1, B 1)` simultaneously in the two rows of `batchEquiv` at multiplicative depth `1` (deriving
`0 < q` from `hdec` and requiring rotation keys only for nonzero offsets in
`castDiags hr (sigmaDiags r ∪ tauDiags r)`). -/
theorem bgv_batchEquiv_decrypt_slotMatMul {m t q ℓ B_ksk B_in : ℕ} [Fact t.Prime] {r : ℕ}
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
      ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
          (fun j => (t : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ctA ctB : Ciphertext (2 ^ m) q) (vA vB : Negacyclic ℤ (2 ^ m))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hphA : ctA.phase s = castPoly vA) (hphB : ctB.phase s = castPoly vB)
    (hmA : batchEquiv hm ζ hprim (castPoly (q := t) vA) =
      fun row => matToVec (A row) ∘ (finCongr hr).symm)
    (hmB : batchEquiv hm ζ hprim (castPoly (q := t) vB) =
      fun row => matToVec (B row) ∘ (finCongr hr).symm)
    (hvA : ∀ i, |vA.coeffs i| ≤ B_in) (hvB : ∀ i, |vB.coeffs i| ≤ B_in)
    (hdec : 2 * slotMatMulBGVNoise m r t b ℓ B_ksk B_in < q) :
    batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotMatMulBGV hm hr ζ hprim b rotKeys rlk ctA ctB)) =
      fun row => matToVec (A row * B row) ∘ (finCongr hr).symm := by
  have hpos : 0 < q := Nat.zero_lt_of_lt hdec
  have : NeZero q := ⟨hpos.ne'⟩
  obtain ⟨vA₀, hA₀, hmA₀, hbA₀⟩ := slotSparseDiag_sub_bgv hm ζ hprim b _ _
    (Finset.map_subset_map.mpr Finset.subset_union_left) s rotKeys hpos hq_decomp hrot _ ctA vA
    hphA hvA
  obtain ⟨vB₀, hB₀, hmB₀, hbB₀⟩ := slotSparseDiag_sub_bgv hm ζ hprim b _ _
    (Finset.map_subset_map.mpr Finset.subset_union_right) s rotKeys hpos hq_decomp hrot _ ctB vB
    hphB hvB
  have hterm (k : Fin r) : ∃ vk : Negacyclic ℤ (2 ^ m),
      (mulRelin b ℓ rlk
        (slotSparseDiagLinear b (castDiags hr (phiDiags r k)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k)))
          (slotSparseDiagLinear b (castDiags hr (sigmaDiags r)) rotKeys
            (slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r))) ctA))
        (slotSparseDiagLinear b (castDiags hr (psiDiags r k)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k)))
          (slotSparseDiagLinear b (castDiags hr (tauDiags r)) rotKeys
            (slotSparseDiagPt hm ζ hprim (castMat hr (matTau r))) ctB))).phase s = castPoly vk ∧
      (∀ row, batchEquiv hm ζ hprim (castPoly (q := t) vk) row = fun j =>
        (castMat hr (matPhi r k)).mulVec
          ((castMat hr (matSigma r)).mulVec (matToVec (A row) ∘ (finCongr hr).symm)) j *
        (castMat hr (matPsi r k)).mulVec
          ((castMat hr (matTau r)).mulVec (matToVec (B row) ∘ (finCongr hr).symm)) j) ∧
      ∀ i, |vk.coeffs i| ≤ (2 ^ m *
        (min r 2 * 2 ^ m * (t / 2) * ((2 * r - 1) * 2 ^ m * (t / 2) * B_in +
          (2 * r - 2) * 2 ^ m * (t / 2) * t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
          (if r ≤ 1 then 0 else 2) * 2 ^ m * (t / 2) * t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) *
        (2 ^ m * (t / 2) * (r * 2 ^ m * (t / 2) * B_in +
          (r - 1) * 2 ^ m * (t / 2) * t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
          (if r ≤ 1 then 0 else 1) * 2 ^ m * (t / 2) * t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) := by
    obtain ⟨vAk, hAk, hmAk, hbAk⟩ := slotSparseDiag_sub_bgv hm ζ hprim b _ _
      (Finset.map_subset_map.mpr ((phiDiags_subset_sigmaDiags r k).trans Finset.subset_union_left))
      s rotKeys hpos hq_decomp hrot (castMat hr (matPhi r k)) _ vA₀ hA₀ hbA₀
    obtain ⟨vBk, hBk, hmBk, hbBk⟩ := slotSparseDiag_sub_bgv hm ζ hprim b _ _
      (Finset.map_subset_map.mpr ((psiDiags_subset_tauDiags r k).trans Finset.subset_union_right))
      s rotKeys hpos hq_decomp hrot (castMat hr (matPsi r k)) _ vB₀ hB₀ hbB₀
    obtain ⟨hph, hmod, hbd⟩ := BGV.mul_phase_and_noise_le (d := 2 ^ m) (t := t) (q := q)
      b ℓ B_ksk _ _ hq_decomp s rlk e_rlk hrlk he_rlk _ _ vAk vBk _ _ hAk hBk rfl rfl hbAk hbBk
    exact ⟨_, hph, fun row => by
      rw [hmod, hmAk, hmBk]
      exact batchEquiv_phi_psi_mul hm hr ζ hprim A B k vA vB vA₀ vB₀ hmA hmB hmA₀ hmB₀ row,
      fun i => (hbd i).trans (by exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (slotSparseDiagNoise_phi_sigma_le hr k))
        (slotSparseDiagNoise_psi_tau_le hr k)) _).trans_eq (by simp only [mul_assoc]))⟩
  choose vk hvk_ph hvk_m hvk_bd using hterm
  rw [BGV.decrypt_correct s _ (∑ k : Fin r, vk k) 0 (by
    rw [smul_zero, add_zero, slotMatMulBGV, phase_foldl_materialize_add, map_sum]
    exact Finset.sum_congr rfl fun k _ => hvk_ph k) fun i => by
    have hb : |(∑ k : Fin r, vk k).coeffs i| ≤ (slotMatMulBGVNoise m r t b ℓ B_ksk B_in : ℕ) :=
      (Negacyclic.abs_sum_coeffs_le Finset.univ vk i fun k _ => hvk_bd k i).trans_eq
        (by simp [slotMatMulBGVNoise, Nat.cast_mul])
    simpa only [smul_zero, add_zero] using (mul_le_mul_of_nonneg_left hb
      (by decide : (0 : ℤ) ≤ 2)).trans_lt (by exact_mod_cast hdec)]
  funext row
  simp only [map_sum, Finset.sum_apply, hvk_m]
  exact matToVec_mul_eq_sum hr A B row

private theorem bfv_slotMatMul_term {m t q ℓ B_ksk B_s B_in : ℕ} [Fact t.Prime] {r : ℕ}
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (hpos : 0 < q) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i, |s.coeffs i| ≤ B_s)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrot' : ∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
      ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s))
          (rotKeys δ) (fun j => ((1 : ℕ) : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ctA₀ ctB₀ : Ciphertext (2 ^ m) q) (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (eA₀ eB₀ : Negacyclic ℤ (2 ^ m))
    (hA₀ : ctA₀.phase (castPoly s) = castPoly ((BFV.delta q t : ℤ) •
      (∑ δ ∈ castDiags hr (sigmaDiags r), slotSparseDiagPt hm ζ hprim (castMat hr (matSigma r)) δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
          (BFV.plainLift ((batchEquiv hm ζ hprim).symm
            fun row => matToVec (A row) ∘ (finCongr hr).symm))) + eA₀))
    (hB₀ : ctB₀.phase (castPoly s) = castPoly ((BFV.delta q t : ℤ) •
      (∑ δ ∈ castDiags hr (tauDiags r), slotSparseDiagPt hm ζ hprim (castMat hr (matTau r)) δ *
        galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
          (BFV.plainLift ((batchEquiv hm ζ hprim).symm
            fun row => matToVec (B row) ∘ (finCongr hr).symm))) + eB₀))
    (hbA₀ : ∀ i, |eA₀.coeffs i| ≤
      slotSparseDiagNoise m b ℓ B_ksk (t / 2) 1 (castDiags hr (sigmaDiags r)) B_in)
    (hbB₀ : ∀ i, |eB₀.coeffs i| ≤
      slotSparseDiagNoise m b ℓ B_ksk (t / 2) 1 (castDiags hr (tauDiags r)) B_in)
    (k : Fin r) :
    ∃ (mk : Negacyclic (ZMod t) (2 ^ m)) (vk : Negacyclic ℤ (2 ^ m)),
      BFV.PhaseRel t (castPoly s) (BFV.mul t b ℓ rlk
        (slotSparseDiagLinear b (castDiags hr (phiDiags r k)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPhi r k))) ctA₀)
        (slotSparseDiagLinear b (castDiags hr (psiDiags r k)) rotKeys
          (slotSparseDiagPt hm ζ hprim (castMat hr (matPsi r k))) ctB₀))
        (BFV.plainLift mk) vk ∧
      (∀ row, batchEquiv hm ζ hprim mk row = fun j =>
        (castMat hr (matPhi r k)).mulVec
          ((castMat hr (matSigma r)).mulVec (matToVec (A row) ∘ (finCongr hr).symm)) j *
        (castMat hr (matPsi r k)).mulVec
          ((castMat hr (matTau r)).mulVec (matToVec (B row) ∘ (finCongr hr).symm)) j) ∧
      ∀ i, |vk.coeffs i| ≤ BFV.mulNoise (2 ^ m) t q b ℓ B_ksk B_s
        (min r 2 * 2 ^ m * (t / 2) *
            ((2 * r - 1) * 2 ^ m * (t / 2) * B_in +
              (2 * r - 2) * 2 ^ m * (t / 2) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
          (if r ≤ 1 then 0 else 2) * 2 ^ m * (t / 2) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
          (q % t) * ((min r 2 * 2 ^ m * (t / 2) *
            ((2 * r - 1) * 2 ^ m * (t / 2) * (t - 1)) + t - 1) / t))
        (2 ^ m * (t / 2) *
            (r * 2 ^ m * (t / 2) * B_in +
              (r - 1) * 2 ^ m * (t / 2) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
          (if r ≤ 1 then 0 else 1) * 2 ^ m * (t / 2) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
          (q % t) * ((2 ^ m * (t / 2) * (r * 2 ^ m * (t / 2) * (t - 1)) + t - 1) / t)) := by
  have : NeZero q := ⟨hpos.ne'⟩
  have hA1 := bfv_sparseDiag_phaseRel (K₀ := 2 * r - 1) (K := min r 2) hm ζ hprim b
    (castDiags hr (sigmaDiags r)) (castDiags hr (phiDiags r k)) _
    (Finset.map_subset_map.mpr ((phiDiags_subset_sigmaDiags r k).trans Finset.subset_union_left))
    s rotKeys hpos hq_decomp hrot' (castMat hr (matSigma r)) (castMat hr (matPhi r k)) ctA₀ _ eA₀
    hA₀ hbA₀ (by simp [castDiags, card_sigmaDiags])
    (by simpa only [castDiags, Finset.card_map] using card_phiDiags_le r k)
    (by simpa only [mul_one] using slotSparseDiagNoise_phi_sigma_le hr k)
  have hB1 := bfv_sparseDiag_phaseRel (K₀ := r) (K := 1) hm ζ hprim b
    (castDiags hr (tauDiags r)) (castDiags hr (psiDiags r k)) _
    (Finset.map_subset_map.mpr ((psiDiags_subset_tauDiags r k).trans Finset.subset_union_right))
    s rotKeys hpos hq_decomp hrot' (castMat hr (matTau r)) (castMat hr (matPsi r k)) ctB₀ _ eB₀
    hB₀ hbB₀ (by simp [castDiags, card_tauDiags])
    (by simp [castDiags, card_psiDiags])
    (by simpa only [mul_one] using slotSparseDiagNoise_psi_tau_le hr k)
  obtain ⟨vk, hvk_ph, hvk_bd⟩ := BFV.mul_phaseRel_le b ℓ B_ksk B_s _ _ hq_decomp s hs rlk e_rlk
    hrlk he_rlk hA1 hB1
  exact ⟨_, vk, hvk_ph, fun row => batchEquiv_phi_psi_mul hm hr ζ hprim A B k _ _ _ _
    (by simp only [BFV.castPoly_plainLift, RingEquiv.apply_symm_apply])
    (by simp only [BFV.castPoly_plainLift, RingEquiv.apply_symm_apply]) rfl rfl row,
    fun i => by simpa only [mul_one, one_mul] using hvk_bd i⟩

/-- **Exact packed BFV matrix multiplication**: multiplies two `r × r` matrix pairs `(A 0, B 0)` and
`(A 1, B 1)` simultaneously in the two rows of `batchEquiv` at multiplicative depth `1` (deriving
`0 < q` from `hdec` and requiring rotation keys only for nonzero offsets in
`castDiags hr (sigmaDiags r ∪ tauDiags r)`). -/
theorem bfv_batchEquiv_decrypt_slotMatMul {m t q ℓ B_ksk B_s B_in : ℕ} [Fact t.Prime] {r : ℕ}
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i, |s.coeffs i| ≤ B_s)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
      ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s))
          (rotKeys δ) e_δ ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ctA ctB : Ciphertext (2 ^ m) q) (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (vA vB : Negacyclic ℤ (2 ^ m))
    (hphA : ctA.phase (castPoly s) =
      castPoly ((BFV.delta q t : ℤ) •
        BFV.plainLift ((batchEquiv hm ζ hprim).symm
          fun row => matToVec (A row) ∘ (finCongr hr).symm) + vA))
    (hphB : ctB.phase (castPoly s) =
      castPoly ((BFV.delta q t : ℤ) •
        BFV.plainLift ((batchEquiv hm ζ hprim).symm
          fun row => matToVec (B row) ∘ (finCongr hr).symm) + vB))
    (hvA : ∀ i, |vA.coeffs i| ≤ B_in) (hvB : ∀ i, |vB.coeffs i| ≤ B_in)
    (hdec : 2 * (t * slotMatMulBFVNoise m r t q b ℓ B_ksk B_s B_in +
      (q % t) * (r * (t - 1))) < q) :
    batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotMatMulBFV hm hr ζ hprim b rotKeys rlk ctA ctB)) =
      fun row => matToVec (A row * B row) ∘ (finCongr hr).symm := by
  have hpos : 0 < q := Nat.zero_lt_of_lt hdec
  have : NeZero q := ⟨hpos.ne'⟩
  have hrot' : ∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
      ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s))
          (rotKeys δ) (fun j => ((1 : ℕ) : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ B_ksk := by
    simpa using hrot
  obtain ⟨eA₀, hA₀, hbA₀⟩ := slotSparseDiag_sub hm ζ hprim b (castDiags hr (sigmaDiags r)) _
    (Finset.map_subset_map.mpr Finset.subset_union_left) (BFV.delta q t : ℤ) (castPoly s) rotKeys
    hpos hq_decomp hrot' (castMat hr (matSigma r)) ctA _ vA hphA hvA
  obtain ⟨eB₀, hB₀, hbB₀⟩ := slotSparseDiag_sub hm ζ hprim b (castDiags hr (tauDiags r)) _
    (Finset.map_subset_map.mpr Finset.subset_union_right) (BFV.delta q t : ℤ) (castPoly s) rotKeys
    hpos hq_decomp hrot' (castMat hr (matTau r)) ctB _ vB hphB hvB
  choose mk vk hvk_ph hvk_m hvk_bd using fun k =>
    bfv_slotMatMul_term hm hr ζ hprim b hpos hq_decomp s hs rotKeys hrot' rlk e_rlk hrlk he_rlk
      _ _ A B eA₀ eB₀ hA₀ hB₀ hbA₀ hbB₀ k
  rw [BFV.decrypt_scaled (B_m := r * (t - 1))
    (B_v := slotMatMulBFVNoise m r t q b ℓ B_ksk B_s B_in) (B_e := 0) (castPoly s) _
    (∑ k : Fin r, BFV.plainLift (mk k)) (∑ k : Fin r, vk k) 0 (by
      rw [add_zero, slotMatMulBFV, phase_foldl_materialize_add,
        Finset.sum_congr rfl fun k _ => hvk_ph k, ← map_sum, Finset.sum_add_distrib,
        Finset.smul_sum])
    (fun i => (Negacyclic.abs_sum_coeffs_le Finset.univ _ i fun k _ =>
      BFV.abs_plainLift_le (mk k) i).trans_eq (by simp [Nat.cast_mul]))
    (fun i => (Negacyclic.abs_sum_coeffs_le Finset.univ vk i fun k _ => hvk_bd k i).trans_eq
      (by simp [slotMatMulBFVNoise, Nat.cast_mul]))
    (fun _ => by simp) (by simpa only [add_zero] using hdec)]
  funext row
  simp only [map_sum, BFV.castPoly_plainLift, Finset.sum_apply, hvk_m]
  exact matToVec_mul_eq_sum hr A B row

/-! ### 3. Non-Vacuous Active and Boundary Witnesses -/

-- Witness W1a: `m = 3, r = 2, t = 17, q = 17 * 2 ^ 55, b = 1, ℓ = 60` (`r * r = 4 = 2 ^ 3 / 2`,
-- `ζ = 3`, non-Galois-fixed secret `s = X`, nonzero masks `1`, nonzero `e_in`/`e_ksk`, two
-- distinct non-commuting `2 × 2` matrix pairs), exercising `bgv_batchEquiv_decrypt_slotMatMul`.
private example :
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 17 * 2 ^ 55
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let s : Negacyclic ℤ (2 ^ 3) := negacyclicX
    let sQ : Negacyclic (ZMod q) (2 ^ 3) := castPoly s
    let e1 : Fin 60 → Negacyclic ℤ (2 ^ 3) := fun _ => Negacyclic.ofCoeffs fun _ => 1
    let a1 : Fin 60 → Negacyclic (ZMod q) (2 ^ 3) := fun _ => 1
    let rotBGV : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) q 60 := fun δ =>
      kskEncrypt 1 sQ (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) sQ) a1
        (fun j => (17 : ℤ) • e1 j)
    let rlkBGV := kskEncrypt 1 sQ (sQ ^ 2) a1 (fun j => (17 : ℤ) • e1 j)
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
      ![Matrix.of ![![1, 2], ![3, 4]], Matrix.of ![![2, 0], ![1, 3]]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
      ![Matrix.of ![![0, 1], ![1, 2]], Matrix.of ![![1, 4], ![2, 1]]]
    let mA := (batchEquiv (m := 3) (by decide) 3 hprim).symm
      fun row => matToVec (A row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let mB := (batchEquiv (m := 3) (by decide) 3 hprim).symm
      fun row => matToVec (B row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let v1 : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun _ => 1
    galoisAutomorph 5 odd_five s ≠ s ∧
    A 0 * B 0 ≠ B 0 * A 0 ∧
    batchEquiv (m := 3) (by decide) 3 hprim
      (BGV.decrypt 17 sQ
        (slotMatMulBGV (r := 2) (by decide) rfl 3 hprim 1 rotBGV rlkBGV
          (BGV.encrypt 17 sQ 1 v1 mA) (BGV.encrypt 17 sQ 1 v1 mB))) =
      (fun row => matToVec (A row * B row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm) := by
  dsimp only
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
  have he1 : ∀ (j : Fin 60) (i : Fin (2 ^ 3)),
      |(Negacyclic.ofCoeffs (R := ℤ) (n := 2 ^ 3) fun _ => 1).coeffs i| ≤ (1 : ℕ) := by simp
  have hnonfix : galoisAutomorph 5 odd_five (negacyclicX (R := ℤ) (d := 2 ^ 3)) ≠ negacyclicX := by
    intro h
    have h1 := congrArg (fun p => p.coeffs ⟨1, by decide⟩) h
    have hc : (galoisAutomorph 5 odd_five (negacyclicX (R := ℤ) (d := 2 ^ 3))).coeffs
        ⟨1, by decide⟩ = 0 := by decide
    have hx : (negacyclicX (R := ℤ) (d := 2 ^ 3)).coeffs ⟨1, by decide⟩ = 1 := by decide
    omega
  have hnoncomm : (Matrix.of ![![(1 : ZMod 17), 2], ![3, 4]] : Matrix (Fin 2) (Fin 2) (ZMod 17)) *
      Matrix.of ![![0, 1], ![1, 2]] ≠
      Matrix.of ![![0, 1], ![1, 2]] * Matrix.of ![![1, 2], ![3, 4]] := by
    intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00
    exact absurd h00 (by decide)
  refine ⟨hnonfix, hnoncomm, ?_⟩
  let v1 : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun _ => 1
  have hv1_bd : ∀ i : Fin (2 ^ 3), |((17 : ℤ) • v1).coeffs i| ≤ 17 := fun i => by
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    simp [v1]
  have hcast17 : castPoly (q := 17) ((17 : ℤ) • v1) = 0 := castPoly_smul_self v1
  let mA := (batchEquiv (m := 3) (by decide) 3 hprim).symm
    fun row => matToVec ((![Matrix.of ![![(1 : ZMod 17), 2], ![3, 4]],
      Matrix.of ![![2, 0], ![1, 3]]] : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17)) row) ∘
        (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
  let mB := (batchEquiv (m := 3) (by decide) 3 hprim).symm
    fun row => matToVec ((![Matrix.of ![![(0 : ZMod 17), 1], ![1, 2]],
      Matrix.of ![![1, 4], ![2, 1]]] : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17)) row) ∘
        (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
  refine bgv_batchEquiv_decrypt_slotMatMul (B_ksk := 1) (B_in := 25)
    (by decide) rfl 3 hprim 1 (by norm_num) _ _ (fun δ _ _ => ⟨_, isKSK_kskEncrypt 1 _ _ _ _, he1⟩)
    _ _ (isKSK_kskEncrypt 1 _ _ _ _) he1 _ _ (centerLiftPoly mA + (17 : ℤ) • v1)
    (centerLiftPoly mB + (17 : ℤ) • v1) _ _ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num [slotMatMulBGVNoise])
  · exact BGV.phase_encrypt 17 _ 1 v1 mA
  · exact BGV.phase_encrypt 17 _ 1 v1 mB
  · rw [map_add, castPoly_centerLiftPoly, hcast17, add_zero]
    exact (batchEquiv (m := 3) (by decide) 3 hprim).apply_symm_apply _
  · rw [map_add, castPoly_centerLiftPoly, hcast17, add_zero]
    exact (batchEquiv (m := 3) (by decide) 3 hprim).apply_symm_apply _
  · exact fun i => (abs_add_le _ _).trans (by
      have h1 := abs_centerLiftPoly_le mA i
      have h2 := hv1_bd i
      omega)
  · exact fun i => (abs_add_le _ _).trans (by
      have h1 := abs_centerLiftPoly_le mB i
      have h2 := hv1_bd i
      omega)

-- Witness W1b: active `m = 3, r = 2, t = 17, q = 2 ^ 60, b = 1, ℓ = 60` parameters (nonzero masks
-- `1` and `q % t = 16 ≠ 0` exercising the BFV remainder term) for
-- `bfv_batchEquiv_decrypt_slotMatMul`.
private example :
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 60
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let s : Negacyclic ℤ (2 ^ 3) := negacyclicX
    let sQ : Negacyclic (ZMod q) (2 ^ 3) := castPoly s
    let e1 : Fin 60 → Negacyclic ℤ (2 ^ 3) := fun _ => Negacyclic.ofCoeffs fun _ => 1
    let a1 : Fin 60 → Negacyclic (ZMod q) (2 ^ 3) := fun _ => 1
    let rotBFV : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) q 60 := fun δ =>
      kskEncrypt 1 sQ (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) sQ) a1 e1
    let rlkBFV := kskEncrypt 1 sQ (sQ ^ 2) a1 e1
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
      ![Matrix.of ![![1, 2], ![3, 4]], Matrix.of ![![2, 0], ![1, 3]]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
      ![Matrix.of ![![0, 1], ![1, 2]], Matrix.of ![![1, 4], ![2, 1]]]
    let mA := (batchEquiv (m := 3) (by decide) 3 hprim).symm
      fun row => matToVec (A row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let mB := (batchEquiv (m := 3) (by decide) 3 hprim).symm
      fun row => matToVec (B row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let v1 : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun _ => 1
    batchEquiv (m := 3) (by decide) 3 hprim
      (BFV.decrypt 17 sQ
        (slotMatMulBFV (r := 2) (by decide) rfl 3 hprim 1 rotBFV rlkBFV
          (BFV.encrypt 17 sQ 1 v1 mA) (BFV.encrypt 17 sQ 1 v1 mB))) =
      (fun row => matToVec (A row * B row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let v1 : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun _ => 1
  have he1 : ∀ (j : Fin 60) (i : Fin (2 ^ 3)), |v1.coeffs i| ≤ (1 : ℕ) := by simp [v1]
  have hs : ∀ i : Fin (2 ^ 3), |(negacyclicX (R := ℤ) (d := 2 ^ 3)).coeffs i| ≤ (1 : ℕ) := by
    intro i
    simp only [negacyclicX, coeffs_negacyclicMonomial]
    split_ifs <;> norm_num
  refine bfv_batchEquiv_decrypt_slotMatMul (B_ksk := 1) (B_s := 1) (B_in := 1) (by decide) rfl 3 _
    1 (by norm_num) _ hs _ (fun δ _ _ => ⟨_, isKSK_kskEncrypt 1 _ _ _ _, he1⟩) _ _
    (isKSK_kskEncrypt 1 _ _ _ _) he1 _ _ _ _ v1 v1
    (by rw [BFV.phase_encrypt]) (by rw [BFV.phase_encrypt])
    (fun i => by simp [v1]) (fun i => by simp [v1]) ?_
  have hmod : 2 ^ 60 % 17 = 16 := by norm_num
  have hfl : ⌊BFV.tensorNoiseBound (2 ^ 3) 17 (2 ^ 60) 1
      (min 2 2 * 2 ^ 3 * (17 / 2) *
          ((2 * 2 - 1) * 2 ^ 3 * (17 / 2) * 1 +
            (2 * 2 - 2) * 2 ^ 3 * (17 / 2) * (60 * 2 ^ 3 * (2 ^ 1 - 1) * 1)) +
        (if 2 ≤ 1 then 0 else 2) * 2 ^ 3 * (17 / 2) * (60 * 2 ^ 3 * (2 ^ 1 - 1) * 1) +
        16 * ((min 2 2 * 2 ^ 3 * (17 / 2) *
          ((2 * 2 - 1) * 2 ^ 3 * (17 / 2) * (17 - 1)) + 17 - 1) / 17))
      (2 ^ 3 * (17 / 2) *
          (2 * 2 ^ 3 * (17 / 2) * 1 +
            (2 - 1) * 2 ^ 3 * (17 / 2) * (60 * 2 ^ 3 * (2 ^ 1 - 1) * 1)) +
        (if 2 ≤ 1 then 0 else 1) * 2 ^ 3 * (17 / 2) * (60 * 2 ^ 3 * (2 ^ 1 - 1) * 1) +
        16 * ((2 ^ 3 * (17 / 2) * (2 * 2 ^ 3 * (17 / 2) * (17 - 1)) + 17 - 1) / 17))⌋₊ ≤
      10 ^ 12 := by
    apply Nat.floor_le_of_le
    norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  dsimp only [slotMatMulBFVNoise, BFV.mulNoise]
  rw [hmod]
  omega

-- Witness W2: degenerate boundaries — `slotSparseDiagLinear_phase_and_noise_le` at `S = ∅` and
-- `S = {0}` with `q = 0, b = 0, ℓ = 0`, plus `m = 1, r = 1` on `bgv_batchEquiv_decrypt_slotMatMul`
-- with arbitrary invalid rotation keys (proving zero nonzero rotation keys are read at `r = 1`).
private example (rot₀ : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 0 0)
    (rot₁ : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) (5 * 2 ^ 12) 15)
    (ct₀ : Ciphertext (2 ^ 1) 0) (v₀ : Negacyclic ℤ (2 ^ 1))
    (hph₀ : ct₀.phase 0 = castPoly v₀) (hv₀ : ∀ i, |v₀.coeffs i| ≤ 1)
    (A B : Fin 2 → Matrix (Fin 1) (Fin 1) (ZMod 5)) :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let mA := (batchEquiv (m := 1) le_rfl 2 hprim).symm
      fun row => matToVec (A row) ∘ (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm
    let mB := (batchEquiv (m := 1) le_rfl 2 hprim).symm
      fun row => matToVec (B row) ∘ (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm
    let rlk := kskEncrypt 1 (0 : Negacyclic (ZMod (5 * 2 ^ 12)) (2 ^ 1)) 0
      (fun (_ : Fin 15) => 0) (fun _ => 0)
    (∃ e, (slotSparseDiagLinear 0 ∅ rot₀ (fun _ => 0) ct₀).phase 0 = castPoly e ∧
      ∀ i, |e.coeffs i| ≤ 0) ∧
    (∃ e, (slotSparseDiagLinear 0 {⟨0, by decide⟩} rot₀ (fun _ => 1) ct₀).phase 0 = castPoly e ∧
      ∀ i, |e.coeffs i| ≤ (2 ^ 1 : ℕ)) ∧
    batchEquiv (m := 1) le_rfl 2 hprim
      (BGV.decrypt 5 0
        (slotMatMulBGV (r := 1) le_rfl rfl 2 hprim 1 rot₁ rlk
          (BGV.encrypt 5 0 0 0 mA) (BGV.encrypt 5 0 0 0 mB))) =
      (fun row => matToVec (A row * B row) ∘ (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, h, hb⟩ := slotSparseDiagLinear_phase_and_noise_le (B_ksk := 0) (B_d := 0) (η := 1)
      (B_in := 1) 0 ∅ (fun ⟨_, hm, _⟩ => (Finset.notMem_empty _ hm).elim)
      (fun ⟨_, hm, _⟩ => (Finset.notMem_empty _ hm).elim) 0 0 rot₀
      (fun _ hm _ => (Finset.notMem_empty _ hm).elim) (fun _ => 0)
      (fun _ hm _ => (Finset.notMem_empty _ hm).elim) ct₀ 0 v₀
      (fun ⟨_, hm⟩ => (Finset.notMem_empty _ hm).elim)
      (fun ⟨_, hm⟩ => (Finset.notMem_empty _ hm).elim)
    exact ⟨e, by simpa using h, fun i => by simpa [slotSparseDiagNoise] using hb i⟩
  · obtain ⟨e, h, hb⟩ := slotSparseDiagLinear_phase_and_noise_le (B_ksk := 0) (B_d := 1) (η := 1)
      (B_in := 1) 0 {⟨0, by decide⟩}
      (fun ⟨_, hm, hne⟩ => (hne (congrArg Fin.val (Finset.mem_singleton.mp hm))).elim)
      (fun ⟨_, hm, hne⟩ => (hne (congrArg Fin.val (Finset.mem_singleton.mp hm))).elim) 0 0 rot₀
      (fun _ hm hne => (hne (congrArg Fin.val (Finset.mem_singleton.mp hm))).elim) (fun _ => 1)
      (fun _ _ i => Negacyclic.abs_one_coeffs_le i)
      ct₀ 0 v₀ (fun _ => by simp [hph₀]) (fun _ => hv₀)
    exact ⟨e, by simpa using h, fun i => by simpa [slotSparseDiagNoise] using hb i⟩
  · refine bgv_batchEquiv_decrypt_slotMatMul (B_ksk := 0) (B_in := 2) le_rfl rfl 2 hprim 1
      (by norm_num) 0 rot₁
      (fun δ _ hne => absurd (show δ.val = 0 by omega) hne) _ (fun _ => 0)
      (by simpa [zero_pow (by decide : 2 ≠ 0)] using isKSK_kskEncrypt 1 _ 0 _ _)
      (fun _ _ => by simp) _ _
      (centerLiftPoly ((batchEquiv (m := 1) le_rfl 2 hprim).symm
        fun row => matToVec (A row) ∘ (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm))
      (centerLiftPoly ((batchEquiv (m := 1) le_rfl 2 hprim).symm
        fun row => matToVec (B row) ∘ (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm))
      _ _
      (by simp only [BGV.encrypt, BGV.encryptMod, Ciphertext.phase, mul_zero, zero_add, sub_zero,
        smul_zero, map_zero])
      (by simp only [BGV.encrypt, BGV.encryptMod, Ciphertext.phase, mul_zero, zero_add, sub_zero,
        smul_zero, map_zero])
      (by rw [castPoly_centerLiftPoly]
          exact (batchEquiv (m := 1) le_rfl 2 hprim).apply_symm_apply _)
      (by rw [castPoly_centerLiftPoly]
          exact (batchEquiv (m := 1) le_rfl 2 hprim).apply_symm_apply _)
      (fun i => abs_centerLiftPoly_le _ i) (fun i => abs_centerLiftPoly_le _ i)
      (by norm_num [slotMatMulBGVNoise])

end Cslib.Crypto.RLWE.SlotBatching
