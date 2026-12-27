/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax
public import CslibFrontier.Init

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic Encrypted Scaled Dot-Product Self-Attention in CKKS

Composes active-nonzero sparse diagonal linear transforms (`transposeDiags`, `sigmaDiags`),
`ckksMatMul` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`), `ckksExp`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`), `ckksDropLevels`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`), and `ckksDiv`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`) into leveled homomorphic
scaled dot-product self-attention `Softmax(Q · Kᵀ / √r) · V` over fully packed `r × r` matrices
(`hr : r * r = 2 ^ m / 2`) in CKKS (background: [CheonKimKimSong2017], [JiangKimLauterSong2018],
[VaswaniShazeerParmarUszkoreitJonesGomezKaiserPolosukhin2017]):

1. **Homomorphic scaled matrix transpose (`transposePerm`, `matTranspose`, `transposeDiags`,
   `ckksMatTranspose`, `ckksMatTransposeErr`)**: folds `α = 1 / √r` directly into the encoded
   diagonals of `matTranspose r` (saving one multiplicative level) across at most `2 * r - 1`
   cyclic diagonals (`2 * r - 2` nonzero rotation keys; `0` at `r ≤ 1`).
2. **Homomorphic row-wise sum & row-wise softmax (`rowSumMat`, `rowSoftmaxApprox`,
   `exactRowSoftmax`, `ckksRowSoftmax`, `ckksRowSoftmaxErr`)**: computes all row sums
   simultaneously using `rowSumMat r` (row `ℓ₁`-norm `r`, sharing the exact diagonal support
   `sigmaDiags r` of cardinality `2 * r - 1` with `2 * r - 2` nonzero rotation keys), drops the
   numerator `r_inv + 1` levels, and divides via `ckksDiv` against `Cslib.ForMathlib.softmax`.
3. **End-to-end scaled dot-product self-attention (`exactAttention`, `ckksSelfAttention`,
   `ckksSelfAttentionErr`, `ckksSelfAttention_phase_and_error_le`,
   `decrypt_ckksSelfAttention_error_le`)**: total depth `r_exp + r_inv + 10` (1 scaled transpose +
   3 score `ckksMatMul` + `r_exp + r_inv + 3` row-wise softmax + 3 context `ckksMatMul`).

## Scope

* Matrices are fully packed into all `2 ^ m / 2` CKKS slots (`hr : r * r = 2 ^ m / 2`, so positive
  dimensions require odd `m` and power-of-two `r`; `m = 0, r = 0` is handled vacuously and
  `m = 1, r = 1` requires zero nonzero rotation keys).
* The scaled transpose and row-sum transforms skip offset `0` (multiplying by the encoded diagonal
  without calling `automorphKeySwitch` and using `Nat.powMod 5 k.val (2 * 2 ^ m)` for nonzero
  offsets), restricting rotation-key hypotheses strictly to `δ ∈ castDiags hr ... ∧ δ.val ≠ 0`.
  `ckksMatMul` stages reuse `CKKS.ckksMatMul` directly (total level count `r_exp + r_inv + 10`;
  no asymptotic runtime claim is proved).
* `ckksMatTranspose`, `ckksRowSoftmax`, and `ckksSelfAttention` are kept unexposed (matching
  `ckksExp`, `ckksDiv`, and `ckksSoftmax`), while their error bounds and plaintext specifications
  are `@[expose]`d so ordinary `module` clients can verify concrete budgets.
* All error bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds over
  `LeveledParams m`, composing homomorphic error with the analytic `softmaxApprox` bound from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Softmax.lean`. `Q`, `K`, and `V` are taken as
  three independent encrypted inputs; linear projections `X W_Q`, `X W_K`, `X W_V` from a common
  input, probabilistic tail bounds, causal masking, multi-head concatenation, rectangular packing,
  and BSGS hoisting are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.transposePerm`, `Cslib.Crypto.RLWE.CKKS.matTranspose`,
  `Cslib.Crypto.RLWE.CKKS.transposeDiags`: index map, row-selection matrix, and diagonal support
  set (`2 * r - 1` diagonals) for `r × r` matrix transpose.
* `Cslib.Crypto.RLWE.CKKS.rowSumMat`: `(r * r) × (r * r)` row-sum aggregation matrix (row
  `ℓ₁`-norm `r`, sharing diagonal support `sigmaDiags r`).
* `Cslib.Crypto.RLWE.CKKS.exactRowSoftmax`, `Cslib.Crypto.RLWE.CKKS.rowSoftmaxApprox`,
  `Cslib.Crypto.RLWE.CKKS.exactAttention`: exact and approximate row-wise softmax and scaled
  dot-product self-attention specifications.
* `Cslib.Crypto.RLWE.CKKS.ckksMatTransposeErr`, `Cslib.Crypto.RLWE.CKKS.ckksMatTranspose`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmaxErr`, `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmax`,
  `Cslib.Crypto.RLWE.CKKS.ckksSelfAttentionErr`, `Cslib.Crypto.RLWE.CKKS.ckksSelfAttention`:
  leveled CKKS operators and `@[expose]` worst-case error bounds.

## Main results

* `Cslib.Crypto.RLWE.CKKS.matTranspose_mulVec_matToVec`,
  `Cslib.Crypto.RLWE.CKKS.matTranspose_diag_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.card_transposeDiags`: transpose action, support, and cardinality.
* `Cslib.Crypto.RLWE.CKKS.rowSumMat_mulVec_matToVec`,
  `Cslib.Crypto.RLWE.CKKS.rowSumMat_row_l1_norm`,
  `Cslib.Crypto.RLWE.CKKS.rowSumMat_diag_eq_zero`: row-sum action, row `ℓ₁`-norm, and support.
* `Cslib.Crypto.RLWE.CKKS.ckksMatTranspose_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_exactAttention_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksSelfAttention_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSelfAttention_error_le`: phase, canonical-embedding,
  plaintext magnitude, and end-to-end decryption error bounds against `exactAttention`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], Proceedings of the 2018 ACM SIGSAC Conference on
  Computer and Communications Security (CCS '18), pp. 1209–1222, ACM, 2018 (IACR ePrint
  2018/1041).
* [A. Vaswani, N. Shazeer, N. Parmar, J. Uszkoreit, L. Jones, A. N. Gomez, Ł. Kaiser, and
  I. Polosukhin, *Attention Is All You
  Need*][VaswaniShazeerParmarUszkoreitJonesGomezKaiserPolosukhin2017],
  Advances in Neural Information Processing Systems 30, pp. 5998–6008, 2017 (arXiv:1706.03762;
  scaled dot-product attention, §3.2.1, Eq. (1)).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open Cslib.ForMathlib (softmax softmax_nonneg sum_softmax_eq_one softmax_sub_const)

/-! ### 1. Active-Nonzero Sparse Diagonal Rescaled Linear Transform -/

private def sparseDiagLinearNoZeroRescale {m ℓ : ℕ} (q q' b : ℕ)
    (S : Finset (Fin (2 ^ m / 2)))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q' :=
  let acc : Negacyclic (ZMod q) (2 ^ m) × Negacyclic (ZMod q) (2 ^ m) := ∑ k ∈ S,
    let t := materializeCiphertext
      ((rotStep b ℓ k.val (rotPow k) ct).mulConst (castPoly (diagPt k)))
    (t.mask, t.body)
  rescale q q' ⟨acc.1, acc.2⟩

private theorem sparseDiagRot_phase_and_error_le {m q : ℕ} [NeZero q]
    (b ℓ B_ksk : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (hq : (∃ k ∈ S, k.val ≠ 0) → q ≤ 2 ^ (ℓ * b)) {Δ₁ E_in : ℝ}
    (s : Negacyclic ℤ (2 ^ m)) (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, k.val ≠ 0 → ∃ e_rot : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly (q := q) s)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := q) s))
        (rotPow k) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase (castPoly (q := q) s) = castPoly (q := q) v)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ₁ : ℂ) * z j‖ ≤ E_in)
    (k : Fin (2 ^ m / 2)) :
    ∃ v_k : Negacyclic ℤ (2 ^ m),
      (rotStep b ℓ k.val (rotPow k) ct).phase (castPoly (q := q) s) = castPoly (q := q) v_k ∧
      (k ∈ S → ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_k j - (Δ₁ : ℂ) * z (j + k)‖ ≤
          E_in + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) *
            ((if ∃ k ∈ S, k.val ≠ 0 then B_ksk else 0 : ℕ) : ℝ)) := by
  by_cases hkS : k ∈ S
  · obtain ⟨e_k, hph_k, he_k⟩ := rotStep_phase_and_noise_le (η := 1) (B_ksk := B_ksk) k.val
      (fun _ => NeZero.pos q) (fun hne => hq ⟨k, hkS, hne⟩) (castPoly s) (rotPow k) ct v hph
      (fun hne => by
        obtain ⟨e_rot, hrot, he⟩ := hrk k hkS hne
        exact ⟨e_rot, by simpa only [Nat.cast_one, one_smul] using hrot, he⟩)
    refine ⟨galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) v + e_k,
      by simpa only [Nat.cast_one, one_smul] using hph_k, fun _ j => ?_⟩
    have hzk : embedInt (pow_ne_zero m two_ne_zero)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) v) j =
        embedInt (pow_ne_zero m two_ne_zero) v (j + k) := by
      have hm : 1 ≤ m := one_le_of_fin_half j
      simp only [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm,
        ← Fin.add_def]
    rw [map_add, Pi.add_apply, hzk, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add (hE_in (j + k)) ?_)
    have hks := norm_embedInt_ks_le (pow_ne_zero m two_ne_zero)
      (B_ksk := if ∃ k ∈ S, k.val ≠ 0 then B_ksk else 0) e_k (fun i => by
        by_cases hk0 : k.val = 0
        · have h0 : |e_k.coeffs i| ≤ 0 := by simpa [hk0] using he_k i
          exact h0.trans (Int.natCast_nonneg _)
        · have hnz : ∃ k ∈ S, k.val ≠ 0 := ⟨k, hkS, hk0⟩
          simpa [hk0, hnz] using he_k i) j
    exact hks.trans_eq (by ring)
  · exact ⟨centerLiftPoly ((rotStep b ℓ k.val (rotPow k) ct).phase (castPoly s)),
      (castPoly_centerLiftPoly _).symm, fun h => absurd h hkS⟩

private theorem sparseDiagLinearNoZero_phase_and_error_le {m q q' : ℕ}
    (b ℓ B_ksk B_s : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (hq_pos : 0 < q) (hq : (∃ k ∈ S, k.val ≠ 0) → q ≤ 2 ^ (ℓ * b))
    {Δ₁ Δ' M_z E_in ε_diag : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, k.val ≠ 0 → ∃ e_rot : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly (q := q) s)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := q) s))
        (rotPow k) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hzero : ∀ j k : Fin (2 ^ m / 2), k ∉ S → M j (j + k) = 0)
    (happrox : ∀ k ∈ S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j - (Δ₁ : ℂ) * M j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase (castPoly (q := q) s) = castPoly (q := q) v)
    (hM_z : ∀ j : Fin (2 ^ m / 2), ‖z j‖ ≤ M_z)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ₁ : ℂ) * z j‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (sparseDiagLinearNoZeroRescale q q' b S rotPow diagPt ct).phase (castPoly (q := q') s) =
        castPoly (q := q') v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (Δ' : ℂ) * M.mulVec z j‖ ≤
          sparseDiagLinearRescaleErr m q q' b ℓ (if ∃ k ∈ S, k.val ≠ 0 then B_ksk else 0)
            B_s S.card Δ₁ (∑ i : Fin (2 ^ m / 2), ‖M j i‖) M_z E_in ε_diag := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  choose v_rot hv_ph hv_E using
    sparseDiagRot_phase_and_error_le b ℓ B_ksk S hq s rotPow hrk ct v z hph hE_in
  let acc : Negacyclic (ZMod q) (2 ^ m) × Negacyclic (ZMod q) (2 ^ m) := ∑ k ∈ S,
    let t := materializeCiphertext
      ((rotStep b ℓ k.val (rotPow k) ct).mulConst (castPoly (diagPt k)))
    (t.mask, t.body)
  let ct_lin : Ciphertext (2 ^ m) q := ⟨acc.1, acc.2⟩
  have hph_lin : ct_lin.phase (castPoly (q := q) s) =
      castPoly (q := q) (∑ k ∈ S, diagPt k * v_rot k) := by
    simp only [Ciphertext.phase, ct_lin, acc, Prod.fst_sum, Prod.snd_sum, materializeCiphertext_eq,
      Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum, map_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← Ciphertext.phase, Ciphertext.phase_mulConst, hv_ph k]
  obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
    rescale_phase_error_le (q' := q') (pow_ne_zero m two_ne_zero) s ct_lin
      (∑ k ∈ S, diagPt k * v_rot k) hph_lin
  refine ⟨v', hrs_ph, fun j => ?_⟩
  have hE_lin := norm_embedInt_diagSum_sub_le S diagPt v_rot M hzero hΔ₁ happrox z hM_z
    (fun k hk j' => hv_E k hk j') j
  have hsum : ∑ l : Fin (2 ^ m), |(s.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * B_s :=
    (Finset.sum_le_sum fun l _ => (by exact_mod_cast hs l : _ ≤ (B_s : ℝ))).trans_eq (by simp)
  have htr := norm_embedInt_rescale_sub_le (q := q) (q' := q')
    (B_rs := rescaleNoiseOfBound m B_s) (∑ k ∈ S, diagPt k * v_rot k) v' e_rs (M.mulVec z)
    hrs_eq j hE_lin ((hrs_emb j).trans (by
      simp only [rescaleNoiseOfBound]
      nlinarith))
  rw [← hstep] at htr
  exact htr.trans_eq (by
    dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr]
    ring)

/-! ### 2. Homomorphic Scaled `r × r` Matrix Transpose -/

/-- Matrix transpose index map on `Fin (r * r)`: sends row-major `(i, j)` to `(j, i)`. -/
@[expose] def transposePerm (r : ℕ) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.2, p.1)

/-- Row-selection matrix `U_T` realizing `r × r` matrix transpose on `matToVec`. -/
@[expose] def matTranspose {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (transposePerm r)

/-- Action of `matTranspose r` on a row-major vectorized matrix: recovers `matToVec Aᵀ`. -/
@[simp] theorem matTranspose_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matTranspose r).mulVec (matToVec A) (finProdFinEquiv (i, j)) = A.transpose i j := by
  simp [matTranspose, transposePerm]

private theorem finCongr_add_symm {a b : ℕ} (h : a = b) (x y : Fin b) :
    (finCongr h).symm (x + y) = (finCongr h).symm x + (finCongr h).symm y := by
  subst h
  rfl

/-- Diagonal support-bound set for `matTranspose r`:
`{0} ∪ {(r - 1) * k | 1 ≤ k < r} ∪ {r² - (r - 1) * k | 1 ≤ k < r}`
(cardinality `2 * r - 1` for every `r : ℕ`). -/
@[expose] def transposeDiags (r : ℕ) : Finset (Fin (r * r)) :=
  if hr : r = 0 then ∅
  else
    let pos := (Finset.univ.filter fun k : Fin r => k.val ≠ 0).image fun k : Fin r =>
      ⟨(r - 1) * k.val,
        Nat.mul_lt_mul_of_lt_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hr) one_pos) k.isLt⟩
    let neg := (Finset.univ.filter fun k : Fin r => k.val ≠ 0).image fun k : Fin r =>
      ⟨(r * r - (r - 1) * k.val) % (r * r),
        Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hr))⟩
    {⟨0, Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hr)⟩} ∪ pos ∪ neg

private theorem transpose_linear_diff {r a b : ℕ} (hab : a < b) (hb : b < r) :
    r * a + r ≤ r * b ∧ (a + r * b) - (b + r * a) = (r - 1) * (b - a) := by
  have hmul : r * a + r ≤ r * b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left r hab
  refine ⟨hmul, ?_⟩
  zify [Nat.le_of_lt hab, Nat.one_le_of_lt hb, (by omega : b + r * a ≤ a + r * b)]
  ring

private theorem fin_add_val_eq_transpose_shift {r : ℕ} (i j : Fin r) {δ : Fin (r * r)}
    (h : finProdFinEquiv (i, j) + δ = finProdFinEquiv (j, i)) :
    δ.val = 0 ∨
      ∃ k : Fin r, k.val ≠ 0 ∧ (δ.val = (r - 1) * k.val ∨ δ.val = r * r - (r - 1) * k.val) := by
  have hval : (j.val + r * i.val + δ.val) % (r * r) = i.val + r * j.val := congrArg Fin.val h
  have h1 : j.val + r * i.val < r * r := by
    have : r * i.val + r ≤ r * r := by
      rw [mul_comm r i.val, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right r i.isLt
    have := j.isLt
    omega
  have h2 : i.val + r * j.val < r * r := by
    have : r * j.val + r ≤ r * r := by
      rw [mul_comm r j.val, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right r j.isLt
    have := i.isLt
    omega
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt δ.isLt] at hval
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · obtain ⟨hmul, hdiff⟩ := transpose_linear_diff hij j.isLt
    refine Or.inr ⟨⟨j.val - i.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩,
      Nat.sub_ne_zero_of_lt hij, Or.inl ?_⟩
    have hδlt := δ.isLt
    split_ifs at hval with hw
    · omega
    · rw [← hdiff]
      omega
  · left
    have heq : i.val + r * j.val = j.val + r * i.val := by rw [hij]
    split_ifs at hval <;> omega
  · obtain ⟨hmul, hdiff⟩ := transpose_linear_diff hji i.isLt
    refine Or.inr ⟨⟨i.val - j.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,
      Nat.sub_ne_zero_of_lt hji, Or.inr ?_⟩
    have hδlt := δ.isLt
    split_ifs at hval with hw
    · change δ.val = r * r - (r - 1) * (i.val - j.val)
      rw [← hdiff]
      omega
    · omega

/-- Every diagonal of `matTranspose r` outside `transposeDiags r` vanishes identically. -/
theorem matTranspose_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
    (hδ : δ ∉ transposeDiags r) : matTranspose (R := R) r idx (idx + δ) = 0 := by
  have hne : idx + δ ≠ transposePerm r idx := fun heq => hδ ?_
  · simp [matTranspose, rowSelectMatrix, hne.symm]
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hr : r ≠ 0 := i.pos.ne'
  simp only [transposePerm, Equiv.symm_apply_apply] at heq
  simp only [transposeDiags, hr, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fin_add_val_eq_transpose_shift i j heq with h0 | ⟨k, hk, hpos | hneg⟩
  · exact Or.inl (Or.inl (Fin.ext h0))
  · exact Or.inl (Or.inr ⟨k, hk, Fin.ext hpos.symm⟩)
  · refine Or.inr ⟨k, hk, Fin.ext ?_⟩
    have hlt : r * r - (r - 1) * k.val < r * r :=
      Nat.sub_lt (Nat.mul_pos i.pos i.pos)
        (Nat.mul_pos (Nat.sub_pos_of_lt (by
          by_contra hle
          have hr1 : r = 1 := by omega
          subst hr1
          have := k.isLt
          omega)) (Nat.pos_of_ne_zero hk))
    change (r * r - (r - 1) * k.val) % (r * r) = δ.val
    rw [Nat.mod_eq_of_lt hlt, hneg]

private theorem transposeDiags_disjoint {r : ℕ} (hr2 : 1 < r) :
    let S := Finset.univ.filter fun k : Fin r => k.val ≠ 0
    let fp : Fin r → Fin (r * r) := fun k =>
      ⟨(r - 1) * k.val, Nat.mul_lt_mul_of_lt_of_lt (by omega) k.isLt⟩
    let fn : Fin r → Fin (r * r) := fun k =>
      ⟨(r * r - (r - 1) * k.val) % (r * r), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
    Disjoint (S.image fp) (S.image fn) := by
  intro S fp fn
  refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
  rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
  have hne2 : k₂.val ≠ 0 := (Finset.mem_filter.mp hk₂).2
  have hlt2 : (r - 1) * k₂.val < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) k₂.isLt
  have hval : r * r - (r - 1) * k₂.val = (r - 1) * k₁.val := by
    have := congrArg Fin.val heq
    rwa [show (fn k₂).val = r * r - (r - 1) * k₂.val from
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.mul_pos (by omega) (by omega))
        (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hne2)))] at this
  have hmod : (r - 1) ∣ r * r := ⟨k₁.val + k₂.val, by
    rw [mul_add]
    omega⟩
  have hcop : (r - 1) * (r + 1) + 1 = r * r := by
    zify [show 1 ≤ r by omega]
    ring
  have hdvd1 : (r - 1) ∣ 1 := (Nat.dvd_add_right ⟨r + 1, rfl⟩).mp (hcop.symm ▸ hmod)
  have hr_eq : r = 2 := by
    have := Nat.le_of_dvd one_pos hdvd1
    omega
  have := k₁.isLt
  have := k₂.isLt
  subst hr_eq
  omega

/-- Cardinality of `transposeDiags r`: `2 * r - 1` for every `r : ℕ`. -/
theorem card_transposeDiags (r : ℕ) : (transposeDiags r).card = 2 * r - 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [transposeDiags]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
  · simp [transposeDiags, Fin.eq_zero]
  let S := Finset.univ.filter fun k : Fin r => k.val ≠ 0
  let fp : Fin r → Fin (r * r) := fun k =>
    ⟨(r - 1) * k.val, Nat.mul_lt_mul_of_lt_of_lt (by omega) k.isLt⟩
  let fn : Fin r → Fin (r * r) := fun k =>
    ⟨(r * r - (r - 1) * k.val) % (r * r), Nat.mod_lt _ (Nat.mul_pos hr hr)⟩
  have hfn_val : ∀ k ∈ S, (fn k).val = r * r - (r - 1) * k.val := fun k hk =>
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.mul_pos hr hr)
      (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (Finset.mem_filter.mp hk).2)))
  have hz_not_p : ⟨0, Nat.mul_pos hr hr⟩ ∉ S.image fp := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, heq⟩
    exact (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (Finset.mem_filter.mp hk).2)).ne'
      (congrArg Fin.val heq)
  have hz_not_n : ⟨0, Nat.mul_pos hr hr⟩ ∉ S.image fn := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, heq⟩
    have hlt : (r - 1) * k.val < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) k.isLt
    have hval := (hfn_val k hk).symm.trans (congrArg Fin.val heq)
    exact Nat.sub_ne_zero_of_lt hlt hval
  have hfp_inj : Set.InjOn fp S := fun a _ b _ h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - 1) (congrArg Fin.val h))
  have hfn_inj : Set.InjOn fn S := fun a ha b hb h => by
    have ha' : (r - 1) * a.val < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) a.isLt
    have hb' : (r - 1) * b.val < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) b.isLt
    have hval : r * r - (r - 1) * a.val = r * r - (r - 1) * b.val := by
      rw [← hfn_val a ha, ← hfn_val b hb]
      exact congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - 1) (by omega))
  have hScard : S.card = r - 1 := by
    have hf : S = Finset.univ.erase ⟨0, hr⟩ := by
      ext k
      simp [S, Fin.ext_iff]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have heq_set : transposeDiags r = {⟨0, Nat.mul_pos hr hr⟩} ∪ (S.image fp ∪ S.image fn) := by
    simp only [transposeDiags, hr.ne', ↓reduceDIte, Finset.union_assoc]
    rfl
  rw [heq_set, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr
      (Finset.notMem_union.mpr ⟨hz_not_p, hz_not_n⟩)),
    Finset.card_singleton, Finset.card_union_of_disjoint (transposeDiags_disjoint hr2),
    Finset.card_image_of_injOn hfp_inj, Finset.card_image_of_injOn hfn_inj, hScard]
  omega

/-- Closed-form worst-case canonical-embedding error bound for `ckksMatTranspose` (reusing
`sparseDiagLinearRescaleErr` with `B_ksk := 0` when `r ≤ 1`). -/
@[expose] noncomputable def ckksMatTransposeErr {m : ℕ} (P : LeveledParams m) (ℓ r : ℕ)
    (α M_A E_A : ℝ) : ℝ :=
  sparseDiagLinearRescaleErr m (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
    (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ (ℓ + 1)) |α| M_A E_A
    (((2 ^ m : ℕ) : ℝ) / 2)

/-- Homomorphic scaled `r × r` matrix transpose from level `ℓ + 1` to level `ℓ`: folds `α : ℝ`
directly into the `CKKS.encode`d diagonals of `matTranspose r` (saving one multiplicative level)
and skips key-switching at offset `0`. -/
noncomputable def ckksMatTranspose {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (α : ℝ) (ct_A : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  if hm : 1 ≤ m then
    let diagPt (δ : Fin (2 ^ m / 2)) := encode hm (P.Δ (ℓ + 1)) fun j =>
      (α : ℂ) * castMat hr (matTranspose (R := ℂ) r) j (j + δ)
    sparseDiagLinearNoZeroRescale (P.q (ℓ + 1)) (P.q ℓ) P.b
      (castDiags hr (transposeDiags r)) rotPow diagPt ct_A
  else ⟨0, 0⟩

private theorem castMat_diag_eq_zero {m r : ℕ} (hr : r * r = 2 ^ m / 2)
    (T : Finset (Fin (r * r))) (N : Matrix (Fin (r * r)) (Fin (r * r)) ℂ)
    (hN : ∀ idx δ : Fin (r * r), δ ∉ T → N idx (idx + δ) = 0)
    (j δ : Fin (2 ^ m / 2)) (hδ : δ ∉ castDiags hr T) :
    castMat hr N j (j + δ) = 0 := by
  have hnot : (finCongr hr).symm δ ∉ T := fun hmem =>
    hδ (Finset.mem_map.mpr ⟨_, hmem, (finCongr hr).apply_symm_apply δ⟩)
  simpa only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_add_symm hr]
    using hN _ _ hnot

private theorem castDiags_nonzero_iff_of_mem {m r : ℕ} (hr : r * r = 2 ^ m / 2)
    (T : Finset (Fin (r * r))) (hwit : 1 < r → ∃ x ∈ T, x.val ≠ 0) :
    (∃ δ ∈ castDiags hr T, δ.val ≠ 0) ↔ 1 < r := by
  constructor
  · rintro ⟨δ, hδ, hne⟩
    by_contra hle
    have hr1 : r ≤ 1 := by omega
    rcases Finset.mem_map.mp hδ with ⟨x, _, rfl⟩
    have hx := x.isLt
    have : r * r ≤ 1 := by nlinarith
    exact hne (by
      change x.val = 0
      omega)
  · intro hr2
    obtain ⟨x, hx, hne⟩ := hwit hr2
    exact ⟨finCongr hr x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      by simpa only [finCongr_apply, Fin.val_cast] using hne⟩

/-- Phase identity and canonical-embedding error bound for `ckksMatTranspose` against
`matToVec (α • Aᵀ)`. Rotation-key premises are restricted strictly to nonzero active offsets
`δ ∈ castDiags hr (transposeDiags r) ∧ δ.val ≠ 0`. -/
theorem ckksMatTranspose_phase_and_error_le {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic ℤ (2 ^ m))
    (hs : 0 < r → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (hrk : ∀ δ ∈ castDiags hr (transposeDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 1)) s))
          (rotPow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (α : ℝ) (ct_A : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v_A : Negacyclic ℤ (2 ^ m))
    (A : Matrix (Fin r) (Fin r) ℂ) {M_A E_A : ℝ}
    (hph_A : 0 < r → ct_A.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v_A)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A)
    (hE_A : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
        (P.Δ (ℓ + 1) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksMatTranspose P ℓ hr rotPow α ct_A).phase (castPoly (q := P.q ℓ) s) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * matToVec ((α : ℂ) • A.transpose) ((finCongr hr).symm j)‖ ≤
          ckksMatTransposeErr P ℓ r α M_A E_A := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hm0 : m = 0 := by
      by_contra h
      have := halfDim_pos (Nat.pos_of_ne_zero h)
      omega
    exact ⟨0, by simp [ckksMatTranspose, hm0, Ciphertext.phase],
      fun j => ((finCongr hr).symm j).elim0⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have := Nat.mul_pos hr_pos hr_pos
    omega
  have hnz_iff := castDiags_nonzero_iff_of_mem hr (transposeDiags r) fun hr2 =>
    ⟨⟨r - 1, by simpa using Nat.mul_lt_mul_of_lt_of_lt (by omega : r - 1 < r) hr2⟩, by
      simp only [transposeDiags, hr_pos.ne', ↓reduceDIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨⟨1, hr2⟩, by norm_num, by simp⟩), Nat.sub_ne_zero_of_lt hr2⟩
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
    (α : ℂ) • castMat hr (matTranspose (R := ℂ) r)
  have hzero : ∀ j δ : Fin (2 ^ m / 2), δ ∉ castDiags hr (transposeDiags r) → M j (j + δ) = 0 :=
    fun j δ hδ => by
      simp only [M, Matrix.smul_apply, smul_eq_mul,
        castMat_diag_eq_zero hr (transposeDiags r) (matTranspose (R := ℂ) r)
          matTranspose_diag_eq_zero j δ hδ, mul_zero]
  have hrow (j : Fin (2 ^ m / 2)) : ∑ i : Fin (2 ^ m / 2), ‖M j i‖ = |α| := by
    simp only [M, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Finset.mul_sum]
    rw [← Equiv.sum_comp (finCongr hr)]
    simp only [castMat, matTranspose, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, rowSelectMatrix_row_l1_norm, mul_one]
  obtain ⟨v', hph', hE'⟩ := sparseDiagLinearNoZero_phase_and_error_le P.b (P.ksLen (ℓ + 1))
    P.kskBound P.secretBound (castDiags hr (transposeDiags r)) (P.q_pos (ℓ + 1))
    (fun _ => P.q_le_gadget (ℓ + 1)) (P.Δ_pos (ℓ + 1)).le (P.scale_step ℓ) s (hs hr_pos) rotPow
    hrk _ M hzero (fun δ _ j => by
      simpa only [M, Matrix.smul_apply, smul_eq_mul, mul_assoc] using
        norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 1))
          (fun j' => (α : ℂ) * castMat hr (matTranspose (R := ℂ) r) j' (j' + δ)) j)
    ct_A v_A (matToVec A ∘ (finCongr hr).symm) (hph_A hr_pos) (fun _ => hM_A _ _) hE_A
  refine ⟨v', by simpa only [ckksMatTranspose, hm, ↓reduceDIte] using hph', fun j => ?_⟩
  have hmv : M.mulVec (matToVec A ∘ (finCongr hr).symm) j =
      matToVec ((α : ℂ) • A.transpose) ((finCongr hr).symm j) := by
    obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
    simp only [M, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, castMat, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, ← heq, matTranspose_mulVec_matToVec,
      matToVec_finProdFinEquiv, Matrix.smul_apply]
  have hcard : (castDiags hr (transposeDiags r)).card = 2 * r - 1 := by
    rw [castDiags, Finset.card_map, card_transposeDiags]
  simpa only [hmv, hrow, hcard, hnz_iff, ckksMatTransposeErr] using hE' j

/-! ### 3. Homomorphic Row-Wise Sum and Row-Wise Softmax -/

/-- Row-sum aggregation matrix on `Fin (r * r)`: entry `((i, j), (i', j'))` is `1` when `i = i'`
and `0` otherwise, so every slot `(i, j)` receives `∑ j', X i j'`. -/
@[expose] def rowSumMat {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  Matrix.of fun idx idx' => if (finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx').1
    then 1 else 0

/-- Action of `rowSumMat r` on a row-major vectorized matrix: sums each row into all its slots. -/
@[simp] theorem rowSumMat_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (X : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (rowSumMat r).mulVec (matToVec X) (finProdFinEquiv (i, j)) = ∑ j' : Fin r, X i j' := by
  simp only [Matrix.mulVec, dotProduct, rowSumMat, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, matToVec_finProdFinEquiv,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [hne.symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every row of `rowSumMat r` over `ℂ` has `ℓ₁`-norm `r`. -/
theorem rowSumMat_row_l1_norm {r : ℕ} (idx : Fin (r * r)) :
    ∑ idx' : Fin (r * r), ‖(rowSumMat (R := ℂ) r) idx idx'‖ = (r : ℝ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type, rowSumMat, Matrix.of_apply, Equiv.symm_apply_apply,
    apply_ite norm, norm_one, norm_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [hne.symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every diagonal of `rowSumMat r` outside `sigmaDiags r` vanishes identically (sharing the exact
support of `matSigma r`, cardinality `2 * r - 1`). -/
theorem rowSumMat_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
    (hδ : δ ∉ sigmaDiags r) : rowSumMat (R := R) r idx (idx + δ) = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨i', j'⟩, heq⟩ := finProdFinEquiv.surjective (finProdFinEquiv (i, j) + δ)
  simp only [rowSumMat, Matrix.of_apply, ← heq, Equiv.symm_apply_apply, ite_eq_right_iff]
  intro hi
  subst hi
  have hphi : matPhi (R := ℤ) r (j' - j) (finProdFinEquiv (i, j))
      (finProdFinEquiv (i, j) + δ) = 1 := by
    have : NeZero r := ⟨Nat.ne_of_gt i.pos⟩
    simp [matPhi, rowSelectMatrix, Matrix.one_apply, phiPerm, ← heq]
  have hmem : δ ∈ phiDiags r (j' - j) := by
    by_contra hnot
    rw [matPhi_diag_eq_zero (j' - j) _ δ hnot] at hphi
    exact zero_ne_one hphi
  exact absurd (phiDiags_subset_sigmaDiags r (j' - j) hmem) hδ

/-- Exact row-wise real softmax on `r × r` matrices, reusing `Cslib.ForMathlib.softmax`. -/
@[expose] noncomputable def exactRowSoftmax {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => softmax (S i) j

/-- Row-wise composition of `expApprox r_exp` and `invApprox r_inv`, reusing `CKKS.softmaxApprox`.
-/
@[expose] noncomputable def rowSoftmaxApprox {r : ℕ} (r_exp r_inv : ℕ)
    (S : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => softmaxApprox r_exp r_inv (S i) j

/-- Closed-form worst-case canonical-embedding error bound for `ckksRowSoftmax`. -/
@[expose] noncomputable def ckksRowSoftmaxErr {m : ℕ} (P : LeveledParams m)
    (r r_exp r_inv ℓ : ℕ) (B M_y E_in : ℝ) : ℝ :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ℓ_exp := ℓ_sum + 1
  let E_e := ckksExpErr P r_exp ℓ_exp B (E_in + 1 / 2)
  let E_a := dropLevelsErr P (Real.exp B) (r_inv + 1) (ℓ + 1) E_e
  let E_b := sparseDiagLinearRescaleErr m (P.q ℓ_exp) (P.q ℓ_sum) P.b (P.ksLen ℓ_exp)
    (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ ℓ_exp) (r : ℝ)
    (Real.exp B) E_e (((2 ^ m : ℕ) : ℝ) / 2)
  ckksDivErr P (Real.exp B) M_y r_inv ℓ E_a E_b

/-- Leveled homomorphic row-wise softmax from level `ℓ + 1 + r_inv + 1 + r_exp + 1` to level `ℓ`:
1. Subtracts public shift `c` via `ckksScalar`.
2. Evaluates `ckksExp` (`r_exp + 1` levels → `ℓ_exp := ℓ + 1 + r_inv + 1`).
3. Aggregates row sums via `rowSumMat r` across `sigmaDiags r` (`1` level →
   `ℓ_sum := ℓ + 1 + r_inv`), skipping key-switching at offset `0`.
4. Drops `ct_e` by `r_inv + 1` levels (`ℓ + 1`) and runs `ckksDiv` (`r_inv + 1` levels → `ℓ`). -/
noncomputable def ckksRowSoftmax {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv ℓ : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv + 1))
      (P.ksLen (ℓ + 1 + r_inv + 1)))
    (c : ℝ) (ct_S : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + 1 + r_exp + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ℓ_exp := ℓ_sum + 1
  let ct_shifted := ct_S - ckksScalar P (ℓ_exp + r_exp + 1) c
  let ct_e := ckksExp P rlk r_exp ℓ_exp ct_shifted
  let ct_s := if hm : 1 ≤ m then
    let diagPt (δ : Fin (2 ^ m / 2)) := encode hm (P.Δ ℓ_exp) fun j =>
      castMat hr (rowSumMat (R := ℂ) r) j (j + δ)
    sparseDiagLinearNoZeroRescale (P.q ℓ_exp) (P.q ℓ_sum) P.b
      (castDiags hr (sigmaDiags r)) rotPow diagPt ct_e
  else ⟨0, 0⟩
  ckksDiv P rlk r_inv ℓ (ckksDropLevels P (r_inv + 1) (ℓ + 1) ct_e) ct_s

private theorem ckksRowSum_phase_and_error_le {m r : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) (hr_pos : 0 < r) (ℓ : ℕ) (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (hrk : ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 1)) s))
          (rotPow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (ct_e : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v_e : Negacyclic ℤ (2 ^ m))
    (X : Matrix (Fin r) (Fin r) ℝ) {M_x E_e : ℝ}
    (hph_e : ct_e.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v_e)
    (hM_x : ∀ i j : Fin r, |X i j| ≤ M_x)
    (hE_e : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_e j -
        (P.Δ (ℓ + 1) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_e) :
    ∃ v_s : Negacyclic ℤ (2 ^ m),
      (if hm : 1 ≤ m then
        sparseDiagLinearNoZeroRescale (P.q (ℓ + 1)) (P.q ℓ) P.b
          (castDiags hr (sigmaDiags r)) rotPow
          (fun δ => encode hm (P.Δ (ℓ + 1)) fun j => castMat hr (rowSumMat (R := ℂ) r) j (j + δ))
          ct_e
      else ⟨0, 0⟩).phase (castPoly (q := P.q ℓ) s) = castPoly (q := P.q ℓ) v_s ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_s j -
          (P.Δ ℓ : ℂ) *
            ((∑ k : Fin r, X (finProdFinEquiv.symm ((finCongr hr).symm j)).1 k : ℝ) : ℂ)‖ ≤
          sparseDiagLinearRescaleErr m (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
            (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ (ℓ + 1)) (r : ℝ)
            M_x E_e (((2 ^ m : ℕ) : ℝ) / 2) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact absurd (Nat.mul_pos hr_pos hr_pos) (by omega)
  have hnz_iff := castDiags_nonzero_iff_of_mem hr (sigmaDiags r) fun hr2 =>
    ⟨⟨1, lt_of_lt_of_le (by omega) (Nat.mul_le_mul hr2 hr2)⟩,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, hr2⟩, Finset.mem_univ _, rfl⟩),
      one_ne_zero⟩
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ := castMat hr (rowSumMat (R := ℂ) r)
  have hrow (j : Fin (2 ^ m / 2)) : ∑ i : Fin (2 ^ m / 2), ‖M j i‖ = (r : ℝ) := by
    rw [← Equiv.sum_comp (finCongr hr)]
    simpa only [M, castMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      using rowSumMat_row_l1_norm ((finCongr hr).symm j)
  obtain ⟨v_s, hph_s, hE_s⟩ := sparseDiagLinearNoZero_phase_and_error_le P.b (P.ksLen (ℓ + 1))
    P.kskBound P.secretBound (castDiags hr (sigmaDiags r)) (P.q_pos (ℓ + 1))
    (fun _ => P.q_le_gadget (ℓ + 1)) (P.Δ_pos (ℓ + 1)).le (P.scale_step ℓ) s hs rotPow hrk _ M
    (castMat_diag_eq_zero hr (sigmaDiags r) (rowSumMat (R := ℂ) r) rowSumMat_diag_eq_zero)
    (fun _ _ j => norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 1)) _ j) ct_e v_e
    (fun j => ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)) hph_e (fun j => by
      obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [Complex.norm_real, Real.norm_eq_abs, ← heq, matToVec_finProdFinEquiv] using
        hM_x i₀ k₀) hE_e
  refine ⟨v_s, by simpa only [hm, ↓reduceDIte] using hph_s, fun j => ?_⟩
  have hmap : (fun j' => ((matToVec X ((finCongr hr).symm j') : ℝ) : ℂ)) ∘ (finCongr hr) =
      matToVec (X.map Complex.ofRealHom) := by
    ext idx
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp [matToVec_finProdFinEquiv]
  obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  have hmv : M.mulVec (fun j' => ((matToVec X ((finCongr hr).symm j') : ℝ) : ℂ)) j =
      ((∑ k : Fin r, X (finProdFinEquiv.symm ((finCongr hr).symm j)).1 k : ℝ) : ℂ) := by
    simp only [M, castMat, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_apply, hmap, ← heq, rowSumMat_mulVec_matToVec, Equiv.symm_apply_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum]
  have hcard : (castDiags hr (sigmaDiags r)).card = 2 * r - 1 := by
    rw [castDiags, Finset.card_map, card_sigmaDiags]
  simpa only [hmv, hrow, hcard, hnz_iff] using hE_s j

/-- Phase identity and canonical-embedding error bound for `ckksRowSoftmax` against
`rowSoftmaxApprox r_exp r_inv (Matrix.of fun i j => S i j - c)`. Relin-key and input-phase
premises are guarded by `0 < r →`, and rotation-key and denominator radius premises by
`r_inv ≠ 0 →`. -/
theorem ckksRowSoftmax_phase_and_error_le {m r r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 0 < r → P.ValidRelinKeys s rlk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv + 1))
      (P.ksLen (ℓ + 1 + r_inv + 1)))
    (hrk : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 1 + r_inv + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv + 1)) s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
            (castPoly (q := P.q (ℓ + 1 + r_inv + 1)) s))
          (rotPow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_S : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + 1 + r_exp + 1)))
    (v_S : Negacyclic ℤ (2 ^ m)) (S : Matrix (Fin r) (Fin r) ℝ) {B M_y E_in : ℝ}
    (hS : ∀ i j : Fin r, |S i j - c| ≤ B)
    (hM_y : r_inv ≠ 0 → ∀ i : Fin r,
      |1 - ∑ k : Fin r, expApprox r_exp (S i k - c)| ≤ M_y)
    (hph : 0 < r → ct_S.phase (castPoly (q := P.q (ℓ + 1 + r_inv + 1 + r_exp + 1)) s) =
      castPoly (q := P.q (ℓ + 1 + r_inv + 1 + r_exp + 1)) v_S)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_S j -
        (P.Δ (ℓ + 1 + r_inv + 1 + r_exp + 1) : ℂ) *
          ((matToVec S ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksRowSoftmax P hr rlk r_exp r_inv ℓ rotPow c ct_S).phase (castPoly (q := P.q ℓ) s) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) *
            ((matToVec (rowSoftmaxApprox r_exp r_inv (Matrix.of fun i k => S i k - c))
              ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
          ckksRowSoftmaxErr P r r_exp r_inv ℓ B M_y E_in := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨centerLiftPoly _, (castPoly_centerLiftPoly _).symm,
      fun j => ((finCongr hr).symm j).elim0⟩
  let ℓ_sum := ℓ + 1 + r_inv
  let ℓ_exp := ℓ_sum + 1
  let X : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i k => expApprox r_exp (S i k - c)
  obtain ⟨v_c, hph_c, hE_c⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ_exp + r_exp + 1) s c
  have hE_sh j : ‖embedInt (pow_ne_zero m two_ne_zero) (v_S - v_c) j -
      (P.Δ (ℓ_exp + r_exp + 1) : ℂ) *
        ((matToVec (Matrix.of fun i k => S i k - c) ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
      E_in + 1 / 2 := by
    obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
    rw [← heq, map_sub, Pi.sub_apply, matToVec_finProdFinEquiv, Matrix.of_apply, Complex.ofReal_sub,
      mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add
      (by simpa only [← heq, matToVec_finProdFinEquiv] using hE_in j) (hE_c j))
  obtain ⟨v_e, hph_e, hE_e⟩ := ckksExp_phase_and_error_le P s rlk r_exp ℓ_exp
    (fun _ => (hrlk hr_pos).secret_le) (fun _ => hrlk hr_pos)
    (ct_S - ckksScalar P (ℓ_exp + r_exp + 1) c) (v_S - v_c)
    (fun j => matToVec (Matrix.of fun i k => S i k - c) ((finCongr hr).symm j))
    (by rw [Ciphertext.phase_sub, hph hr_pos, hph_c, ← map_sub])
    (fun j => by
      obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [← heq, matToVec_finProdFinEquiv, Matrix.of_apply] using hS i₀ k₀) hE_sh
  have hM_x i k : |X i k| ≤ Real.exp B := abs_expApprox_le_exp_of_abs_le (hS i k)
  have hM_slot j : |matToVec X ((finCongr hr).symm j)| ≤ Real.exp B := by
    obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
    simpa only [← heq, matToVec_finProdFinEquiv] using hM_x i₀ k₀
  obtain ⟨v_a, hph_a, hE_a⟩ := ckksDropLevels_phase_and_error_le P (r_inv + 1) (ℓ + 1)
    (fun _ => (hrlk hr_pos).secret_le) _ v_e (fun j => matToVec X ((finCongr hr).symm j))
    (fun _ => hM_slot) hph_e hE_e
  have hM_aC j : ‖((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ Real.exp B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM_slot j
  let rowSumSlot (j : Fin (2 ^ m / 2)) : ℝ :=
    ∑ k : Fin r, X (finProdFinEquiv.symm ((finCongr hr).symm j)).1 k
  by_cases hri : r_inv = 0
  · obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P (hrlk hr_pos) _ _ v_a 0
      (fun j => ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)) (fun j => (rowSumSlot j : ℂ))
      (M_y := M_y) (E_b := sparseDiagLinearRescaleErr m (P.q ℓ_exp) (P.q ℓ_sum) P.b (P.ksLen ℓ_exp)
        (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ ℓ_exp) (r : ℝ)
        (Real.exp B) (ckksExpErr P r_exp ℓ_exp B (E_in + 1 / 2)) (((2 ^ m : ℕ) : ℝ) / 2))
      hM_aC (fun h => absurd hri h) hph_a (fun h => absurd hri h) hE_a (fun h => absurd hri h)
    exact ⟨v', hph', fun j => by
      obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [rowSoftmaxApprox, softmaxApprox, ckksRowSoftmaxErr, hri, invApprox_zero,
        Complex.ofReal_one, Complex.ofReal_mul, ← heq, matToVec_finProdFinEquiv, Matrix.of_apply,
        X, ℓ_exp, ℓ_sum] using hE' j⟩
  · obtain ⟨v_s, hph_s, hE_s⟩ := ckksRowSum_phase_and_error_le P hr hr_pos ℓ_sum s
      (hrlk hr_pos).secret_le rotPow (hrk hri) _ v_e X hph_e hM_x hE_e
    obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P (hrlk hr_pos) _ _ v_a v_s
      (fun j => ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)) (fun j => (rowSumSlot j : ℂ))
      hM_aC (fun _ _ => by simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, rowSumSlot, X, Matrix.of_apply] using hM_y hri _)
      hph_a (fun _ => hph_s) hE_a (fun _ => hE_s)
    exact ⟨v', hph', fun j => by
      obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [rowSoftmaxApprox, softmaxApprox, invApprox, ckksRowSoftmaxErr, Complex.ofReal_mul,
        Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow, ← heq, matToVec_finProdFinEquiv, Equiv.symm_apply_apply,
        Matrix.of_apply, rowSumSlot, X] using hE' j⟩

/-! ### 4. End-to-End Scaled Dot-Product Self-Attention -/

/-- Exact plaintext scaled dot-product self-attention `exactRowSoftmax ((1 / √r) • (Q · Kᵀ)) · V`.
-/
@[expose] noncomputable def exactAttention {r : ℕ} (Q K V : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) * V

/-- Every entry of `exactAttention Q K V` has magnitude at most `M_V` whenever `|V i j| ≤ M_V`
(by row-stochasticity of `Cslib.ForMathlib.softmax`). -/
theorem abs_exactAttention_le {r : ℕ} (Q K V : Matrix (Fin r) (Fin r) ℝ) {M_V : ℝ}
    (hV : ∀ i j : Fin r, |V i j| ≤ M_V) (i j : Fin r) :
    |exactAttention Q K V i j| ≤ M_V := by
  have : Nonempty (Fin r) := ⟨i⟩
  rw [exactAttention, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin r, |exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) i k * V k j|
      ≤ ∑ k : Fin r, exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) i k * M_V :=
        Finset.sum_le_sum fun k _ => by
          rw [abs_mul, exactRowSoftmax, Matrix.of_apply, abs_of_nonneg (softmax_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hV k j) (softmax_nonneg _ _)
    _ = M_V := by
        simp only [exactRowSoftmax, Matrix.of_apply, ← Finset.sum_mul, sum_softmax_eq_one, one_mul]

/-- Closed-form worst-case canonical-embedding error bound for `ckksSelfAttention` against
`rowSoftmaxApprox r_exp r_inv ((1 / √r) • (Q * Kᵀ) - c) * V`. -/
@[expose] noncomputable def ckksSelfAttentionErr {m : ℕ} (P : LeveledParams m)
    (r r_exp r_inv ℓ : ℕ) (M_Q M_K M_V E_Q E_K E_V B M_y ε_diag : ℝ) : ℝ :=
  let ℓ_W := ℓ + 3
  let ℓ_S := ℓ_W + 1 + r_inv + 1 + r_exp + 1
  let ℓ_Q := ℓ_S + 3
  let α : ℝ := 1 / Real.sqrt r
  let E_KT := ckksMatTransposeErr P ℓ_Q r α M_K E_K
  let E_S := ckksMatMulErr P ℓ_S r M_Q (α * M_K) E_Q E_KT ε_diag
  let E_W := ckksRowSoftmaxErr P r r_exp r_inv ℓ_W B M_y E_S
  let E_V_drop := dropLevelsErr P M_V (r_inv + r_exp + 7) ℓ_W E_V
  let M_W := Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))
  ckksMatMulErr P ℓ r M_W M_V E_W E_V_drop ε_diag

/-- Leveled homomorphic scaled dot-product self-attention from top level
`ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1` down to level `ℓ` (depth `r_exp + r_inv + 10`):
1. Scaled transpose `ct_KT := ckksMatTranspose ... (1 / √r) ct_K` (`1` level → `ℓ_Q`).
2. Score matmul `ct_S := ckksMatMul ... ct_Q ct_KT` (`3` levels → `ℓ_S`).
3. Row-wise softmax `ct_W := ckksRowSoftmax ... c ct_S` (`r_exp + r_inv + 3` levels → `ℓ_W`).
4. Context matmul `ckksMatMul ... ct_W (ckksDropLevels ... ct_V)` (`3` levels → `ℓ`). -/
noncomputable def ckksSelfAttention {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv ℓ : ℕ)
    (rotK : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
      (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)))
    (keysS : MatMulKeys P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1)) (diagsS : MatMulDiags m r)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1)))
    (keysO : MatMulKeys P ℓ) (diagsO : MatMulDiags m r) (c : ℝ)
    (ct_Q : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3)))
    (ct_K ct_V : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ℓ_W := ℓ + 3
  let ℓ_S := ℓ_W + 1 + r_inv + 1 + r_exp + 1
  let ℓ_Q := ℓ_S + 3
  let ct_KT := ckksMatTranspose P ℓ_Q hr rotK (1 / Real.sqrt r) ct_K
  let ct_S := ckksMatMul P ℓ_S hr keysS diagsS ct_Q ct_KT
  let ct_W := ckksRowSoftmax P hr rlk r_exp r_inv ℓ_W rotRow c ct_S
  let ct_Vd := ckksDropLevels P (r_inv + r_exp + 7) ℓ_W
    (congrArg P.q (by omega : ℓ_Q + 1 = ℓ_W + (r_inv + r_exp + 7)) ▸ ct_V)
  ckksMatMul P ℓ hr keysO diagsO ct_W ct_Vd

private theorem abs_rowSoftmaxApprox_le {r r_exp r_inv : ℕ} (S : Matrix (Fin r) (Fin r) ℝ)
    (c : ℝ) {B M_y : ℝ} (hB : ∀ i j : Fin r, |S i j - c| ≤ B)
    (hM_y : r_inv ≠ 0 → ∀ i : Fin r, |1 - ∑ k : Fin r, expApprox r_exp (S i k - c)| ≤ M_y)
    (i j : Fin r) :
    |rowSoftmaxApprox r_exp r_inv (Matrix.of fun a b => S a b - c) i j| ≤
      Real.exp B * ∏ k : Fin r_inv, (1 + M_y ^ (2 ^ k.val)) := by
  simp only [rowSoftmaxApprox, Matrix.of_apply, softmaxApprox, abs_mul]
  exact mul_le_mul (abs_expApprox_le_exp_of_abs_le (hB i j))
    (by simpa only [Real.norm_eq_abs] using norm_invApprox_le_of_le (K := ℝ) (r := r_inv)
          (fun hr' => by simpa only [Real.norm_eq_abs] using hM_y hr' i))
    (abs_nonneg _) (Real.exp_pos B).le

/-- Phase identity and canonical-embedding error bound for `ckksSelfAttention` against
`rowSoftmaxApprox r_exp r_inv (Matrix.of fun i j => (1 / √r) * (Q * Kᵀ) i j - c) * V`. -/
theorem ckksSelfAttention_phase_and_error_le {m r r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 0 < r → P.ValidRelinKeys s rlk)
    (rotK : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
      (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)))
    (hrkK : ∀ δ ∈ castDiags hr (transposeDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotK δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (keysS : MatMulKeys P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1)) (diagsS : MatMulDiags m r)
    (keysO : MatMulKeys P ℓ) (diagsO : MatMulDiags m r)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1)))
    (hrkRow : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    {ε_diag M_Q M_K M_V E_Q E_K E_V B M_y : ℝ}
    (hkeysS : ValidMatMulKeys P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1) hr s keysS)
    (hdiagsS : ValidMatMulDiags P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1) hr ε_diag diagsS)
    (hkeysO : ValidMatMulKeys P ℓ hr s keysO) (hdiagsO : ValidMatMulDiags P ℓ hr ε_diag diagsO)
    (c : ℝ)
    (ct_Q : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3)))
    (ct_K ct_V : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)))
    (v_Q v_K v_V : Negacyclic ℤ (2 ^ m)) (Q K V : Matrix (Fin r) (Fin r) ℝ)
    (hph_Q : 0 < r → ct_Q.phase (castPoly s) = castPoly v_Q)
    (hph_K : 0 < r → ct_K.phase (castPoly s) = castPoly v_K)
    (hph_V : 0 < r → ct_V.phase (castPoly s) = castPoly v_V)
    (hM_Q : ∀ i j : Fin r, |Q i j| ≤ M_Q) (hM_K : ∀ i j : Fin r, |K i j| ≤ M_K)
    (hM_V : ∀ i j : Fin r, |V i j| ≤ M_V)
    (hE_Q : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_Q j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3) : ℂ) *
          ((matToVec Q ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_Q)
    (hE_K : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_K j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) : ℂ) *
          ((matToVec K ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_K)
    (hE_V : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_V j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) : ℂ) *
          ((matToVec V ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_V)
    (hB : ∀ i j : Fin r, |((1 / Real.sqrt r) • (Q * K.transpose)) i j - c| ≤ B)
    (hM_y : r_inv ≠ 0 → ∀ i : Fin r,
      |1 - ∑ k : Fin r,
        expApprox r_exp (((1 / Real.sqrt r) • (Q * K.transpose)) i k - c)| ≤ M_y) :
    let S := Matrix.of fun i j => ((1 / Real.sqrt r) • (Q * K.transpose)) i j - c
    let W_app := rowSoftmaxApprox r_exp r_inv S
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSelfAttention P hr rlk r_exp r_inv ℓ rotK keysS diagsS rotRow keysO diagsO c
        ct_Q ct_K ct_V).phase (castPoly s) = castPoly v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * ((matToVec (W_app * V) ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
          ckksSelfAttentionErr P r r_exp r_inv ℓ M_Q M_K M_V E_Q E_K E_V B M_y ε_diag := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨centerLiftPoly ((ckksSelfAttention P hr rlk r_exp r_inv ℓ rotK keysS diagsS rotRow keysO
        diagsO c ct_Q ct_K ct_V).phase (castPoly s)),
      (castPoly_centerLiftPoly _).symm, fun j => ((finCongr hr).symm j).elim0⟩
  let ℓ_W := ℓ + 3
  let ℓ_S := ℓ_W + 1 + r_inv + 1 + r_exp + 1
  let ℓ_Q := ℓ_S + 3
  let α : ℝ := 1 / Real.sqrt r
  let Q_C : Matrix (Fin r) (Fin r) ℂ := Q.map Complex.ofRealHom
  let K_C : Matrix (Fin r) (Fin r) ℂ := K.map Complex.ofRealHom
  let V_C : Matrix (Fin r) (Fin r) ℂ := V.map Complex.ofRealHom
  let S_raw : Matrix (Fin r) (Fin r) ℝ := α • (Q * K.transpose)
  let S_sh : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => S_raw i j - c
  let W_app : Matrix (Fin r) (Fin r) ℝ := rowSoftmaxApprox r_exp r_inv S_sh
  obtain ⟨v_KT, hph_KT, hE_KT⟩ := ckksMatTranspose_phase_and_error_le P ℓ_Q hr s
    (fun _ => (hrlk hr_pos).secret_le) rotK hrkK α ct_K v_K K_C hph_K
    (fun i j => by simpa [K_C] using hM_K i j)
    (fun j => by simpa [K_C, matToVec, Matrix.vec] using hE_K j)
  obtain ⟨v_S, hph_S, hE_S⟩ := ckksMatMul_phase_and_error_le P ℓ_S hr s keysS diagsS hkeysS hdiagsS
    ct_Q _ v_Q v_KT Q_C ((α : ℂ) • K_C.transpose) hph_Q (fun _ => hph_KT)
    (fun i j => by simpa [Q_C] using hM_Q i j)
    (fun i j => by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ α), Matrix.transpose_apply, K_C, Matrix.map_apply,
        Complex.ofRealHom_eq_coe]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hM_K j i)
        (by positivity))
    (fun j => by simpa [Q_C, matToVec, Matrix.vec] using hE_Q j) hE_KT
  have hS_eq : Q_C * ((α : ℂ) • K_C.transpose) = S_raw.map Complex.ofRealHom := by
    ext i j
    simp [S_raw, Q_C, K_C, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  obtain ⟨v_W, hph_W, hE_W⟩ := ckksRowSoftmax_phase_and_error_le P hr hrlk rotRow hrkRow c
    _ v_S S_raw hB hM_y (fun _ => hph_S) (fun j => by
      simpa only [hS_eq, matToVec, Matrix.vec, Function.comp_apply, Matrix.transpose_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, ℓ_S, ℓ_W] using hE_S j)
  have hlev : ℓ_Q + 1 = ℓ_W + (r_inv + r_exp + 7) := by omega
  obtain ⟨hph_Vc, hE_Vc⟩ := phase_cast_level P hlev (hph_V hr_pos) hE_V
  obtain ⟨v_Vd, hph_Vd, hE_Vd⟩ := ckksDropLevels_phase_and_error_le P (r_inv + r_exp + 7) ℓ_W
    (fun _ => (hrlk hr_pos).secret_le) (congrArg P.q hlev ▸ ct_V) v_V
    (fun j => matToVec V ((finCongr hr).symm j))
    (fun _ j => by
      obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [← heq, matToVec_finProdFinEquiv] using hM_V i₀ j₀) hph_Vc hE_Vc
  have hM_W i j : ‖(W_app.map Complex.ofRealHom) i j‖ ≤
      Real.exp B * ∏ k : Fin r_inv, (1 + M_y ^ (2 ^ k.val)) := by
    simpa only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
      using abs_rowSoftmaxApprox_le S_raw c hB hM_y i j
  obtain ⟨v', hph', hE'⟩ := ckksMatMul_phase_and_error_le P ℓ hr s keysO diagsO hkeysO hdiagsO
    _ _ v_W v_Vd (W_app.map Complex.ofRealHom) V_C (fun _ => hph_W) (fun _ => hph_Vd) hM_W
    (fun i j => by simpa [V_C] using hM_V i j)
    (fun j => by simpa [W_app, S_sh, S_raw, matToVec, Matrix.vec] using hE_W j)
    (fun j => by simpa [V_C, matToVec, Matrix.vec] using hE_Vd j)
  have hWV_eq : W_app.map Complex.ofRealHom * V_C = (W_app * V).map Complex.ofRealHom := by
    ext i j
    simp [V_C, Matrix.mul_apply]
  exact ⟨v', hph', fun j => by
    simpa only [hWV_eq, matToVec, Matrix.vec, Function.comp_apply, Matrix.transpose_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, ckksSelfAttentionErr,
      W_app, S_sh, S_raw, α, ℓ_Q, ℓ_S, ℓ_W] using hE' j⟩

private theorem abs_rowSoftmaxApprox_mul_sub_exactAttention_le {r r_exp r_inv : ℕ}
    (Q K V : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) {M_V E_W : ℝ}
    (hM_V : ∀ i j : Fin r, |V i j| ≤ M_V)
    (hlow : ∀ i j : Fin r, -(2 ^ r_exp : ℝ) ≤ ((1 / Real.sqrt r) • (Q * K.transpose)) i j - c)
    (hEW : ∀ i k : Fin r,
      let row : Fin r → ℝ := fun t => ((1 / Real.sqrt r) • (Q * K.transpose)) i t - c
      expApprox r_exp (row k) *
          (|1 - ∑ t : Fin r, expApprox r_exp (row t)| ^ (2 ^ r_inv) /
            ∑ t : Fin r, expApprox r_exp (row t)) +
        (∑ t : Fin r, (row t ^ 2 / 2 ^ r_exp) * Real.exp (row t)) /
          ∑ t : Fin r, Real.exp (row t) ≤ E_W)
    (i j : Fin r) :
    let S_sh := Matrix.of fun a b => ((1 / Real.sqrt r) • (Q * K.transpose)) a b - c
    |(rowSoftmaxApprox r_exp r_inv S_sh * V) i j - exactAttention Q K V i j| ≤
      (r : ℝ) * E_W * M_V := by
  let S_raw := (1 / Real.sqrt r) • (Q * K.transpose)
  let S_sh := Matrix.of fun a b => S_raw a b - c
  have hrow_err (k : Fin r) :
      |rowSoftmaxApprox r_exp r_inv S_sh i k - exactRowSoftmax S_raw i k| ≤ E_W := by
    have h := abs_softmaxApprox_sub_softmax_le (r_exp := r_exp) (r_inv := r_inv)
      (fun t => S_raw i t - c) k (hlow i)
    rw [softmax_sub_const (S_raw i) c k] at h
    exact h.trans (hEW i k)
  simp only [exactAttention, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin r, |(rowSoftmaxApprox r_exp r_inv S_sh i k * V k j) -
        (exactRowSoftmax S_raw i k * V k j)|
      ≤ ∑ _k : Fin r, E_W * M_V := Finset.sum_le_sum fun k _ => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hrow_err k) (hM_V k j) (abs_nonneg _)
          ((abs_nonneg _).trans (hrow_err k))
    _ = (r : ℝ) * E_W * M_V := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- End-to-end approximate decryption error bound for `ckksSelfAttention` against
`exactAttention Q K V i j`: combines homomorphic error (`ckksSelfAttentionErr / P.Δ ℓ`) with the
analytic row-softmax error `r * E_W * M_V`. -/
theorem decrypt_ckksSelfAttention_error_le {m r r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s rlk)
    (rotK : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
      (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)))
    (hrkK : ∀ δ ∈ castDiags hr (transposeDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotK δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (keysS : MatMulKeys P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1)) (diagsS : MatMulDiags m r)
    (keysO : MatMulKeys P ℓ) (diagsO : MatMulDiags m r)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1)))
    (hrkRow : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    {ε_diag M_Q M_K M_V E_Q E_K E_V B M_y E_W : ℝ}
    (hkeysS : ValidMatMulKeys P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1) hr s keysS)
    (hdiagsS : ValidMatMulDiags P (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1) hr ε_diag diagsS)
    (hkeysO : ValidMatMulKeys P ℓ hr s keysO) (hdiagsO : ValidMatMulDiags P ℓ hr ε_diag diagsO)
    (c : ℝ)
    (ct_Q : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3)))
    (ct_K ct_V : Ciphertext (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1)))
    (v_Q v_K v_V : Negacyclic ℤ (2 ^ m)) (Q K V : Matrix (Fin r) (Fin r) ℝ)
    (hph_Q : ct_Q.phase (castPoly s) = castPoly v_Q)
    (hph_K : ct_K.phase (castPoly s) = castPoly v_K)
    (hph_V : ct_V.phase (castPoly s) = castPoly v_V)
    (hM_Q : ∀ i j : Fin r, |Q i j| ≤ M_Q) (hM_K : ∀ i j : Fin r, |K i j| ≤ M_K)
    (hM_V : ∀ i j : Fin r, |V i j| ≤ M_V)
    (hE_Q : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_Q j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3) : ℂ) *
          ((matToVec Q ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_Q)
    (hE_K : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_K j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) : ℂ) *
          ((matToVec K ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_K)
    (hE_V : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_V j -
        (P.Δ (ℓ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) : ℂ) *
          ((matToVec V ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_V)
    (hB : ∀ i j : Fin r, |((1 / Real.sqrt r) • (Q * K.transpose)) i j - c| ≤ B)
    (hlow : ∀ i j : Fin r, -(2 ^ r_exp : ℝ) ≤ ((1 / Real.sqrt r) • (Q * K.transpose)) i j - c)
    (hM_y : r_inv ≠ 0 → ∀ i : Fin r,
      |1 - ∑ k : Fin r,
        expApprox r_exp (((1 / Real.sqrt r) • (Q * K.transpose)) i k - c)| ≤ M_y)
    (hEW : ∀ i k : Fin r,
      let row : Fin r → ℝ := fun t => ((1 / Real.sqrt r) • (Q * K.transpose)) i t - c
      expApprox r_exp (row k) *
          (|1 - ∑ t : Fin r, expApprox r_exp (row t)| ^ (2 ^ r_inv) /
            ∑ t : Fin r, expApprox r_exp (row t)) +
        (∑ t : Fin r, (row t ^ 2 / 2 ^ r_exp) * Real.exp (row t)) /
          ∑ t : Fin r, Real.exp (row t) ≤ E_W)
    (hnowrap : P.Δ ℓ * ((r : ℝ) * (Real.exp B * (∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) * M_V))
      + ckksSelfAttentionErr P r r_exp r_inv ℓ M_Q M_K M_V E_Q E_K E_V B M_y ε_diag <
      (P.q ℓ : ℝ) / 2)
    (i j : Fin r) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s)
        (ckksSelfAttention P hr rlk r_exp r_inv ℓ rotK keysS diagsS rotRow keysO diagsO c
          ct_Q ct_K ct_V) (finCongr hr (finProdFinEquiv (i, j))) -
      (exactAttention Q K V i j : ℂ)‖ ≤
      ckksSelfAttentionErr P r r_exp r_inv ℓ M_Q M_K M_V E_Q E_K E_V B M_y ε_diag / P.Δ ℓ +
        (r : ℝ) * E_W * M_V := by
  let S_sh := Matrix.of fun a b => ((1 / Real.sqrt r) • (Q * K.transpose)) a b - c
  let W_app := rowSoftmaxApprox r_exp r_inv S_sh
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun h0 => by
    subst h0
    have := Nat.mul_pos i.pos i.pos
    omega
  obtain ⟨v', hph', hE'⟩ := ckksSelfAttention_phase_and_error_le P hr (fun _ => hrlk) rotK hrkK
    keysS diagsS keysO diagsO rotRow hrkRow hkeysS hdiagsS hkeysO hdiagsO c ct_Q ct_K ct_V
    v_Q v_K v_V Q K V (fun _ => hph_Q) (fun _ => hph_K) (fun _ => hph_V) hM_Q hM_K hM_V
    hE_Q hE_K hE_V hB hM_y
  have hM_out (idx : Fin (2 ^ m / 2)) :
      ‖((matToVec (W_app * V) ((finCongr hr).symm idx) : ℝ) : ℂ)‖ ≤
        (r : ℝ) * (Real.exp B * (∏ k : Fin r_inv, (1 + M_y ^ (2 ^ k.val))) * M_V) := by
    obtain ⟨⟨a, b⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm idx)
    rw [← heq, matToVec_finProdFinEquiv, Complex.norm_real, Real.norm_eq_abs, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin r, |W_app a k * V k b|
        ≤ ∑ _k : Fin r, (Real.exp B * ∏ t : Fin r_inv, (1 + M_y ^ (2 ^ t.val))) * M_V :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            have h1 := abs_rowSoftmaxApprox_le ((1 / Real.sqrt r) • (Q * K.transpose)) c hB hM_y
              a k
            exact mul_le_mul h1 (hM_V k b) (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = (r : ℝ) * (Real.exp B * (∏ k : Fin r_inv, (1 + M_y ^ (2 ^ k.val))) * M_V) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnw l : |(v'.coeffs l : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v'
      (fun idx => ((matToVec (W_app * V) ((finCongr hr).symm idx) : ℝ) : ℂ)) hM_out hE' l).trans_lt
      hnowrap
  have hdec := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s) _ v' _
    hph' hnw hE' (finCongr hr (finProdFinEquiv (i, j)))
  simp only [Equiv.symm_apply_apply, matToVec_finProdFinEquiv] at hdec
  have hana := abs_rowSoftmaxApprox_mul_sub_exactAttention_le Q K V c hM_V hlow hEW i j
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((W_app * V) i j : ℂ) _).trans (add_le_add hdec ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hana

/-! ### 5. Non-Degenerate and Boundary Witnesses -/

private structure IsWitAttnParams {m : ℕ} (P : LeveledParams m) : Prop where
  q_eq : ∀ k, P.q k = 2 ^ (80 + 40 * k)
  Δ_eq : ∀ k, P.Δ k = (2 : ℝ) ^ 40
  b_eq : P.b = 1
  ksLen_eq : ∀ k, P.ksLen k = 80 + 40 * k
  kskBound_eq : P.kskBound = 1
  secretBound_eq : P.secretBound = 1

private theorem witAttn_q_succ (ℓ : ℕ) :
    ((2 ^ (80 + 40 * (ℓ + 1)) : ℕ) : ℝ) = ((2 ^ (80 + 40 * ℓ) : ℕ) : ℝ) * (2 : ℝ) ^ 40 := by
  rw [show 80 + 40 * (ℓ + 1) = (80 + 40 * ℓ) + 40 by omega, pow_add]
  push_cast
  norm_num

private theorem IsWitAttnParams.q_div {m : ℕ} {P : LeveledParams m} (hP : IsWitAttnParams P)
    (ℓ : ℕ) : (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) = 1 / (2 : ℝ) ^ 40 := by
  rw [hP.q_eq, hP.q_eq, witAttn_q_succ]
  field_simp [show ((2 ^ (80 + 40 * ℓ) : ℕ) : ℝ) ≠ 0 by positivity]

private theorem witAttn_sqrt2_bounds : (7 / 10 : ℝ) < 1 / Real.sqrt 2 ∧
    1 / Real.sqrt 2 < (71 / 100 : ℝ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : Real.sqrt 2 < (10 / 7 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hhi : (100 / 71 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ⟨(lt_div_iff₀ hs2).mpr (by linarith), (div_lt_iff₀ hs2).mpr (by linarith)⟩

private theorem witAttn_scores_bounds :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 0], ![1 / 2, 1 / 2]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, -1]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (Q * K.transpose)
    (∀ i j : Fin 2, |S i j - 3 / 5| ≤ 1) ∧
    (∀ i j : Fin 2, -(2 ^ 2 : ℝ) ≤ S i j - 3 / 5) ∧
    (∀ i : Fin 2, 1 ≤ ∑ k : Fin 2, expApprox 2 (S i k - 3 / 5)) ∧
    (∀ i : Fin 2, |1 - ∑ k : Fin 2, expApprox 2 (S i k - 3 / 5)| ≤ 1 / 2) := by
  intro Q K S
  obtain ⟨hlo, hhi⟩ := witAttn_sqrt2_bounds
  have hS_at (i j : Fin 2) :
      S i j = (1 / Real.sqrt 2) * (Q i 0 * K j 0 + Q i 1 * K j 1) := by
    change (1 / Real.sqrt 2) * ∑ k : Fin 2, Q i k * K j k = _
    rw [Fin.sum_univ_two]
  have hS00 : S 0 0 = (1 / 2) * (1 / Real.sqrt 2) := by
    rw [hS_at]
    norm_num [Q, K]
    ring
  have hS01 : S 0 1 = 0 := by
    rw [hS_at]
    norm_num [Q, K]
  have hS10 : S 1 0 = 1 / Real.sqrt 2 := by
    rw [hS_at]
    norm_num [Q, K]
  have hS11 : S 1 1 = -(1 / 2) * (1 / Real.sqrt 2) := by
    rw [hS_at]
    norm_num [Q, K]
    ring
  have hB : ∀ i j : Fin 2, |S i j - 3 / 5| ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hS00, hS01, hS10, hS11,
      abs_le] <;> constructor <;> linarith
  have hlow : ∀ i j : Fin 2, -(2 ^ 2 : ℝ) ≤ S i j - 3 / 5 := fun i j => by
    have := (abs_le.mp (hB i j)).1
    norm_num
    linarith
  have hpow4_lo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 :=
    pow_le_pow_left₀ ha hab 4
  have hSa0 : 1 ≤ ∑ k : Fin 2, expApprox 2 (S 0 k - 3 / 5) ∧
      ∑ k : Fin 2, expApprox 2 (S 0 k - 3 / 5) ≤ 3 / 2 := by
    rw [Fin.sum_univ_two, hS00, hS01]
    simp only [expApprox]
    have hp1 := hpow4_lo (by norm_num) (by linarith :
      1 + ((1 / 2) * (7 / 10) - 3 / 5) / 4 ≤ 1 + ((1 / 2) * (1 / Real.sqrt 2) - 3 / 5) / 4)
    have hp2 := hpow4_lo (by linarith) (by linarith :
      1 + ((1 / 2) * (1 / Real.sqrt 2) - 3 / 5) / 4 ≤ 1 + ((1 / 2) * (71 / 100) - 3 / 5) / 4)
    constructor <;> norm_num at hp1 hp2 ⊢ <;> linarith
  have hSa1 : 1 ≤ ∑ k : Fin 2, expApprox 2 (S 1 k - 3 / 5) ∧
      ∑ k : Fin 2, expApprox 2 (S 1 k - 3 / 5) ≤ 3 / 2 := by
    rw [Fin.sum_univ_two, hS10, hS11]
    simp only [expApprox]
    have hp1l := hpow4_lo (by norm_num) (by linarith :
      1 + (7 / 10 - 3 / 5) / 4 ≤ 1 + (1 / Real.sqrt 2 - 3 / 5) / 4)
    have hp1u := hpow4_lo (by linarith) (by linarith :
      1 + (1 / Real.sqrt 2 - 3 / 5) / 4 ≤ 1 + (71 / 100 - 3 / 5) / 4)
    have hp2l := hpow4_lo (by norm_num) (by linarith :
      1 + (-(1 / 2) * (71 / 100) - 3 / 5) / 4 ≤ 1 + (-(1 / 2) * (1 / Real.sqrt 2) - 3 / 5) / 4)
    have hp2u := hpow4_lo (by linarith) (by linarith :
      1 + (-(1 / 2) * (1 / Real.sqrt 2) - 3 / 5) / 4 ≤ 1 + (-(1 / 2) * (7 / 10) - 3 / 5) / 4)
    constructor <;> norm_num at hp1l hp1u hp2l hp2u ⊢ <;> linarith
  refine ⟨hB, hlow, fun i => match i with | ⟨0, _⟩ => hSa0.1 | ⟨1, _⟩ => hSa1.1, fun i => ?_⟩
  fin_cases i
  · change |1 - ∑ k : Fin 2, expApprox 2 (S 0 k - 3 / 5)| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [hSa0.1, hSa0.2], by linarith [hSa0.1, hSa0.2]⟩
  · change |1 - ∑ k : Fin 2, expApprox 2 (S 1 k - 3 / 5)| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [hSa1.1, hSa1.2], by linarith [hSa1.1, hSa1.2]⟩

private theorem witAttn_ks_le {k : ℕ} (hk : k ≤ 13) :
    (8 : ℝ) * (80 + 40 * ((k : ℝ) + 1)) * 8 ≤ 40960 := by
  have hks : (k : ℝ) ≤ 13 := by exact_mod_cast hk
  linarith

private theorem witAttn_sparse_bounds {P : LeveledParams 3} (hP : IsWitAttnParams P) (k : ℕ)
    (hk : k ≤ 13) {card : ℕ} {M_row M_z E_in ε_diag E_hi : ℝ}
    (hMr : 0 ≤ M_row) (hMz : 0 ≤ M_z) (hE : 0 ≤ E_in) (hε_nn : 0 ≤ ε_diag) (hε_hi : ε_diag ≤ 4)
    (hbd : M_row * (E_in + 40960) + (card : ℝ) * 4 * (M_z + (E_in + 40960) / 1099511627776) + 36 ≤
      E_hi) :
    0 ≤ sparseDiagLinearRescaleErr 3 (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1))
        P.kskBound P.secretBound card (P.Δ (k + 1)) M_row M_z E_in ε_diag ∧
      sparseDiagLinearRescaleErr 3 (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1))
        P.kskBound P.secretBound card (P.Δ (k + 1)) M_row M_z E_in ε_diag ≤ E_hi := by
  dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr, rescaleNoiseOfBound]
  rw [hP.q_div k, hP.b_eq, hP.ksLen_eq, hP.kskBound_eq, hP.secretBound_eq, hP.Δ_eq]
  have hks_nn : (0 : ℝ) ≤ (2 ^ 1 - 1 : ℕ) := Nat.cast_nonneg _
  refine ⟨by positivity, ?_⟩
  have hks' := witAttn_ks_le hk
  have hterm1 := mul_le_mul_of_nonneg_left (add_le_add_left hks' E_in) hMr
  have hterm2 := mul_le_mul (mul_le_mul_of_nonneg_left hε_hi (Nat.cast_nonneg card))
    (add_le_add_left (add_le_add_left hks' E_in) ((2 : ℝ) ^ 40 * M_z))
    (by positivity) (by positivity)
  norm_num at hbd hterm1 hterm2 ⊢
  nlinarith

private theorem witAttn_mul_bounds {P : LeveledParams 3} (hP : IsWitAttnParams P) (k : ℕ)
    (hk : k ≤ 13) {M1 M2 E1 E2 E_hi : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hbd : M1 * E2 + M2 * E1 + (E1 * E2 + 40960) / 1099511627776 + 36 ≤ E_hi) :
    0 ≤ mulRescaleErr P k M1 M2 E1 E2 ∧ mulRescaleErr P k M1 M2 E1 E2 ≤ E_hi := by
  dsimp only [mulRescaleErr, rescaleNoise]
  rw [hP.q_div k, hP.b_eq, hP.ksLen_eq, hP.kskBound_eq, hP.secretBound_eq, hP.Δ_eq]
  have hks' := witAttn_ks_le hk
  refine ⟨by positivity, ?_⟩
  norm_num at hbd ⊢
  linarith

private theorem witAttn_drop_bounds {P : LeveledParams 3} (hP : IsWitAttnParams P) (steps : ℕ)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hroom : E + (steps : ℝ) * (M + 100) ≤ 1099511627776) (k : ℕ) :
    0 ≤ dropLevelsErr P M steps k E ∧
      dropLevelsErr P M steps k E ≤ E + (steps : ℝ) * (M + 100) := by
  induction steps generalizing E with
  | zero => exact ⟨by simpa [dropLevelsErr] using hE, by simp [dropLevelsErr]⟩
  | succ s ih =>
    have hE_le : E ≤ 1099511627776 := by
      have : 0 ≤ ((s + 1 : ℕ) : ℝ) * (M + 100) := by positivity
      linarith
    have hd_bd : 0 ≤ dropErr P (k + s) M E ∧ dropErr P (k + s) M E ≤ E + (M + 100) := by
      dsimp only [dropErr, rescaleNoise]
      rw [hP.q_div (k + s), hP.secretBound_eq, hP.Δ_eq]
      refine ⟨by positivity, ?_⟩
      norm_num at hE_le ⊢
      linarith
    have hrec := ih hd_bd.1 (by
      push_cast at hroom ⊢
      linarith)
    exact ⟨hrec.1, hrec.2.trans (by
      push_cast
      linarith)⟩

private theorem witAttn_matmul_bounds {P : LeveledParams 3} (hP : IsWitAttnParams P) (k : ℕ)
    (hk : k ≤ 11) {M1 M2 E1 E2 E_m0 E_m1 E_hi : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (h0a : E1 + 40960 + 12 * (M1 + (E1 + 40960) / 1099511627776) + 36 ≤ E_m0)
    (h0b : E2 + 40960 + 12 * (M2 + (E2 + 40960) / 1099511627776) + 36 ≤ E_m0)
    (h1a : E_m0 + 40960 + 12 * (M1 + (E_m0 + 40960) / 1099511627776) + 36 ≤ E_m1)
    (h1b : E_m0 + 40960 + 12 * (M2 + (E_m0 + 40960) / 1099511627776) + 36 ≤ E_m1)
    (hm : 2 * (M1 * E_m1 + M2 * E_m1 + (E_m1 * E_m1 + 40960) / 1099511627776 + 36) ≤ E_hi) :
    0 ≤ ckksMatMulErr P k 2 M1 M2 E1 E2 4 ∧ ckksMatMulErr P k 2 M1 M2 E1 E2 4 ≤ E_hi := by
  let stepErr (j card : ℕ) (M E : ℝ) := sparseDiagLinearRescaleErr 3 (P.q (j + 1)) (P.q j) P.b
    (P.ksLen (j + 1)) P.kskBound P.secretBound card (P.Δ (j + 1)) 1 M E 4
  have hstep (j card : ℕ) (hj : j ≤ 13) (hc : card ≤ 3) {M E E_hi' : ℝ}
      (hM : 0 ≤ M) (hE : 0 ≤ E)
      (hb : E + 40960 + 12 * (M + (E + 40960) / 1099511627776) + 36 ≤ E_hi') :
      0 ≤ stepErr j card M E ∧ stepErr j card M E ≤ E_hi' :=
    witAttn_sparse_bounds hP j hj (by norm_num) hM hE (by norm_num) (by norm_num) (by
      have hc' : (card : ℝ) ≤ 3 := by exact_mod_cast hc
      have : 0 ≤ M + (E + 40960) / 1099511627776 := by positivity
      nlinarith)
  have hbump {M a b c : ℝ} (hab : a ≤ b)
      (hbc : b + 40960 + 12 * (M + (b + 40960) / 1099511627776) + 36 ≤ c) :
      a + 40960 + 12 * (M + (a + 40960) / 1099511627776) + 36 ≤ c := by
    linarith [hab, hbc]
  let E_A0 := stepErr (k + 2) 3 M1 E1
  let E_B0 := stepErr (k + 2) 2 M2 E2
  let E_A1 := stepErr (k + 1) 2 M1 E_A0
  let E_B1 := stepErr (k + 1) 1 M2 E_B0
  obtain ⟨hA0_nn, hA0⟩ := hstep (k + 2) 3 (by omega) (by decide) hM1 hE1 h0a
  obtain ⟨hB0_nn, hB0⟩ := hstep (k + 2) 2 (by omega) (by decide) hM2 hE2 h0b
  obtain ⟨hA1_nn, hA1⟩ := hstep (k + 1) 2 (by omega) (by decide) hM1 hA0_nn (hbump hA0 h1a)
  obtain ⟨hB1_nn, hB1⟩ := hstep (k + 1) 1 (by omega) (by decide) hM2 hB0_nn (hbump hB0 h1b)
  have hmul := witAttn_mul_bounds hP k (by omega) hM1 hM2 hA1_nn hB1_nn (E_hi := E_hi / 2) (by
    nlinarith [mul_le_mul_of_nonneg_left hB1 hM1, mul_le_mul_of_nonneg_left hA1 hM2,
      mul_le_mul hA1 hB1 hB1_nn (hA1_nn.trans hA1), hm])
  have hgoal : 0 ≤ (2 : ℝ) * mulRescaleErr P k M1 M2 E_A1 E_B1 ∧
      (2 : ℝ) * mulRescaleErr P k M1 M2 E_A1 E_B1 ≤ E_hi :=
    ⟨by linarith [hmul.1], by linarith [hmul.2]⟩
  dsimp only [ckksMatMulErr]
  rw [min_self]
  simpa only [E_A1, E_B1, E_A0, E_B0, stepErr, hP.b_eq, hP.kskBound_eq, hP.secretBound_eq,
    Nat.cast_ofNat, Nat.add_assoc, Nat.reduceAdd] using hgoal

private theorem witAttn_w1_stage_s {P : LeveledParams 3} (hP : IsWitAttnParams P) :
    let E_KT := ckksMatTransposeErr P 13 2 (1 / Real.sqrt 2) 1 12
    let E_S := ckksMatMulErr P 10 2 (1 / 2) (1 / Real.sqrt 2 * 1) 12 E_KT 4
    0 ≤ E_S ∧ E_S ≤ 500000 := by
  intro E_KT E_S
  have hα_hi : 1 / Real.sqrt 2 ≤ 1 := by linarith [witAttn_sqrt2_bounds.2]
  have hα_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hKT : 0 ≤ E_KT ∧ E_KT ≤ 50000 := by
    dsimp only [E_KT, ckksMatTransposeErr]
    rw [ite_eq_left (by decide : 1 < 2), abs_of_nonneg hα_nn]
    exact witAttn_sparse_bounds hP 13 (by decide) hα_nn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by nlinarith)
  exact witAttn_matmul_bounds hP 10 (by decide) (E_m0 := 100000) (E_m1 := 150000) (by norm_num)
    (by positivity) (by norm_num) hKT.1 (by norm_num) (by nlinarith [hKT.2]) (by norm_num)
    (by nlinarith) (by nlinarith)

private theorem witAttn_w1_stage_exp {P : LeveledParams 3} (hP : IsWitAttnParams P) {E_S : ℝ}
    (hS_nn : 0 ≤ E_S) (hS_hi : E_S ≤ 500000) :
    0 ≤ ckksExpErr P 2 7 1 (E_S + 1 / 2) ∧ ckksExpErr P 2 7 1 (E_S + 1 / 2) ≤ 1050000 := by
  have hbase : 0 ≤ expBaseErr P 2 7 1 (E_S + 1 / 2) ∧
      expBaseErr P 2 7 1 (E_S + 1 / 2) ≤ 130000 := by
    dsimp only [expBaseErr, linCombErr, rescaleNoise]
    rw [Fin.sum_univ_one, hP.q_div 9, hP.secretBound_eq, hP.Δ_eq]
    refine ⟨by positivity, ?_⟩
    norm_num
    linarith
  have hr1 := witAttn_mul_bounds hP (7 + 1) (by decide) (M1 := 1 + 1 / 2 ^ 2) (M2 := 1 + 1 / 2 ^ 2)
    (by norm_num) (by norm_num) hbase.1 hbase.1 (E_hi := 330000) (by nlinarith [hbase.2])
  dsimp only [ckksExpErr, repeatSquareErr]
  exact witAttn_mul_bounds hP 7 (by decide) (M1 := (1 + 1 / 2 ^ 2) ^ 2)
    (M2 := (1 + 1 / 2 ^ 2) ^ 2) (by norm_num) (by norm_num) hr1.1 hr1.1 (E_hi := 1050000)
    (by nlinarith [hr1.2])

private theorem witAttn_w1_stage_w {P : LeveledParams 3} (hP : IsWitAttnParams P) {E_S : ℝ}
    (hS_nn : 0 ≤ E_S) (hS_hi : E_S ≤ 500000) :
    0 ≤ ckksRowSoftmaxErr P 2 2 2 3 1 (1 / 2) E_S ∧
      ckksRowSoftmaxErr P 2 2 2 3 1 (1 / 2) E_S ≤ 22000000 := by
  have he_hi : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  obtain ⟨hEe_nn, hEe⟩ := witAttn_w1_stage_exp hP hS_nn hS_hi
  have hEa_bd := witAttn_drop_bounds hP 3 he_nn hEe_nn (by linarith) 4
  have hEa : dropLevelsErr P (Real.exp 1) 3 4 (ckksExpErr P 2 7 1 (E_S + 1 / 2)) ≤ 1051000 :=
    hEa_bd.2.trans (by linarith)
  let E_b := sparseDiagLinearRescaleErr 3 (P.q (6 + 1)) (P.q 6) P.b (P.ksLen (6 + 1))
    P.kskBound P.secretBound 3 (P.Δ (6 + 1)) 2 (Real.exp 1) (ckksExpErr P 2 7 1 (E_S + 1 / 2)) 4
  have hEb : 0 ≤ E_b ∧ E_b ≤ 2250000 := witAttn_sparse_bounds hP 6 (by decide) (card := 3)
    (by norm_num) he_nn hEe_nn (by norm_num) (by norm_num) (by linarith)
  have hP1 := witAttn_mul_bounds hP 5 (by decide) (M1 := 1) (M2 := 3 / 2) (E1 := 1 / 2)
    (E2 := 1 / 2 + (1 / 2 + E_b)) (by norm_num) (by norm_num) (by norm_num) (by linarith [hEb.1])
    (E_hi := 2300000) (by linarith [hEb.1, hEb.2])
  have hY1 := witAttn_mul_bounds hP 5 (by decide) (M1 := 1 / 2) (M2 := 1 / 2) (E1 := 1 / 2 + E_b)
    (E2 := 1 / 2 + E_b) (by norm_num) (by norm_num) (by linarith [hEb.1]) (by linarith [hEb.1])
    (E_hi := 2300000) (by nlinarith [hEb.1, hEb.2])
  let P1 := mulRescaleErr P 5 1 (3 / 2) (1 / 2) (1 / 2 + (1 / 2 + E_b))
  let Y1 := mulRescaleErr P 5 (1 / 2) (1 / 2) (1 / 2 + E_b) (1 / 2 + E_b)
  have hInv := witAttn_mul_bounds hP 4 (by decide) (M1 := 3 / 2) (M2 := 5 / 4) (E1 := P1)
    (E2 := 1 / 2 + Y1) (by norm_num) (by norm_num) hP1.1 (by linarith [hY1.1]) (E_hi := 6400000)
    (by nlinarith [hP1.1, hY1.1, hP1.2, hY1.2])
  dsimp only [ckksRowSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    ite_eq_left (by decide : 1 < 2)]
  norm_num only
  rw [show P.q 7 = P.q (6 + 1) by congr 1, show P.ksLen 7 = P.ksLen (6 + 1) by congr 1,
    show P.Δ 7 = P.Δ (6 + 1) by congr 1]
  exact witAttn_mul_bounds hP 3 (by decide) (M1 := Real.exp 1) (M2 := 15 / 8)
    (E1 := dropLevelsErr P (Real.exp 1) 3 4 (ckksExpErr P 2 7 1 (E_S + 1 / 2)))
    (E2 := mulRescaleErr P 4 (3 / 2) (5 / 4) P1 (1 / 2 + Y1)) he_nn (by norm_num) hEa_bd.1 hInv.1
    (E_hi := 22000000) (by nlinarith [he_nn, he_hi, hEa_bd.1, hEa, hInv.1, hInv.2])

private theorem witAttn_hom_err_lt {P : LeveledParams 3} (hP : IsWitAttnParams P) :
    let E := ckksSelfAttentionErr P 2 2 2 0 (1 / 2) 1 1 12 12 12 1 (1 / 2) 4
    E / P.Δ 0 < 1 / 1000 := by
  intro E
  obtain ⟨hS_nn, hS_hi⟩ := witAttn_w1_stage_s hP
  obtain ⟨hW_nn, hW_hi⟩ := witAttn_w1_stage_w hP hS_nn hS_hi
  have he_hi : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hVd_bd := witAttn_drop_bounds hP 11 (M := 1) (E := 12) (by norm_num) (by norm_num)
    (by norm_num) 3
  have hVd : dropLevelsErr P 1 11 3 12 ≤ 1200 := hVd_bd.2.trans (by norm_num)
  have hE_hi : E ≤ 3 * 10 ^ 8 := by
    dsimp only [E, ckksSelfAttentionErr]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have hW_hi' : ckksRowSoftmaxErr P 2 2 2 3 1 (1 / 2)
        (ckksMatMulErr P 10 2 (1 / 2) (Real.sqrt 2)⁻¹ 12
          (ckksMatTransposeErr P 13 2 (Real.sqrt 2)⁻¹ 1 12) 4) ≤ 22000000 := by
      simpa only [one_div (Real.sqrt 2), mul_one] using hW_hi
    exact (witAttn_matmul_bounds hP 0 (by decide) (E_m0 := 22100000) (E_m1 := 22200000)
      (by positivity) (by norm_num) hW_nn hVd_bd.1 (by nlinarith [hW_hi']) (by linarith)
      (by linarith) (by norm_num) (by linarith)).2
  rw [div_lt_iff₀ (P.Δ_pos 0), hP.Δ_eq]
  norm_num at hE_hi ⊢
  linarith

private theorem witAttn_w1_ew :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 0], ![1 / 2, 1 / 2]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, -1]]
    ∀ i k : Fin 2,
      let row : Fin 2 → ℝ := fun t => ((1 / Real.sqrt 2) • (Q * K.transpose)) i t - 3 / 5
      expApprox 2 (row k) *
          (|1 - ∑ t : Fin 2, expApprox 2 (row t)| ^ (2 ^ 2) /
            ∑ t : Fin 2, expApprox 2 (row t)) +
        (∑ t : Fin 2, (row t ^ 2 / 2 ^ 2) * Real.exp (row t)) /
          ∑ t : Fin 2, Real.exp (row t) ≤ 41 / 100 := by
  intro Q K i k row
  obtain ⟨hB, _, hSa1, hMy⟩ := witAttn_scores_bounds
  have hB' : ∀ t : Fin 2, |row t| ≤ 1 := fun t => hB i t
  have ht1 : expApprox 2 (row k) *
      (|1 - ∑ t : Fin 2, expApprox 2 (row t)| ^ (2 ^ 2) /
        ∑ t : Fin 2, expApprox 2 (row t)) ≤ 16 / 100 := by
    have h1 : expApprox 2 (row k) ≤ 625 / 256 := by
      have hk := abs_le.mp (hB' k)
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + row k / 4)
        (by linarith : 1 + row k / 4 ≤ 5 / 4) 4
      dsimp only [expApprox]
      norm_num at this ⊢
      linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hMy i) 4
    have hdiv := (div_le_self (by positivity) (hSa1 i)).trans h2
    exact (mul_le_mul h1 hdiv (div_nonneg (by positivity) (by linarith [hSa1 i]))
      (by norm_num)).trans (by norm_num)
  have hSpos : 0 < ∑ t : Fin 2, Real.exp (row t) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩
  have ht2 : (∑ t : Fin 2, (row t ^ 2 / 2 ^ 2) * Real.exp (row t)) /
      ∑ t : Fin 2, Real.exp (row t) ≤ 1 / 4 := by
    rw [div_le_iff₀ hSpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (by nlinarith [abs_le.mp (hB' t)]) (Real.exp_pos _).le
  linarith

-- W1: Closed non-vacuous `r = 2, m = 3` (`2 × 2` matrices, `4` slots, non-symmetric `Q, K, V`)
-- instantiating `decrypt_ckksSelfAttention_error_le` with `err_total < 1` and `err_hom / Δ < 1e-3`.
private example :
    let P : LeveledParams 3 := {
      q k := 2 ^ (80 + 40 * k)
      q_pos _ := by positivity
      Δ _ := (2 : ℝ) ^ 40
      Δ_pos _ := by positivity
      scale_step ℓ := by
        rw [witAttn_q_succ]
        field_simp [show ((2 ^ (80 + 40 * ℓ) : ℕ) : ℝ) ≠ 0 by positivity]
      b := 1
      ksLen k := 80 + 40 * k
      q_le_gadget _ := by simp
      kskBound := 1
      secretBound := 1
      freshBound := 12 }
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 0], ![1 / 2, 1 / 2]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, -1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let s : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0]
    let aInt : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![3, 5, 7, 11, 13, 17, 19, 23]
    let e : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, -1, 0]
    let rlk (k : ℕ) := kskEncrypt P.b (castPoly (q := P.q k) s) ((castPoly (q := P.q k) s) ^ 2)
      (fun _ => castPoly aInt) (fun _ => e)
    let rotK (δ : Fin (2 ^ 3 / 2)) := kskEncrypt P.b
      (castPoly (q := P.q (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1)) s)
      (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly (q := P.q (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1)) s))
      (fun _ => castPoly aInt) (fun _ => e)
    let rotRow (δ : Fin (2 ^ 3 / 2)) := kskEncrypt P.b
      (castPoly (q := P.q (0 + 3 + 1 + 2 + 1)) s)
      (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (0 + 3 + 1 + 2 + 1)) s))
      (fun _ => castPoly aInt) (fun _ => e)
    let keysS : MatMulKeys P (0 + 3 + 1 + 2 + 1 + 2 + 1) := {
      rotTop δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rotMid δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rlk := rlk _ }
    let keysO : MatMulKeys P 0 := {
      rotTop δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rotMid δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rlk := rlk _ }
    let diagsS := encodeMatMulDiags (m := 3) (by decide) P (0 + 3 + 1 + 2 + 1 + 2 + 1) hr
    let diagsO := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    let ct_Q := encrypt (castPoly (q := P.q (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3)) s) (castPoly aInt)
      (encode (m := 3) (by decide) (P.Δ (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3))
        (fun j => ((matToVec Q ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let ct_K := encrypt (castPoly (q := P.q (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1)) s) (castPoly aInt)
      (encode (m := 3) (by decide) (P.Δ (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1))
        (fun j => ((matToVec K ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let ct_V := encrypt (castPoly (q := P.q (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1)) s) (castPoly aInt)
      (encode (m := 3) (by decide) (P.Δ (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1))
        (fun j => ((matToVec V ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let E := ckksSelfAttentionErr P 2 2 2 0 (1 / 2) 1 1 12 12 12 1 (1 / 2) 4
    E / P.Δ 0 + 2 * (41 / 100) * 1 < 1 ∧
      ∀ i j : Fin 2, ‖decrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) (castPoly s)
        (ckksSelfAttention P hr rlk 2 2 0 rotK keysS diagsS rotRow keysO diagsO (3 / 5)
          ct_Q ct_K ct_V) (finCongr hr (finProdFinEquiv (i, j))) -
        (exactAttention Q K V i j : ℂ)‖ ≤ E / P.Δ 0 + 2 * (41 / 100) * 1 := by
  intro P hr Q K V s aInt e rlk rotK rotRow keysS keysO diagsS diagsO ct_Q ct_K ct_V E
  have hP : IsWitAttnParams P := ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩
  obtain ⟨hB, hlow, _, hMy⟩ := witAttn_scores_bounds
  have hs : ∀ i : Fin (2 ^ 3), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 3), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys s rlk :=
    ⟨hs, fun k => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩
  have hE_lt : E / P.Δ 0 < 1 / 1000 := witAttn_hom_err_lt hP
  have hdiagsS : ValidMatMulDiags P (0 + 3 + 1 + 2 + 1 + 2 + 1) hr 4 diagsS := by
    convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P _ hr using 1
    norm_num
  have hdiagsO : ValidMatMulDiags P 0 hr 4 diagsO := by
    convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr using 1
    norm_num
  have hnw : P.Δ 0 * ((2 : ℝ) * (Real.exp 1 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) * 1))
      + E < (P.q 0 : ℝ) / 2 := by
    have hE_bd : E < P.Δ 0 := by nlinarith [(div_lt_iff₀ (P.Δ_pos 0)).mp hE_lt, P.Δ_pos 0]
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at hE_bd ⊢
    rw [hP.Δ_eq] at hE_bd
    rw [hP.q_eq, hP.Δ_eq]
    norm_num at hE_bd ⊢
    nlinarith
  have hmk : ∀ {q ℓ' : ℕ} [NeZero q] (t : Negacyclic (ZMod q) (2 ^ 3)),
      ∃ e' : Fin ℓ' → Negacyclic ℤ (2 ^ 3),
        IsKSK P.b (castPoly (q := q) s) t
          (kskEncrypt P.b (castPoly (q := q) s) t (fun _ => castPoly aInt) (fun _ => e)) e' ∧
        ∀ j i, |(e' j).coeffs i| ≤ P.kskBound :=
    fun _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩
  have hksS : ValidMatMulKeys P (0 + 3 + 1 + 2 + 1 + 2 + 1) hr s keysS :=
    { secret_le := fun _ => hs
      rotTop_valid := fun _ _ => hmk _
      rotMid_valid := fun _ _ => hmk _
      rlk_valid := fun _ => hrlk.rlk_valid _ }
  have hksO : ValidMatMulKeys P 0 hr s keysO :=
    { secret_le := fun _ => hs
      rotTop_valid := fun _ _ => hmk _
      rotMid_valid := fun _ _ => hmk _
      rlk_valid := fun _ => hrlk.rlk_valid _ }
  refine ⟨by linarith, decrypt_ckksSelfAttention_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0)
    P hr hrlk rotK
    (fun _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩)
    keysS diagsS keysO diagsO rotRow
    (fun _ _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩)
    hksS hdiagsS hksO hdiagsO (3 / 5)
    ct_Q ct_K ct_V _ _ _ Q K V (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (phase_encrypt _ _ _ _)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [Q])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [K])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [V])
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) _ _ e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num))
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) _ _ e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num))
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) _ _ e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num))
    hB hlow (fun _ => hMy) witAttn_w1_ew hnw⟩

-- W2a: Empty `m = 0, r = 0` boundary (`0` active diagonals, `exactAttention Q K V = 0`, and a
-- typecheck confirming `ckksSelfAttention_phase_and_error_le` needs no `hrlk`, rotation keys, or
-- input-phase hypotheses at `r = 0`).
private example (P : LeveledParams 0) (s : Negacyclic ℤ (2 ^ 0))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 0) (P.q k) (P.ksLen k))
    (rotK : Fin 0 → KeySwitchKey (2 ^ 0) (P.q 10) (P.ksLen 10))
    (rotRow : Fin 0 → KeySwitchKey (2 ^ 0) (P.q 5) (P.ksLen 5))
    (keysS : MatMulKeys P 6) (diagsS : MatMulDiags 0 0)
    (keysO : MatMulKeys P 0) (diagsO : MatMulDiags 0 0)
    (hkeysS : ValidMatMulKeys P 6 (r := 0) rfl s keysS)
    (hdiagsS : ValidMatMulDiags P 6 (r := 0) rfl 0 diagsS)
    (hkeysO : ValidMatMulKeys P 0 (r := 0) rfl s keysO)
    (hdiagsO : ValidMatMulDiags P 0 (r := 0) rfl 0 diagsO)
    (ct_Q : Ciphertext (2 ^ 0) (P.q 9)) (ct_K ct_V : Ciphertext (2 ^ 0) (P.q 10))
    (v_Q v_K v_V : Negacyclic ℤ (2 ^ 0)) (Q K V : Matrix (Fin 0) (Fin 0) ℝ) :
    (transposeDiags 0).card = 0 ∧ (sigmaDiags 0).card = 0 ∧ exactAttention Q K V = 0 := by
  have _ := ckksSelfAttention_phase_and_error_le (r := 0) (r_exp := 0) (r_inv := 0) (ℓ := 0)
    (M_Q := 0) (M_K := 0) (M_V := 0) (E_Q := 0) (E_K := 0) (E_V := 0) (B := 0) (M_y := 0)
    P rfl (rlk := rlk) (fun h => absurd h (Nat.lt_irrefl 0)) rotK (fun δ => δ.elim0)
    keysS diagsS keysO diagsO rotRow (fun h => absurd rfl h) hkeysS hdiagsS hkeysO hdiagsO
    0 ct_Q ct_K ct_V v_Q v_K v_V Q K V
    (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun i => i.elim0) (fun h => absurd rfl h)
  exact ⟨by rw [card_transposeDiags], by rw [card_sigmaDiags], Matrix.ext fun i => i.elim0⟩

-- W2b: Rotation-free `m = 1, r = 1, r_inv = 1` boundary with universally quantified arbitrary
-- `badRotK` and `badRotRow` (zero nonzero active rotation keys in `transposeDiags 1 = {0}` and
-- `sigmaDiags 1 = {0}`), instantiating `decrypt_ckksSelfAttention_error_le` at the unique slot
-- against exact target `2`.
private example :
    let P : LeveledParams 1 := {
      q k := 2 ^ (80 + 40 * k)
      q_pos _ := by positivity
      Δ _ := (2 : ℝ) ^ 40
      Δ_pos _ := by positivity
      scale_step ℓ := by
        rw [witAttn_q_succ]
        field_simp [show ((2 ^ (80 + 40 * ℓ) : ℕ) : ℝ) ≠ 0 by positivity]
      b := 1
      ksLen k := 80 + 40 * k
      q_le_gadget _ := by simp
      kskBound := 1
      secretBound := 1
      freshBound := 12 }
    ∀ (badRotK : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) (P.q (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1))
        (P.ksLen (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1)))
      (badRotRow : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) (P.q (0 + 3 + 1 + 1 + 1))
        (P.ksLen (0 + 3 + 1 + 1 + 1))),
    let hr : 1 * 1 = 2 ^ 1 / 2 := rfl
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    let s : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let aInt : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 5]
    let e : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let rlk (k : ℕ) := kskEncrypt P.b (castPoly (q := P.q k) s) ((castPoly (q := P.q k) s) ^ 2)
      (fun _ => castPoly aInt) (fun _ => e)
    let keysS : MatMulKeys P (0 + 3 + 1 + 1 + 1 + 0 + 1) := {
      rotTop δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rotMid δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rlk := rlk _ }
    let keysO : MatMulKeys P 0 := {
      rotTop δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rotMid δ := kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
        (castPoly s)) (fun _ => castPoly aInt) (fun _ => e)
      rlk := rlk _ }
    let diagsS := encodeMatMulDiags (m := 1) (by decide) P (0 + 3 + 1 + 1 + 1 + 0 + 1) hr
    let diagsO := encodeMatMulDiags (m := 1) (by decide) P 0 hr
    let ct_Q := encrypt (castPoly (q := P.q (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3)) s) (castPoly aInt)
      (encode (m := 1) (by decide) (P.Δ (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3))
        (fun j => ((matToVec Q ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let ct_K := encrypt (castPoly (q := P.q (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1)) s) (castPoly aInt)
      (encode (m := 1) (by decide) (P.Δ (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1))
        (fun j => ((matToVec K ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let ct_V := encrypt (castPoly (q := P.q (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1)) s) (castPoly aInt)
      (encode (m := 1) (by decide) (P.Δ (0 + 3 + 1 + 1 + 1 + 0 + 1 + 3 + 1))
        (fun j => ((matToVec V ((finCongr hr).symm j) : ℝ) : ℂ))) e
    let E := ckksSelfAttentionErr P 1 0 1 0 1 1 2 3 3 3 0 0 1
    (transposeDiags 1).card = 1 ∧ E / P.Δ 0 < 1 ∧
      ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly s)
        (ckksSelfAttention P hr rlk 0 1 0 badRotK keysS diagsS badRotRow keysO diagsO 1
          ct_Q ct_K ct_V) (finCongr hr (finProdFinEquiv (0, 0))) - (2 : ℂ)‖ ≤ E / P.Δ 0 := by
  intro P badRotK badRotRow hr Q K V s aInt e rlk keysS keysO diagsS diagsO ct_Q ct_K ct_V E
  have hP : IsWitAttnParams P := ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩
  have hs : ∀ i : Fin (2 ^ 1), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 1), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys s rlk :=
    ⟨hs, fun k => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩
  have hdiags (k : ℕ) : ValidMatMulDiags P k hr 1 (encodeMatMulDiags (m := 1) (by decide) P k hr) :=
    by convert validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P k hr using 1
       norm_num
  have hE_lt : E / P.Δ 0 < 1 := (div_lt_one (P.Δ_pos 0)).mpr (by
    dsimp only [E, ckksSelfAttentionErr, ckksMatMulErr, ckksRowSoftmaxErr, ckksDivErr,
      ckksInvErr, ckksInvLoopErr, ckksMatTransposeErr, ckksExpErr, expBaseErr, repeatSquareErr,
      linCombErr, sparseDiagLinearRescaleErr, sparseDiagLinearErr, mulRescaleErr, rescaleNoise,
      rescaleNoiseOfBound, dropLevelsErr, dropErr]
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, ite_eq_right (by decide : ¬ 1 < 1),
      Nat.add_zero, one_div, mul_one, hP.q_eq, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hP.b_eq, hP.ksLen_eq,
      hP.kskBound_eq, hP.secretBound_eq, hP.Δ_eq]
    norm_num)
  have hnw : P.Δ 0 * ((1 : ℝ) * (Real.exp 0 * (∏ i : Fin 1, (1 + (0 : ℝ) ^ (2 ^ i.val))) * 2))
      + E < (P.q 0 : ℝ) / 2 := by
    have hE_bd := (div_lt_one (P.Δ_pos 0)).mp hE_lt
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, Real.exp_zero, hP.q_eq, hP.Δ_eq]
      at hE_bd ⊢
    norm_num at hE_bd ⊢
    linarith
  have hmk {q ℓ' : ℕ} [NeZero q] (t : Negacyclic (ZMod q) (2 ^ 1)) :
      ∃ e' : Fin ℓ' → Negacyclic ℤ (2 ^ 1),
        IsKSK P.b (castPoly s) t (kskEncrypt P.b (castPoly s) t (fun _ => castPoly aInt)
          (fun _ => e)) e' ∧ ∀ j i, |(e' j).coeffs i| ≤ P.kskBound :=
    ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩
  have hfr {q : ℕ} (μ : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (m := 1) (by decide) (P.Δ q) μ + e) j - (P.Δ q : ℂ) * μ j‖ ≤ 3 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) _ _ e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hdec := decrypt_ckksSelfAttention_error_le (r_exp := 0) (r_inv := 1) (ℓ := 0)
    (M_Q := 1) (M_K := 1) (M_V := 2) (E_Q := 3) (E_K := 3) (E_V := 3) (B := 0) (M_y := 0) (E_W := 0)
    P hr hrlk badRotK (fun δ _ hne => absurd (Nat.lt_one_iff.mp δ.isLt) hne)
    keysS diagsS keysO diagsO badRotRow (fun _ δ _ hne => absurd (Nat.lt_one_iff.mp δ.isLt) hne)
    ⟨fun _ => hs, fun _ _ => hmk _, fun _ _ => hmk _, fun _ => hrlk.rlk_valid _⟩ (hdiags _)
    ⟨fun _ => hs, fun _ _ => hmk _, fun _ _ => hmk _, fun _ => hrlk.rlk_valid _⟩ (hdiags _)
    1 ct_Q ct_K ct_V _ _ _ Q K V
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (fun _ _ => by simp [Q]) (fun _ _ => by simp [K]) (fun _ _ => by simp [V])
    (hfr _) (hfr _) (hfr _)
    (fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Q, K, Matrix.mul_apply])
    (fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Q, K, Matrix.mul_apply])
    (fun _ i => by simp [Subsingleton.elim i 0, Q, K, Matrix.mul_apply, expApprox])
    (fun i k => by
      simp [Subsingleton.elim i 0, Subsingleton.elim k 0, Q, K, Matrix.mul_apply, expApprox])
    (by simpa only [Nat.cast_one] using hnw) 0 0
  have htgt : exactAttention Q K V 0 0 = 2 := by
    simp [exactAttention, exactRowSoftmax, softmax, Q, K, V, Matrix.mul_apply]
  exact ⟨by rw [card_transposeDiags], hE_lt, by
    simpa only [htgt, Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero] using hdec⟩

end Cslib.Crypto.RLWE.CKKS
