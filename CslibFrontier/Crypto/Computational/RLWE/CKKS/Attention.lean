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

1. **Homomorphic scaled matrix transpose (`transposeDiags`, `ckksMatTranspose`,
   `ckksMatTransposeErr`)**: folds `α = 1 / √r` directly into the encoded diagonals of
   matTranspose r (saving one multiplicative level) across at most `2 * r - 1` cyclic diagonals
   (`2 * r - 2` nonzero rotation keys; `0` at `r ≤ 1`).
2. **Homomorphic row-wise sum & row-wise softmax (`rowSoftmaxApprox`, `exactRowSoftmax`,
   `ckksRowSoftmax`, `ckksRowSoftmaxErr`)**: computes all row sums simultaneously using
   rowSumMat r (row `ℓ₁`-norm `r`, sharing the diagonal support-bound set `sigmaDiags r` of
   cardinality `2 * r - 1` with `2 * r - 2` nonzero rotation keys), drops the numerator `r_inv + 1`
   levels, and divides via `ckksDiv` against `Cslib.ForMathlib.softmax`.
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
  are `@[expose]`d so ordinary `module` clients can verify concrete budgets. The shift `c : ℝ` is a
  public plaintext parameter chosen to fit the bounded scores `S`, and `ValidMatMulKeys` still
  requires offset-`0` (`τ₁`) rotation keys even at `r = 1`.
* All error bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds over
  `LeveledParams m`, composing homomorphic error with the analytic `softmaxApprox` bound from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Softmax.lean`. `Q`, `K`, and `V` are taken as
  three independent encrypted inputs; linear projections `X W_Q`, `X W_K`, `X W_V` from a common
  input, probabilistic tail bounds, causal masking, multi-head concatenation, rectangular packing,
  and BSGS hoisting are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.transposeDiags`: diagonal support-bound set (`2 * r - 1` diagonals) for
  `r × r` matrix transpose.
* `Cslib.Crypto.RLWE.CKKS.exactRowSoftmax`, `Cslib.Crypto.RLWE.CKKS.rowSoftmaxApprox`,
  `Cslib.Crypto.RLWE.CKKS.exactAttention`: exact and approximate row-wise softmax and scaled
  dot-product self-attention specifications.
* `Cslib.Crypto.RLWE.CKKS.ckksMatTransposeErr`, `Cslib.Crypto.RLWE.CKKS.ckksMatTranspose`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSumScaled`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmaxErr`, `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmax`,
  `Cslib.Crypto.RLWE.CKKS.ckksSelfAttentionErr`, `Cslib.Crypto.RLWE.CKKS.ckksSelfAttention`:
  leveled CKKS operators and `@[expose]` worst-case error bounds.

## Main results

* `Cslib.Crypto.RLWE.CKKS.card_transposeDiags`: exact cardinality `2 * r - 1` of
  `transposeDiags r`.
* `Cslib.Crypto.RLWE.CKKS.ckksMatTranspose_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSumScaled_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowSoftmax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_rowSoftmaxApprox_le`,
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
  have htr := norm_embedInt_rescale_sub_le (pow_ne_zero m two_ne_zero) (q := q) (q' := q')
    (B_rs := rescaleNoiseOfBound m B_s) (∑ k ∈ S, diagPt k * v_rot k) v' e_rs (M.mulVec z)
    hrs_eq j hE_lin ((hrs_emb j).trans (by
      simp only [rescaleNoiseOfBound]
      nlinarith))
  rw [← hstep] at htr
  exact htr.trans_eq (by
    dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr]
    ring)

/-! ### 2. Homomorphic Scaled `r × r` Matrix Transpose -/

private def transposePerm (r : ℕ) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.2, p.1)

private def matTranspose {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (transposePerm r)

private theorem matTranspose_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matTranspose r).mulVec (matToVec A) (finProdFinEquiv (i, j)) = A.transpose i j := by
  simp [matTranspose, transposePerm]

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
  have h1 : j.val + r * i.val < r * r := (finProdFinEquiv (i, j)).isLt
  have h2 : i.val + r * j.val < r * r := (finProdFinEquiv (j, i)).isLt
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

private theorem matTranspose_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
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

private theorem sparseCastMat_phase_and_error_le {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (hm : 1 ≤ m) (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound)
    (D : Finset (Fin (r * r)))
    (hD_card : D.card = 2 * r - 1)
    (hD_nz : 1 < r → ∃ δ ∈ D, δ.val ≠ 0)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (hrk : ∀ δ ∈ castDiags hr D, δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 1)) s))
          (rotPow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (α : ℝ) (A : Matrix (Fin (r * r)) (Fin (r * r)) ℂ)
    (hdiag : ∀ idx δ : Fin (r * r), δ ∉ D → A idx (idx + δ) = 0)
    {M_row M_x E_in : ℝ} (hrow : ∀ idx : Fin (r * r), ∑ idx', ‖(α : ℂ) * A idx idx'‖ = M_row)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v)
    (hM_x : ∀ j : Fin (2 ^ m / 2), ‖x j‖ ≤ M_x)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 1) : ℂ) * x j‖ ≤ E_in) :
    let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ := (α : ℂ) • castMat hr A
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (sparseDiagLinearNoZeroRescale (P.q (ℓ + 1)) (P.q ℓ) P.b (castDiags hr D) rotPow
        (fun δ => encode hm (P.Δ (ℓ + 1)) fun j => (α : ℂ) * castMat hr A j (j + δ))
        ct).phase (castPoly (q := P.q ℓ) s) = castPoly (q := P.q ℓ) v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * M.mulVec x j‖ ≤
          sparseDiagLinearRescaleErr m (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
            (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ (ℓ + 1)) M_row
            M_x E_in (((2 ^ m : ℕ) : ℝ) / 2) := by
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ := (α : ℂ) • castMat hr A
  have hnz_iff := castDiags_nonzero_iff_of_mem hr D fun hr2 =>
    let ⟨δ, hδ, hne⟩ := hD_nz hr2
    ⟨δ, hδ, hne⟩
  rw [castDiags] at hnz_iff
  have hzero : ∀ j δ : Fin (2 ^ m / 2), δ ∉ castDiags hr D → M j (j + δ) = 0 := fun j δ hδ => by
    simp only [M, Matrix.smul_apply, smul_eq_mul, castMat_diag_eq_zero hr D A hdiag j δ hδ,
      mul_zero]
  have hrow' (j : Fin (2 ^ m / 2)) : ∑ i : Fin (2 ^ m / 2), ‖M j i‖ = M_row := by
    rw [← Equiv.sum_comp (finCongr hr)]
    simpa only [M, Matrix.smul_apply, smul_eq_mul, castMat, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply] using hrow ((finCongr hr).symm j)
  obtain ⟨v', hph', hE'⟩ := sparseDiagLinearNoZero_phase_and_error_le P.b (P.ksLen (ℓ + 1))
    P.kskBound P.secretBound (castDiags hr D) (P.q_pos (ℓ + 1)) (fun _ => P.q_le_gadget (ℓ + 1))
    (P.Δ_pos (ℓ + 1)).le (P.scale_step ℓ) s hs rotPow hrk _ M hzero
    (fun δ _ j => by
      simpa only [M, Matrix.smul_apply, smul_eq_mul] using
        norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 1))
          (fun j' => (α : ℂ) * castMat hr A j' (j' + δ)) j)
    ct v x hph hM_x hE_in
  exact ⟨v', hph', fun j => by
    simpa only [M, hrow', castDiags, Finset.card_map, hD_card, hnz_iff] using hE' j⟩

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
  have hm : 1 ≤ m := one_le_of_fin_half (finCongr hr ⟨0, Nat.mul_pos hr_pos hr_pos⟩)
  obtain ⟨v', hph', hE'⟩ := sparseCastMat_phase_and_error_le P ℓ hr hm s (hs hr_pos)
    (transposeDiags r) (card_transposeDiags r)
    (fun hr2 => ⟨⟨r - 1, by simpa using Nat.mul_lt_mul_of_lt_of_lt (by omega : r - 1 < r) hr2⟩, by
      simp only [transposeDiags, hr_pos.ne', ↓reduceDIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨⟨1, hr2⟩, by norm_num, by simp⟩), Nat.sub_ne_zero_of_lt hr2⟩)
    rotPow hrk α (matTranspose (R := ℂ) r) matTranspose_diag_eq_zero (M_row := |α|)
    (fun idx => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum,
        matTranspose, rowSelectMatrix_row_l1_norm, mul_one])
    ct_A v_A (matToVec A ∘ (finCongr hr).symm) (hph_A hr_pos) (fun _ => hM_A _ _) hE_A
  refine ⟨v', by simpa only [ckksMatTranspose, hm, ↓reduceDIte] using hph', fun j => ?_⟩
  obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  have hmv : ((α : ℂ) • castMat hr (matTranspose (R := ℂ) r)).mulVec
      (matToVec A ∘ (finCongr hr).symm) j =
      matToVec ((α : ℂ) • A.transpose) ((finCongr hr).symm j) := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, castMat, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, ← heq, matTranspose_mulVec_matToVec,
      matToVec_finProdFinEquiv, Matrix.smul_apply]
  simpa only [hmv, ckksMatTransposeErr] using hE' j

/-! ### 3. Homomorphic Row-Wise Sum and Row-Wise Softmax -/

private def rowSumMat {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  Matrix.of fun idx idx' => if (finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx').1
    then 1 else 0

private theorem rowSumMat_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (X : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (rowSumMat r).mulVec (matToVec X) (finProdFinEquiv (i, j)) = ∑ j' : Fin r, X i j' := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type, rowSumMat, Matrix.of_apply, Equiv.symm_apply_apply,
    matToVec_finProdFinEquiv, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun _ _ hne => by simp [hne.symm]) (by simp)]
  simp

private theorem rowSumMat_row_l1_norm {r : ℕ} (idx : Fin (r * r)) :
    ∑ idx' : Fin (r * r), ‖(rowSumMat (R := ℂ) r) idx idx'‖ = (r : ℝ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type, rowSumMat, Matrix.of_apply, Equiv.symm_apply_apply,
    apply_ite norm, norm_one, norm_zero]
  rw [Finset.sum_eq_single i (fun _ _ hne => by simp [hne.symm]) (by simp)]
  simp

private theorem rowSumMat_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
    (hδ : δ ∉ sigmaDiags r) : rowSumMat (R := R) r idx (idx + δ) = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨i', j'⟩, heq⟩ := finProdFinEquiv.surjective (finProdFinEquiv (i, j) + δ)
  simp only [rowSumMat, Matrix.of_apply, ← heq, Equiv.symm_apply_apply, ite_eq_right_iff]
  rintro rfl
  refine absurd (phiDiags_subset_sigmaDiags r (j' - j) ?_) hδ
  by_contra hnot
  have hphi := matPhi_diag_eq_zero (R := ℤ) (j' - j) (finProdFinEquiv (i, j)) δ hnot
  have : NeZero r := ⟨Nat.ne_of_gt i.pos⟩
  simp [matPhi, rowSelectMatrix, Matrix.one_apply, phiPerm, ← heq] at hphi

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

/-- One-level homomorphic scaled row-wise sum `α • rowSum(X)` over `sigmaDiags r`, skipping
key-switching at offset `0` (requiring at most `2 * r - 2` nonzero rotation keys). -/
noncomputable def ckksRowSumScaled {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (ℓ : ℕ) (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (α : ℝ) (ct_e : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  if hm : 1 ≤ m then
    sparseDiagLinearNoZeroRescale (P.q (ℓ + 1)) (P.q ℓ) P.b (castDiags hr (sigmaDiags r)) rotPow
      (fun δ => encode hm (P.Δ (ℓ + 1)) fun j =>
        (α : ℂ) * castMat hr (rowSumMat (R := ℂ) r) j (j + δ)) ct_e
  else ⟨0, 0⟩

/-- Leveled homomorphic row-wise softmax from level `ℓ + 1 + r_inv + 1 + r_exp + 1` to level `ℓ`:
1. Subtracts public shift `c` via `ckksScalar`.
2. Evaluates `ckksExp` (`r_exp + 1` levels → `ℓ_exp := ℓ + 1 + r_inv + 1`).
3. Aggregates row sums via `ckksRowSumScaled` with `α = 1` (`1` level →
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
  let ct_s := ckksRowSumScaled P hr ℓ_sum rotPow 1 ct_e
  ckksDiv P rlk r_inv ℓ (ckksDropLevels P (r_inv + 1) (ℓ + 1) ct_e) ct_s

/-- Phase identity and canonical-embedding error bound for `ckksRowSumScaled` against row-wise
sum scaled by `α : ℝ`. Secret-bound and input-phase premises are guarded by `0 < r →`, and
rotation-key premises are restricted to nonzero active offsets
`δ ∈ castDiags hr (sigmaDiags r) ∧ δ.val ≠ 0`. -/
theorem ckksRowSumScaled_phase_and_error_le {m r : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) (ℓ : ℕ) (s : Negacyclic ℤ (2 ^ m))
    (hs : 0 < r → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (hrk : ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 1)) s))
          (rotPow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (α : ℝ) (ct_e : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v_e : Negacyclic ℤ (2 ^ m))
    (X : Matrix (Fin r) (Fin r) ℝ) {M_x E_e : ℝ}
    (hph_e : 0 < r → ct_e.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v_e)
    (hM_x : ∀ i j : Fin r, |X i j| ≤ M_x)
    (hE_e : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_e j -
        (P.Δ (ℓ + 1) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_e) :
    ∃ v_s : Negacyclic ℤ (2 ^ m),
      (ckksRowSumScaled P hr ℓ rotPow α ct_e).phase (castPoly (q := P.q ℓ) s) =
        castPoly (q := P.q ℓ) v_s ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_s j -
          (P.Δ ℓ : ℂ) * ((α * (∑ k : Fin r,
            X (finProdFinEquiv.symm ((finCongr hr).symm j)).1 k) : ℝ) : ℂ)‖ ≤
          sparseDiagLinearRescaleErr m (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
            (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ (ℓ + 1))
            (|α| * (r : ℝ)) M_x E_e (((2 ^ m : ℕ) : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hm0 : m = 0 := by
      by_contra h
      have := halfDim_pos (Nat.pos_of_ne_zero h)
      omega
    exact ⟨0, by simp [ckksRowSumScaled, hm0, Ciphertext.phase],
      fun j => ((finCongr hr).symm j).elim0⟩
  have hm : 1 ≤ m := one_le_of_fin_half (finCongr hr ⟨0, Nat.mul_pos hr_pos hr_pos⟩)
  obtain ⟨v_s, hph_s, hE_s⟩ := sparseCastMat_phase_and_error_le P ℓ hr hm s (hs hr_pos)
    (sigmaDiags r)
    (card_sigmaDiags r)
    (fun hr2 => ⟨⟨1, lt_of_lt_of_le (by omega) (Nat.mul_le_mul hr2 hr2)⟩,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, hr2⟩, Finset.mem_univ _, rfl⟩),
      one_ne_zero⟩)
    rotPow hrk α (rowSumMat (R := ℂ) r) rowSumMat_diag_eq_zero
    (fun idx => by
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum,
        rowSumMat_row_l1_norm]
      rfl)
    ct_e v_e (fun j => ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)) (hph_e hr_pos)
    (fun j => by
      obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [Complex.norm_real, Real.norm_eq_abs, ← heq, matToVec_finProdFinEquiv] using
        hM_x i₀ k₀) hE_e
  refine ⟨v_s, by simpa only [ckksRowSumScaled, hm, ↓reduceDIte] using hph_s, fun j => ?_⟩
  have hmap : (fun j' => ((matToVec X ((finCongr hr).symm j') : ℝ) : ℂ)) ∘ (finCongr hr) =
      matToVec (X.map Complex.ofRealHom) := funext fun idx => by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp [matToVec_finProdFinEquiv]
  obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  simpa only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, castMat, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, hmap, ← heq,
    rowSumMat_mulVec_matToVec, Equiv.symm_apply_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul] using hE_s j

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
  have hslot (j : Fin (2 ^ m / 2)) :
      ∃ i₀ k₀, matToVec S ((finCongr hr).symm j) = S i₀ k₀ ∧
        matToVec X ((finCongr hr).symm j) = expApprox r_exp (S i₀ k₀ - c) := by
    obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
    exact ⟨i₀, k₀, by rw [← heq, matToVec_finProdFinEquiv],
      by
        rw [← heq, matToVec_finProdFinEquiv]
        rfl⟩
  obtain ⟨v_e, hph_e, hE_e⟩ := ckksSoftmax_exp_phase_and_error_le (ℓ_out := ℓ_exp) P
    (fun _ => (hrlk hr_pos).secret_le) (fun _ => hrlk hr_pos) c ct_S v_S _
    (fun j => let ⟨i₀, k₀, h1, _⟩ := hslot j; h1 ▸ hS i₀ k₀) (hph hr_pos) hE_in
  have hE_e' j : ‖embedInt (pow_ne_zero m two_ne_zero) v_e j -
      (P.Δ ℓ_exp : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
      ckksExpErr P r_exp ℓ_exp B (E_in + 1 / 2) :=
    let ⟨i₀, k₀, h1, h2⟩ := hslot j
    by simpa only [h1, h2] using hE_e j
  have hM_x i k : |X i k| ≤ Real.exp B := abs_expApprox_le_exp_of_abs_le (hS i k)
  have hM_slot j : |matToVec X ((finCongr hr).symm j)| ≤ Real.exp B :=
    let ⟨i₀, k₀, _, h2⟩ := hslot j
    h2 ▸ hM_x i₀ k₀
  obtain ⟨v_a, hph_a, hE_a⟩ := ckksDropLevels_phase_and_error_le P (r_inv + 1) (ℓ + 1)
    (fun _ => (hrlk hr_pos).secret_le) _ v_e _ (fun _ => hM_slot) hph_e hE_e'
  let rowSumSlot (j : Fin (2 ^ m / 2)) : ℝ :=
    ∑ k : Fin r, X (finProdFinEquiv.symm ((finCongr hr).symm j)).1 k
  have hsum_opt (hri : r_inv ≠ 0) := ckksRowSumScaled_phase_and_error_le P hr ℓ_sum s
    (fun _ => (hrlk hr_pos).secret_le) rotPow (hrk hri) 1 _ v_e X (fun _ => hph_e) hM_x hE_e'
  let v_s : Negacyclic ℤ (2 ^ m) := if hri : r_inv ≠ 0 then (hsum_opt hri).choose else 0
  obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P (hrlk hr_pos) _ _ v_a v_s
    (fun j => ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)) (fun j => (rowSumSlot j : ℂ))
    (M_y := M_y) (E_b := sparseDiagLinearRescaleErr m (P.q ℓ_exp) (P.q ℓ_sum) P.b (P.ksLen ℓ_exp)
      (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1) (P.Δ ℓ_exp) (r : ℝ)
      (Real.exp B) (ckksExpErr P r_exp ℓ_exp B (E_in + 1 / 2)) (((2 ^ m : ℕ) : ℝ) / 2))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM_slot j)
    (fun hri _ => by
      simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        rowSumSlot, X, Matrix.of_apply] using hM_y hri _)
    hph_a (fun hri => by simpa only [v_s, dite_eq_left hri] using (hsum_opt hri).choose_spec.1)
    hE_a (fun hri => by
      simpa only [v_s, dite_eq_left hri, abs_one, one_mul] using (hsum_opt hri).choose_spec.2)
  refine ⟨v', hph', fun j => ?_⟩
  obtain ⟨⟨i₀, k₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  simpa only [rowSoftmaxApprox, softmaxApprox, invApprox, ckksRowSoftmaxErr, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, ← heq, matToVec_finProdFinEquiv, Equiv.symm_apply_apply,
    Matrix.of_apply, rowSumSlot, X] using hE' j

/-! ### 4. End-to-End Scaled Dot-Product Self-Attention -/

/-- Exact plaintext scaled dot-product self-attention `exactRowSoftmax ((1 / √r) • (Q · Kᵀ)) · V`.
-/
@[expose] noncomputable def exactAttention {r : ℕ} (Q K V : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) * V

/-- Every entry of `exactAttention Q K V` has magnitude at most `M_V` whenever `|V i j| ≤ M_V`
(by row-stochasticity of `Cslib.ForMathlib.softmax`). -/
theorem abs_exactAttention_le {r : ℕ} (Q K V : Matrix (Fin r) (Fin r) ℝ) {M_V : ℝ}
    (i j : Fin r) (hV : ∀ k : Fin r, |V k j| ≤ M_V) :
    |exactAttention Q K V i j| ≤ M_V := by
  have : Nonempty (Fin r) := ⟨i⟩
  rw [exactAttention, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin r, |exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) i k * V k j|
      ≤ ∑ k : Fin r, exactRowSoftmax ((1 / Real.sqrt r) • (Q * K.transpose)) i k * M_V :=
        Finset.sum_le_sum fun k _ => by
          rw [abs_mul, exactRowSoftmax, Matrix.of_apply, abs_of_nonneg (softmax_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hV k) (softmax_nonneg _ _)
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
1. Scaled transpose `ct_KT := ckksMatTranspose ... (1 / √r) ct_K` (`1` level → `ℓ_Q`, matching
   `ct_Q`, which enters at level `ℓ_Q`, one level below `ct_K` and `ct_V`).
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

/-- Entrywise magnitude bound on `rowSoftmaxApprox r_exp r_inv` for shifted scores bounded by `B`
with row-sum approximation residual bounded by `M_y`. -/
theorem abs_rowSoftmaxApprox_le {r r_exp r_inv : ℕ} (S : Matrix (Fin r) (Fin r) ℝ)
    (c : ℝ) {B M_y : ℝ} (i j : Fin r) (hB : |S i j - c| ≤ B)
    (hM_y : r_inv ≠ 0 → |1 - ∑ k : Fin r, expApprox r_exp (S i k - c)| ≤ M_y) :
    |rowSoftmaxApprox r_exp r_inv (Matrix.of fun a b => S a b - c) i j| ≤
      Real.exp B * ∏ k : Fin r_inv, (1 + M_y ^ (2 ^ k.val)) := by
  simp only [rowSoftmaxApprox, Matrix.of_apply, softmaxApprox, abs_mul]
  exact mul_le_mul (abs_expApprox_le_exp_of_abs_le hB)
    (by simpa only [Real.norm_eq_abs] using norm_invApprox_le_of_le (K := ℝ) (r := r_inv)
          (fun hr' => by simpa only [Real.norm_eq_abs] using hM_y hr'))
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
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1)))
    (hrkRow : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (keysO : MatMulKeys P ℓ) (diagsO : MatMulDiags m r)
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
      using abs_rowSoftmaxApprox_le S_raw c i j (hB i j) (fun hr' => hM_y hr' i)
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
    (i j : Fin r) (hM_V : ∀ k : Fin r, |V k j| ≤ M_V)
    (hlow : ∀ k : Fin r, -(2 ^ r_exp : ℝ) ≤ ((1 / Real.sqrt r) • (Q * K.transpose)) i k - c)
    (hEW : ∀ k : Fin r,
      let row : Fin r → ℝ := fun t => ((1 / Real.sqrt r) • (Q * K.transpose)) i t - c
      expApprox r_exp (row k) *
          (|1 - ∑ t : Fin r, expApprox r_exp (row t)| ^ (2 ^ r_inv) /
            ∑ t : Fin r, expApprox r_exp (row t)) +
        (∑ t : Fin r, (row t ^ 2 / 2 ^ r_exp) * Real.exp (row t)) /
          ∑ t : Fin r, Real.exp (row t) ≤ E_W) :
    let S_sh := Matrix.of fun a b => ((1 / Real.sqrt r) • (Q * K.transpose)) a b - c
    |(rowSoftmaxApprox r_exp r_inv S_sh * V) i j - exactAttention Q K V i j| ≤
      (r : ℝ) * E_W * M_V := by
  let S_raw := (1 / Real.sqrt r) • (Q * K.transpose)
  let S_sh := Matrix.of fun a b => S_raw a b - c
  have hrow_err (k : Fin r) :
      |rowSoftmaxApprox r_exp r_inv S_sh i k - exactRowSoftmax S_raw i k| ≤ E_W := by
    have h := abs_softmaxApprox_sub_softmax_le (r_exp := r_exp) (r_inv := r_inv)
      (fun t => S_raw i t - c) k hlow
    rw [softmax_sub_const (S_raw i) c k] at h
    exact h.trans (hEW k)
  simp only [exactAttention, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin r, |(rowSoftmaxApprox r_exp r_inv S_sh i k * V k j) -
        (exactRowSoftmax S_raw i k * V k j)|
      ≤ ∑ _k : Fin r, E_W * M_V := Finset.sum_le_sum fun k _ => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hrow_err k) (hM_V k) (abs_nonneg _)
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
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3 + 1 + r_inv + 1))
      (P.ksLen (ℓ + 3 + 1 + r_inv + 1)))
    (hrkRow : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 3 + 1 + r_inv + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (keysO : MatMulKeys P ℓ) (diagsO : MatMulDiags m r)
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
    (hM_y : r_inv ≠ 0 → ∀ i : Fin r,
      |1 - ∑ k : Fin r,
        expApprox r_exp (((1 / Real.sqrt r) • (Q * K.transpose)) i k - c)| ≤ M_y)
    (hnowrap : P.Δ ℓ * ((r : ℝ) * (Real.exp B * (∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) * M_V))
      + ckksSelfAttentionErr P r r_exp r_inv ℓ M_Q M_K M_V E_Q E_K E_V B M_y ε_diag <
      (P.q ℓ : ℝ) / 2)
    (i j : Fin r)
    (hlow : ∀ k : Fin r, -(2 ^ r_exp : ℝ) ≤ ((1 / Real.sqrt r) • (Q * K.transpose)) i k - c)
    (hEW : ∀ k : Fin r,
      let row : Fin r → ℝ := fun t => ((1 / Real.sqrt r) • (Q * K.transpose)) i t - c
      expApprox r_exp (row k) *
          (|1 - ∑ t : Fin r, expApprox r_exp (row t)| ^ (2 ^ r_inv) /
            ∑ t : Fin r, expApprox r_exp (row t)) +
        (∑ t : Fin r, (row t ^ 2 / 2 ^ r_exp) * Real.exp (row t)) /
          ∑ t : Fin r, Real.exp (row t) ≤ E_W) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s)
        (ckksSelfAttention P hr rlk r_exp r_inv ℓ rotK keysS diagsS rotRow keysO diagsO c
          ct_Q ct_K ct_V) (finCongr hr (finProdFinEquiv (i, j))) -
      (exactAttention Q K V i j : ℂ)‖ ≤
      ckksSelfAttentionErr P r r_exp r_inv ℓ M_Q M_K M_V E_Q E_K E_V B M_y ε_diag / P.Δ ℓ +
        (r : ℝ) * E_W * M_V := by
  let S_sh := Matrix.of fun a b => ((1 / Real.sqrt r) • (Q * K.transpose)) a b - c
  let W_app := rowSoftmaxApprox r_exp r_inv S_sh
  have hm : 1 ≤ m := one_le_of_fin_half (finCongr hr ⟨0, Nat.mul_pos i.pos i.pos⟩)
  obtain ⟨v', hph', hE'⟩ := ckksSelfAttention_phase_and_error_le P hr (fun _ => hrlk) rotK hrkK
    keysS diagsS rotRow hrkRow keysO diagsO hkeysS hdiagsS hkeysO hdiagsO c ct_Q ct_K ct_V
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
            have h1 := abs_rowSoftmaxApprox_le ((1 / Real.sqrt r) • (Q * K.transpose)) c a k
              (hB a k) (fun hr' => hM_y hr' a)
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
  have hana := abs_rowSoftmaxApprox_mul_sub_exactAttention_le Q K V c i j (fun k => hM_V k j) hlow
    hEW
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((W_app * V) i j : ℂ) _).trans (add_le_add hdec ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hana

/-! ### 5. Non-Degenerate and Boundary Witnesses -/

private theorem witAttn_q_succ (ℓ : ℕ) :
    ((2 ^ (240 + 120 * (ℓ + 1)) : ℕ) : ℝ) = ((2 ^ (240 + 120 * ℓ) : ℕ) : ℝ) * (2 : ℝ) ^ 120 := by
  rw [show 240 + 120 * (ℓ + 1) = (240 + 120 * ℓ) + 120 by omega, pow_add]
  push_cast
  norm_num

private def witAttnParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (240 + 120 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 120
  Δ_pos _ := by positivity
  scale_step ℓ := by
    rw [witAttn_q_succ]
    field_simp [show ((2 ^ (240 + 120 * ℓ) : ℕ) : ℝ) ≠ 0 by positivity]
  b := 1
  ksLen k := 240 + 120 * k
  q_le_gadget _ := by simp
  kskBound := 1
  secretBound := 1
  freshBound := 12

private def witAttnRlk {m : ℕ} (P : LeveledParams m) (s aInt e : Negacyclic ℤ (2 ^ m)) (k : ℕ) :
    KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) :=
  kskEncrypt P.b (castPoly (q := P.q k) s) ((castPoly (q := P.q k) s) ^ 2)
    (fun _ => castPoly aInt) (fun _ => e)

private def witAttnRot {m : ℕ} (P : LeveledParams m) (s aInt e : Negacyclic ℤ (2 ^ m)) (k : ℕ)
    (δ : Fin (2 ^ m / 2)) :
    KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) :=
  kskEncrypt P.b (castPoly (q := P.q k) s)
    (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q k) s))
    (fun _ => castPoly aInt) (fun _ => e)

private def witAttnKeys {m : ℕ} (P : LeveledParams m) (s aInt e : Negacyclic ℤ (2 ^ m)) (ℓ : ℕ) :
    MatMulKeys P ℓ where
  rotTop := witAttnRot P s aInt e (ℓ + 3)
  rotMid := witAttnRot P s aInt e (ℓ + 2)
  rlk := witAttnRlk P s aInt e (ℓ + 1)

private theorem witAttn_validRelinKeys {m : ℕ} (P : LeveledParams m)
    {s aInt e : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBound) (he : ∀ i, |e.coeffs i| ≤ P.kskBound) :
    P.ValidRelinKeys s (witAttnRlk P s aInt e) :=
  ⟨hs, fun _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩

private theorem witAttn_rot_valid {m : ℕ} (P : LeveledParams m) {s aInt e : Negacyclic ℤ (2 ^ m)}
    {k : ℕ} {δ : Fin (2 ^ m / 2)} (he : ∀ i, |e.coeffs i| ≤ P.kskBound) :
    ∃ e' : Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q k) s)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q k) s))
        (witAttnRot P s aInt e k δ) e' ∧
      ∀ j i, |(e' j).coeffs i| ≤ P.kskBound :=
  ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩

private theorem witAttn_validMatMulKeys {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    {s aInt e : Negacyclic ℤ (2 ^ m)} (ℓ : ℕ)
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBound) (he : ∀ i, |e.coeffs i| ≤ P.kskBound) :
    ValidMatMulKeys P ℓ hr s (witAttnKeys P s aInt e ℓ) :=
  { secret_le := fun _ => hs
    rotTop_valid := fun _ _ => witAttn_rot_valid P he
    rotMid_valid := fun _ _ => witAttn_rot_valid P he
    rlk_valid := fun _ => (witAttn_validRelinKeys P hs he).rlk_valid _ }

private theorem witAttn_ratio (k : ℕ) :
    ((witAttnParams 3).q k : ℝ) / ((witAttnParams 3).q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 120 := by
  dsimp only [witAttnParams]
  rw [witAttn_q_succ]
  field_simp

private theorem witAttn_sqrt2_bounds : (7 / 10 : ℝ) < 1 / Real.sqrt 2 ∧
    1 / Real.sqrt 2 < (71 / 100 : ℝ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : 100 / 71 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ⟨(lt_div_iff₀ hs2).mpr (by linarith), (div_lt_iff₀ hs2).mpr (by linarith)⟩

private theorem witAttn_scores_bounds :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, -1]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (Q * K.transpose)
    (∀ i j : Fin 2, S i j ≤ 1 ∧ |S i j - 1| ≤ 1) ∧
    (∀ i : Fin 2, 1 ≤ ∑ k : Fin 2, expApprox 2 (S i k - 1) ∧
      ∑ k : Fin 2, expApprox 2 (S i k - 1) ≤ 3 / 2) := by
  intro Q K S
  obtain ⟨hlo, hhi⟩ := witAttn_sqrt2_bounds
  have hS (i j : Fin 2) : S i j = if i = 1 ∧ j = 1 then 0 else 1 / Real.sqrt 2 := by
    change (1 / Real.sqrt 2) * ∑ k : Fin 2, Q i k * K j k = _
    fin_cases i <;> fin_cases j <;> simp [Q, K, Fin.sum_univ_two]
  have hB (i j : Fin 2) : S i j ≤ 1 ∧ |S i j - 1| ≤ 1 := by
    rw [hS, abs_le]
    split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩
  have hu : (37 / 40 : ℝ) ≤ 1 + (1 / Real.sqrt 2 - 1) / 4 ∧
      1 + (1 / Real.sqrt 2 - 1) / 4 ≤ 371 / 400 := ⟨by linarith, by linarith⟩
  have h1 := pow_le_pow_left₀ (by norm_num) hu.1 4
  have h2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 4
  refine ⟨hB, fun i => ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two, hS, expApprox] <;>
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith

private theorem witSp (k c : ℕ) {r z E B : ℝ} (hE : 0 ≤ E ∧ E ≤ B)
    (hr : 0 ≤ r ∧ r ≤ 2 := by norm_num) (hz : 0 ≤ z ∧ z ≤ 6 := by norm_num)
    (hk : k ≤ 13 := by omega) (hc : c ≤ 3 := by omega)
    (hB : 10 ^ 6 ≤ B ∧ B ≤ 10 ^ 18 := by norm_num) :
    let e := sparseDiagLinearRescaleErr 3 ((witAttnParams 3).q (k + 1)) ((witAttnParams 3).q k)
      (witAttnParams 3).b ((witAttnParams 3).ksLen (k + 1)) (witAttnParams 3).kskBound
      (witAttnParams 3).secretBound c ((witAttnParams 3).Δ (k + 1)) r z E 4
    0 ≤ e ∧ e ≤ 3 * B := by
  dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr, rescaleNoiseOfBound]
  rw [witAttn_ratio]
  dsimp only [witAttnParams]
  refine ⟨by nlinarith [hr.1, hz.1, hE.1], by
    norm_num at hB ⊢
    nlinarith [show (k : ℝ) ≤ 13 by exact_mod_cast hk, show (c : ℝ) ≤ 3 by exact_mod_cast hc]⟩

private theorem witMul {k : ℕ} {x y E₁ E₂ B : ℝ} (h1 : 0 ≤ E₁ ∧ E₁ ≤ B) (h2 : 0 ≤ E₂ ∧ E₂ ≤ B)
    (hx : 0 ≤ x ∧ x ≤ 6 := by norm_num) (hy : 0 ≤ y ∧ y ≤ 6 := by norm_num)
    (hk : k ≤ 13 := by omega) (hB : 10 ^ 6 ≤ B ∧ B ≤ 10 ^ 18 := by norm_num) :
    0 ≤ mulRescaleErr (witAttnParams 3) k x y E₁ E₂ ∧
      mulRescaleErr (witAttnParams 3) k x y E₁ E₂ ≤ 13 * B := by
  dsimp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound]
  rw [witAttn_ratio]
  dsimp only [witAttnParams]
  norm_num at hB ⊢
  exact ⟨by nlinarith [mul_nonneg h1.1 h2.1, mul_nonneg hx.1 h2.1, mul_nonneg hy.1 h1.1],
    by nlinarith [show (k : ℝ) ≤ 13 by exact_mod_cast hk]⟩

private theorem witDrop (s : ℕ) {M E : ℝ} (hM : 0 ≤ M ∧ M ≤ 6) (hE : 0 ≤ E)
    (hrm : E + (s : ℝ) * 100 ≤ 10 ^ 18) (k : ℕ) :
    0 ≤ dropLevelsErr (witAttnParams 3) M s k E ∧
      dropLevelsErr (witAttnParams 3) M s k E ≤ E + (s : ℝ) * 100 := by
  induction s generalizing E with
  | zero => exact ⟨by simpa [dropLevelsErr] using hE, by simp [dropLevelsErr]⟩
  | succ t ih =>
    have hd : 0 ≤ dropErr (witAttnParams 3) (k + t) M E ∧
        dropErr (witAttnParams 3) (k + t) M E ≤ E + 100 := by
      rw [dropErr, witAttn_ratio]
      dsimp only [rescaleNoise, rescaleNoiseOfBound, witAttnParams]
      norm_num at hM hrm ⊢
      exact ⟨by nlinarith [hM.1], by nlinarith [hM.2]⟩
    have hr := ih hd.1 (by linarith [hd.2, hrm, Nat.cast_succ (R := ℝ) t])
    exact ⟨hr.1, hr.2.trans (by linarith [hd.2, Nat.cast_succ (R := ℝ) t])⟩

private theorem witMm (k : ℕ) {x y E₁ E₂ B : ℝ} (h1 : 0 ≤ E₁ ∧ E₁ ≤ B) (h2 : 0 ≤ E₂ ∧ E₂ ≤ B)
    (hx : 0 ≤ x ∧ x ≤ 6 := by norm_num) (hy : 0 ≤ y ∧ y ≤ 6 := by norm_num)
    (hk : k ≤ 11 := by omega) (hB : 10 ^ 6 ≤ B ∧ B ≤ 10 ^ 16 := by norm_num) :
    0 ≤ ckksMatMulErr (witAttnParams 3) k 2 x y E₁ E₂ 4 ∧
      ckksMatMulErr (witAttnParams 3) k 2 x y E₁ E₂ 4 ≤ 300 * B := by
  have hA0 := witSp (k + 2) 3 h1 (r := 1) (hz := hx) (hB := ⟨hB.1, by linarith⟩)
  have hB0 := witSp (k + 2) 2 h2 (r := 1) (hz := hy) (hB := ⟨hB.1, by linarith⟩)
  have hA1 := witSp (k + 1) 2 hA0 (r := 1) (hz := hx) (hB := ⟨by linarith, by linarith⟩)
  have hB1 := witSp (k + 1) 1 hB0 (r := 1) (hz := hy) (hB := ⟨by linarith, by linarith⟩)
  have hm := witMul (k := k) hA1 hB1 (hx := hx) (hy := hy) (hB := ⟨by linarith, by linarith⟩)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega] at hA0 hB0 hA1 hB1 hm
  rw [ckksMatMulErr, min_self, show (2 * 2 - 1 : ℕ) = 3 by decide, Nat.cast_ofNat]
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem witAttn_hom_err_lt :
    ckksSelfAttentionErr (witAttnParams 3) 2 2 2 0 1 1 1 12 12 12 1 (1 / 2) 4 /
      (witAttnParams 3).Δ 0 < 1 / 1000 := by
  have hα : 0 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 2 :=
    ⟨by positivity, by linarith [witAttn_sqrt2_bounds.2]⟩
  have he : 0 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 3 :=
    ⟨(Real.exp_pos 1).le, by linarith [Real.exp_one_lt_d9]⟩
  have hKT := witSp 13 3 (E := 12) (B := 10 ^ 6) (z := 1) (by norm_num) (hr := hα)
  have hS := witMm 10 (E₁ := 12) (x := 1) (by norm_num) hKT (hy := ⟨hα.1, by linarith⟩)
  let f E := expBaseErr (witAttnParams 3) 2 7 1 (E + 1 / 2)
  have hb {E : ℝ} (hE : 0 ≤ E ∧ E ≤ 300 * (3 * 10 ^ 6)) : 0 ≤ f E ∧ f E ≤ 10 ^ 9 := by
    dsimp only [f, expBaseErr, linCombErr]
    rw [Fin.sum_univ_one, witAttn_ratio]
    dsimp only [rescaleNoise, rescaleNoiseOfBound, witAttnParams]
    norm_num at hE ⊢
    exact ⟨by linarith, by linarith⟩
  have ah {e B : ℝ} (h : 0 ≤ e ∧ e ≤ B) : 0 ≤ 1 / 2 + e ∧ 1 / 2 + e ≤ B + 1 :=
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hr1 := witMul (k := 8) (hb hS) (hb hS) (x := 5 / 4) (y := 5 / 4)
  have hEe := witMul (k := 7) hr1 hr1 (x := 25 / 16) (y := 25 / 16)
  have hEa := witDrop 3 ⟨he.1, by linarith⟩ hEe.1 (by linarith [hEe.2]) 4
  have hEb := witSp 6 3 hEe (r := 2) (hz := ⟨he.1, by linarith⟩)
  have hP1 := witMul (k := 5) (by norm_num) (ah (ah hEb)) (x := 1) (y := 3 / 2) (E₁ := 1 / 2)
  have hY1 := witMul (k := 5) (ah hEb) (ah hEb) (x := 1 / 2) (y := 1 / 2)
  have hInv := witMul (k := 4) ⟨hP1.1, by linarith [hP1.2]⟩
    ⟨(ah hY1).1, by linarith [(ah hY1).2]⟩ (x := 3 / 2) (y := 5 / 4) (B := 2 * 10 ^ 13)
  have hW := witMul (k := 3) ⟨hEa.1, by linarith [hEa.2, hEe.2]⟩ ⟨hInv.1, by linarith [hInv.2]⟩
    (hx := ⟨he.1, by linarith⟩) (y := 15 / 8) (B := 3 * 10 ^ 14)
  have hVd := witDrop 11 (M := 1) (E := 12) (by norm_num) (by norm_num) (by norm_num) 3
  have hOut := witMm 0 hW ⟨hVd.1, hVd.2.trans (by norm_num)⟩ (x := Real.exp 1 * (15 / 8)) (y := 1)
    (hx := ⟨by nlinarith [he.1], by nlinarith [he.2]⟩)
  norm_num only [Nat.reduceAdd] at hOut
  rw [div_lt_iff₀ ((witAttnParams 3).Δ_pos 0)]
  dsimp only [ckksSelfAttentionErr, ckksMatTransposeErr, ckksRowSoftmaxErr, ckksDivErr,
    ckksInvErr, ckksInvLoopErr, ckksExpErr, repeatSquareErr]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    ite_eq_left (by decide : 1 < 2), Nat.cast_ofNat, mul_one, abs_of_nonneg hα.1]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv]
  exact lt_of_le_of_lt hOut.2 (by norm_num [witAttnParams])

private theorem witAttn_w1_ew :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, -1]]
    ∀ i k : Fin 2,
      let row : Fin 2 → ℝ := fun t => ((1 / Real.sqrt 2) • (Q * K.transpose)) i t - 1
      expApprox 2 (row k) *
          (|1 - ∑ t : Fin 2, expApprox 2 (row t)| ^ (2 ^ 2) /
            ∑ t : Fin 2, expApprox 2 (row t)) +
        (∑ t : Fin 2, (row t ^ 2 / 2 ^ 2) * Real.exp (row t)) /
          ∑ t : Fin 2, Real.exp (row t) ≤ 5 / 16 := by
  intro Q K i k row
  obtain ⟨hB, hSa⟩ := witAttn_scores_bounds
  refine (add_le_add ((mul_le_mul
    (pow_le_one₀ (by linarith [(abs_le.mp (hB i k).2).1]) (by linarith [(hB i k).1]))
    (((div_le_self (by positivity) (hSa i).1).trans (pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [(hSa i).2], by linarith [(hSa i).1]⟩) 4)).trans
      (by norm_num : (1 / 2 : ℝ) ^ 4 ≤ 1 / 16))
    (div_nonneg (by positivity) (by linarith [(hSa i).1]))
    (by norm_num)).trans_eq (one_mul _)) ?_).trans (by norm_num : (1 : ℝ) / 16 + 1 / 4 ≤ 5 / 16)
  rw [div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
    (by nlinarith [(abs_le.mp (hB i t).2).1, (abs_le.mp (hB i t).2).2]) (Real.exp_pos _).le

-- W1: Closed non-vacuous `r = 2, m = 3` (`2 × 2` matrices, `4` slots, non-symmetric `Q, K, V`)
-- instantiating `decrypt_ckksSelfAttention_error_le` with `err_total < 1` and `err_hom / Δ < 1e-3`.
private example :
    let P := witAttnParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, -1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let s : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0]
    let aInt : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![3, 5, 7, 11, 13, 17, 19, 23]
    let e : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, -1, 0]
    let rlk := witAttnRlk P s aInt e
    let rotK := witAttnRot P s aInt e (0 + 3 + 1 + 2 + 1 + 2 + 1 + 3 + 1)
    let rotRow := witAttnRot P s aInt e (0 + 3 + 1 + 2 + 1)
    let keysS := witAttnKeys P s aInt e (0 + 3 + 1 + 2 + 1 + 2 + 1)
    let keysO := witAttnKeys P s aInt e 0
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
    let E := ckksSelfAttentionErr P 2 2 2 0 1 1 1 12 12 12 1 (1 / 2) 4
    E / P.Δ 0 + 2 * (5 / 16) * 1 < 1 ∧
      ∀ i j : Fin 2, ‖decrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) (castPoly s)
        (ckksSelfAttention P hr rlk 2 2 0 rotK keysS diagsS rotRow keysO diagsO 1
          ct_Q ct_K ct_V) (finCongr hr (finProdFinEquiv (i, j))) -
        (exactAttention Q K V i j : ℂ)‖ ≤ E / P.Δ 0 + 2 * (5 / 16) * 1 := by
  intro P hr Q K V s aInt e rlk rotK rotRow keysS keysO diagsS diagsO ct_Q ct_K ct_V E
  obtain ⟨hB, hSa⟩ := witAttn_scores_bounds
  have hs : ∀ i : Fin (2 ^ 3), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 3), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hE_lt : E / P.Δ 0 < 1 / 1000 := witAttn_hom_err_lt
  have hfr {ℓ : ℕ} (μ : Fin (2 ^ 3 / 2) → ℂ) (j : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (encode (m := 3) (by decide) (P.Δ ℓ) μ + e) j -
        (P.Δ ℓ : ℂ) * μ j‖ ≤ 12 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) _ _ e (B := 1)
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hnw : P.Δ 0 * ((2 : ℝ) * (Real.exp 1 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) * 1))
      + E < (P.q 0 : ℝ) / 2 := by
    have hE_bd : E < P.Δ 0 := (div_lt_one (P.Δ_pos 0)).mp (hE_lt.trans (by norm_num))
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, P, witAttnParams] at hE_bd ⊢
    norm_num at hE_bd ⊢
    nlinarith
  have hrlk : P.ValidRelinKeys s rlk := witAttn_validRelinKeys P (aInt := aInt) hs he
  refine ⟨by linarith, fun i j => decrypt_ckksSelfAttention_error_le (r_exp := 2) (r_inv := 2)
    (ℓ := 0) (ε_diag := 4) P hr hrlk rotK (fun _ _ _ => witAttn_rot_valid P he)
    keysS diagsS rotRow (fun _ _ _ _ => witAttn_rot_valid P he)
    keysO diagsO (witAttn_validMatMulKeys P hr _ hs he)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P _ hr using 1
      norm_num)
    (witAttn_validMatMulKeys P hr 0 hs he)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr using 1
      norm_num)
    1 ct_Q ct_K ct_V _ _ _ Q K V (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (phase_encrypt _ _ _ _)
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [Q])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [K])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [V])
    (hfr _) (hfr _) (hfr _) (fun i j => (hB i j).2)
    (fun _ i => abs_le.mpr ⟨by linarith [(hSa i).2], by linarith [(hSa i).1]⟩) hnw i j
    (fun k => by linarith [(abs_le.mp (hB i k).2).1]) (witAttn_w1_ew i)⟩

-- W2a: Empty `m = 0, r = 0, r_inv = 1` boundary (`0` active diagonals, `exactAttention Q K V = 0`,
-- confirming `ckksSelfAttention_phase_and_error_le` needs no `hrlk`, rotation keys, or input-phase
-- hypotheses at `r = 0`).
private example (P : LeveledParams 0) (s : Negacyclic ℤ (2 ^ 0))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 0) (P.q k) (P.ksLen k))
    (rotK : Fin 0 → KeySwitchKey (2 ^ 0) (P.q 11) (P.ksLen 11))
    (rotRow : Fin 0 → KeySwitchKey (2 ^ 0) (P.q 6) (P.ksLen 6))
    (keysS : MatMulKeys P 7) (diagsS : MatMulDiags 0 0)
    (keysO : MatMulKeys P 0) (diagsO : MatMulDiags 0 0)
    (ct_Q : Ciphertext (2 ^ 0) (P.q 10)) (ct_K ct_V : Ciphertext (2 ^ 0) (P.q 11))
    (v_Q v_K v_V : Negacyclic ℤ (2 ^ 0)) (Q K V : Matrix (Fin 0) (Fin 0) ℝ) :
    (transposeDiags 0).card = 0 ∧ (sigmaDiags 0).card = 0 ∧ exactAttention Q K V = 0 := by
  have _ := ckksSelfAttention_phase_and_error_le (r := 0) (r_exp := 0) (r_inv := 1) (ℓ := 0)
    (s := s) (ε_diag := 0) (M_Q := 0) (M_K := 0) (M_V := 0) (E_Q := 0) (E_K := 0) (E_V := 0)
    (B := 0) (M_y := 0)
    P rfl (rlk := rlk) (fun h => absurd h (Nat.lt_irrefl 0)) rotK (fun δ => δ.elim0)
    keysS diagsS rotRow (fun _ δ => δ.elim0) keysO diagsO
    ⟨fun h => absurd h (Nat.lt_irrefl 0), fun δ => δ.elim0, fun δ => δ.elim0,
      fun h => absurd h (Nat.lt_irrefl 0)⟩
    ⟨fun δ => δ.elim0, fun δ => δ.elim0, fun i => i.elim0, fun i => i.elim0⟩
    ⟨fun h => absurd h (Nat.lt_irrefl 0), fun δ => δ.elim0, fun δ => δ.elim0,
      fun h => absurd h (Nat.lt_irrefl 0)⟩
    ⟨fun δ => δ.elim0, fun δ => δ.elim0, fun i => i.elim0, fun i => i.elim0⟩
    0 ct_Q ct_K ct_V v_Q v_K v_V Q K V
    (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun i => i.elim0) (fun _ i => i.elim0)
  exact ⟨by rw [card_transposeDiags], by rw [card_sigmaDiags], Matrix.ext fun i => i.elim0⟩

-- W2b: Rotation-free `m = 1, r = 1, r_inv = 1` boundary with universally quantified arbitrary
-- `badRotK` and `badRotRow` (zero nonzero active rotation keys in `transposeDiags 1 = {0}` and
-- `sigmaDiags 1 = {0}`), instantiating `decrypt_ckksSelfAttention_error_le` at the unique slot
-- against exact target `2`.
private example :
    let P := witAttnParams 1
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
    let rlk := witAttnRlk P s aInt e
    let keysS := witAttnKeys P s aInt e (0 + 3 + 1 + 1 + 1 + 0 + 1)
    let keysO := witAttnKeys P s aInt e 0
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
  have hs : ∀ i : Fin (2 ^ 1), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 1), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hE_lt : E / P.Δ 0 < 1 := (div_lt_one (P.Δ_pos 0)).mpr (by
    dsimp only [E, ckksSelfAttentionErr, ckksMatMulErr, ckksRowSoftmaxErr, ckksDivErr,
      ckksInvErr, ckksInvLoopErr, ckksMatTransposeErr, ckksExpErr, expBaseErr, repeatSquareErr,
      linCombErr, sparseDiagLinearRescaleErr, sparseDiagLinearErr, mulRescaleErr, rescaleNoise,
      rescaleNoiseOfBound, dropLevelsErr, dropErr, P, witAttnParams]
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, ite_eq_right (by decide : ¬ 1 < 1),
      Nat.add_zero, one_div, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num)
  have hnw : P.Δ 0 * ((1 : ℝ) * (Real.exp 0 * (∏ i : Fin 1, (1 + (0 : ℝ) ^ (2 ^ i.val))) * 2))
      + E < (P.q 0 : ℝ) / 2 := by
    have hE_bd := (div_lt_one (P.Δ_pos 0)).mp hE_lt
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, Real.exp_zero, P, witAttnParams]
      at hE_bd ⊢
    norm_num at hE_bd ⊢
    linarith
  have hfr {ℓ : ℕ} (μ : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (m := 1) (by decide) (P.Δ ℓ) μ + e) j - (P.Δ ℓ : ℂ) * μ j‖ ≤ 3 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) _ _ e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hrlk : P.ValidRelinKeys s rlk := witAttn_validRelinKeys P (aInt := aInt) hs he
  have hdec := decrypt_ckksSelfAttention_error_le (r_exp := 0) (r_inv := 1) (ℓ := 0)
    (ε_diag := 1) (M_Q := 1) (M_K := 1) (M_V := 2) (E_Q := 3) (E_K := 3) (E_V := 3)
    (B := 0) (M_y := 0) (E_W := 0)
    P hr hrlk badRotK
    (fun δ _ hne => absurd (Nat.lt_one_iff.mp δ.isLt) hne)
    keysS diagsS badRotRow (fun _ δ _ hne => absurd (Nat.lt_one_iff.mp δ.isLt) hne) keysO diagsO
    (witAttn_validMatMulKeys P hr _ hs he)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P _ hr using 1
      norm_num)
    (witAttn_validMatMulKeys P hr 0 hs he)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P 0 hr using 1
      norm_num)
    1 ct_Q ct_K ct_V _ _ _ Q K V
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (fun _ _ => by simp [Q]) (fun _ _ => by simp [K]) (fun _ _ => by simp [V])
    (hfr _) (hfr _) (hfr _)
    (fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Q, K, Matrix.mul_apply])
    (fun _ i => by simp [Subsingleton.elim i 0, Q, K, Matrix.mul_apply, expApprox])
    (by simpa only [Nat.cast_one] using hnw)
    0 0
    (fun k => by simp [Subsingleton.elim k 0, Q, K, Matrix.mul_apply])
    (fun k => by simp [Subsingleton.elim k 0, Q, K, Matrix.mul_apply, expApprox])
  have htgt : exactAttention Q K V 0 0 = 2 := by
    simp [exactAttention, exactRowSoftmax, softmax, Q, K, V, Matrix.mul_apply]
  exact ⟨by rw [card_transposeDiags], hE_lt, by
    simpa only [htgt, Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero] using hdec⟩

end Cslib.Crypto.RLWE.CKKS
