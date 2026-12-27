/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Attention
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.LayerNorm
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SigmoidApprox
public import CslibFrontier.Init

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encrypted Pre-RMSNorm Transformer Encoder Block in Leveled CKKS

Formalizes a single-ciphertext packed-matrix Pre-RMSNorm Transformer encoder block in leveled
CKKS over `r × r` token matrices (`hr : r * r = 2 ^ m / 2`), composing per-row RMSNorm,
scaled dot-product self-attention (`CslibFrontier/Crypto/Computational/RLWE/CKKS/Attention.lean`),
residual connections, and a SiLU feed-forward sub-block
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/SigmoidApprox.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`):

1. **Row-wise RMSNorm** (`exactRowRmsNorm`, `rowRmsNormApprox`, `ckksRowRmsNorm`,
   `ckksRowRmsNormErr`): squares the packed input (`mulRescale`), aggregates all row means via
   `ckksRowSumScaled` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/Attention.lean`) with
   `α = s / r` (skipping key-switching at offset `0`, requiring at most `2 * r - 2` nonzero
   rotation keys on `castDiags hr (sigmaDiags r)`), adds `s * ε` (`ckksScalar`), applies
   `ckksInvSqrt` (`2 * r_rms` levels), and multiplies against `√s`-scaled aligned input
   (total depth `2 * r_rms + 3`).
2. **SiLU feed-forward sub-block** (`exactFFN`, `ffnApprox`, `ckksFFN`, `ckksFFNErr`): computes
   `FFN(H) = SiLU(H * W₁) * W₂` via `ckksMatMul` (`3`), `ckksSilu` (`r_exp + r_inv + 4`), and
   `ckksMatMul` (`3`) for total depth `r_exp + r_inv + 10`.
3. **End-to-end Pre-RMSNorm Transformer encoder block** (`exactTransformerBlock`,
   `transformerBlockApprox`, `TransformerBlockKeys`, `ValidTransformerBlockKeys`,
   `TransformerBlockDiags`, `ValidTransformerBlockDiags`, `encodeTransformerBlockDiags`,
   `ckksTransformerBlock`, `ckksTransformerBlockErr`):
   - Sub-block 1: `X_n1 := ckksRowRmsNorm X`, `Q/K/V := X_n1 * W_{Q,K,V}`,
     `Attn := ckksSelfAttention Q K V`, `H₁ := X_drop + Attn`.
   - Sub-block 2: `H₁_n := ckksRowRmsNorm H₁`, `F := ckksFFN H₁_n W₁ W₂`, `H₂ := H₁_drop + F`.
   - Total depth `4 * r_rms + 2 * r_exp + 2 * r_inv + 29`, materializing shared intermediates via
     `RLWE.materializeCiphertext`.

## Scope

* Single-head Pre-RMSNorm encoder with fixed public parameters `s`, `ε`, `c_sm`, `c_silu`, and
  square `r × r` packing (`r * r = 2 ^ m / 2`); multi-head splitting, output projection `W_O`,
  FFN biases, non-square projections, positional encodings, learned affine RMSNorm weights, and
  bootstrapping are out of scope.
* `decrypt_ckksRowRmsNorm_error_le` derives the exact Wilkes error from
  `abs_rmsNormApprox_sub_rmsNorm_le`. `decrypt_ckksTransformerBlock_error_le` separates the
  homomorphic error `ckksTransformerBlockErr / P.Δ ℓ` from any verified analytic bound `hE_blk`
  on `transformerBlockApprox - exactTransformerBlock`.
* `ckksRowRmsNorm` reuses `ckksRowSumScaled` with at most `2 * r - 2` nonzero rotation keys
  (offset `0` skips key-switching). No asymptotic runtime claim is proved.
* Only worst-case canonical-embedding and decryption error bounds are proved; cryptographic
  security reductions (`IND-CPA` / `IND-CPA^D`) are out of scope. A concrete non-degenerate
  `r = 2, m = 3` witness is exercised in `CslibFrontierTests.Crypto.CKKS`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.exactRowRmsNorm`, `Cslib.Crypto.RLWE.CKKS.rowRmsNormApprox`,
  `Cslib.Crypto.RLWE.CKKS.ckksRowRmsNormErr`, `Cslib.Crypto.RLWE.CKKS.ckksRowRmsNorm`:
  row-wise RMSNorm specification, Wilkes approximation, error bound, and CKKS evaluator.
* `Cslib.Crypto.RLWE.CKKS.exactFFN`, `Cslib.Crypto.RLWE.CKKS.ffnApprox`,
  `Cslib.Crypto.RLWE.CKKS.ckksFFNErr`, `Cslib.Crypto.RLWE.CKKS.ckksFFN`:
  SiLU feed-forward specification, approximation, error bound, and CKKS evaluator.
* `Cslib.Crypto.RLWE.CKKS.exactTransformerBlock`,
  `Cslib.Crypto.RLWE.CKKS.transformerBlockApprox`,
  `Cslib.Crypto.RLWE.CKKS.TransformerBlockKeys`,
  `Cslib.Crypto.RLWE.CKKS.ValidTransformerBlockKeys`,
  `Cslib.Crypto.RLWE.CKKS.TransformerBlockDiags`,
  `Cslib.Crypto.RLWE.CKKS.ValidTransformerBlockDiags`,
  `Cslib.Crypto.RLWE.CKKS.encodeTransformerBlockDiags`,
  `Cslib.Crypto.RLWE.CKKS.ckksTransformerBlockErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksTransformerBlock`:
  Pre-RMSNorm Transformer block specification, key/diagonal bundles, encoder, error bound, and
  CKKS evaluator.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksRowRmsNorm_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksRowRmsNorm_error_le`: phase/embedding and approximate
  decryption error bounds for `ckksRowRmsNorm`.
* `Cslib.Crypto.RLWE.CKKS.ckksFFN_phase_and_error_le`: phase/embedding error bound for `ckksFFN`.
* `Cslib.Crypto.RLWE.CKKS.validTransformerBlockDiags_encodeTransformerBlockDiags`: canonical
  diagonal encoding achieves `ε_diag = 2 ^ m / 2` across all seven matmul stages.
* `Cslib.Crypto.RLWE.CKKS.ckksTransformerBlock_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksTransformerBlock_error_le`: end-to-end phase/embedding
  and approximate decryption error bounds for `ckksTransformerBlock`.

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

open Cslib.Crypto.RLWE
open Cslib.ForMathlib (softmax)

/-! ### Shared Private Helpers -/

private theorem slot_le_of_entry_le {m r : ℕ} (hr : r * r = 2 ^ m / 2)
    {M : Matrix (Fin r) (Fin r) ℝ} {B : ℝ} (hM : ∀ i j, |M i j| ≤ B) (j : Fin (2 ^ m / 2)) :
    |matToVec M ((finCongr hr).symm j)| ≤ B := by
  obtain ⟨⟨i₀, l₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  simpa only [← heq, matToVec_finProdFinEquiv] using hM i₀ l₀

private theorem slot_norm_le_of_entry_le {m r : ℕ} (hr : r * r = 2 ^ m / 2)
    {M : Matrix (Fin r) (Fin r) ℝ} {B : ℝ} (hM : ∀ i j, |M i j| ≤ B) (j : Fin (2 ^ m / 2)) :
    ‖((matToVec M ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ B := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using slot_le_of_entry_le hr hM j

private theorem ckksMatMul_real_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r) {M_A M_B E_A E_B ε_diag : ℝ}
    (hk : ValidMatMulKeys P ℓ hr s_key keys) (hd : ValidMatMulDiags P ℓ hr ε_diag diags)
    (ct_A ct_B : Ciphertext (2 ^ m) (P.q (ℓ + 3))) (v_A v_B : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℝ)
    (hpA : ct_A.phase (castPoly s_key) = castPoly v_A)
    (hpB : ct_B.phase (castPoly s_key) = castPoly v_B)
    (hMA : ∀ i j, |A i j| ≤ M_A) (hMB : ∀ i j, |B i j| ≤ M_B)
    (hEA : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
      (P.Δ (ℓ + 3) : ℂ) * ((matToVec A ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_A)
    (hEB : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_B j -
      (P.Δ (ℓ + 3) : ℂ) * ((matToVec B ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_B) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (RLWE.materializeCiphertext (ckksMatMul P ℓ hr keys diags ct_A ct_B)).phase
        (castPoly s_key) = castPoly v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((matToVec (A * B) ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
        ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag := by
  obtain ⟨v', hp', he'⟩ := ckksMatMul_phase_and_error_le P ℓ hr s_key keys diags hk hd ct_A ct_B
    v_A v_B (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) (fun _ => hpA) (fun _ => hpB)
    (fun i j => by simpa using hMA i j) (fun i j => by simpa using hMB i j)
    (fun j => by simpa [matToVec, Matrix.vec] using hEA j)
    (fun j => by simpa [matToVec, Matrix.vec] using hEB j)
  have hmap :
      A.map Complex.ofRealHom * B.map Complex.ofRealHom = (A * B).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨v', by simpa only [RLWE.materializeCiphertext_eq] using hp', fun j => ?_⟩
  obtain ⟨⟨a, b⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
  have h := he' j
  rw [hmap] at h
  simpa only [← heq, matToVec_finProdFinEquiv, Matrix.map_apply, Complex.ofRealHom_eq_coe] using h

private theorem ckksDropLevels_mat_phase_and_error_le {m r s ℓ ℓ' : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound) (hℓ : ℓ' = ℓ + s)
    (ct : Ciphertext (2 ^ m) (P.q ℓ')) (v : Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin r) (Fin r) ℝ) {B E : ℝ} (hM : ∀ i j, |M i j| ≤ B)
    (hp : ct.phase (castPoly s_key) = castPoly v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
      (P.Δ ℓ' : ℂ) * ((matToVec M ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDropLevels P s ℓ (congrArg P.q hℓ ▸ ct)).phase (castPoly s_key) = castPoly v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((matToVec M ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
        dropLevelsErr P B s ℓ E := by
  obtain ⟨hpc, hec⟩ := phase_cast_level P hℓ hp hE
  exact ckksDropLevels_phase_and_error_le P s ℓ (fun _ => hs) _ v
    (fun j => matToVec M ((finCongr hr).symm j)) (fun _ => slot_le_of_entry_le hr hM) hpc hec

/-! ### 1. Row-Wise RMSNorm via Sparse Diagonal Row Sums -/

/-- Exact row-wise RMSNorm applying `CKKS.rmsNorm ε` independently to each row of `X`. -/
@[expose] noncomputable def exactRowRmsNorm {r : ℕ} (ε : ℝ)
    (X : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => rmsNorm ε (X i) j

/-- Analytic Wilkes approximation of `exactRowRmsNorm`, applying `CKKS.rmsNormApprox` per row. -/
@[expose] noncomputable def rowRmsNormApprox {r : ℕ} (r_rms : ℕ) (s ε : ℝ)
    (X : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => rmsNormApprox r_rms s ε (X i) j

private theorem abs_rowRmsNormApprox_entry_le {r r_rms : ℕ} {s ε B c_lo : ℝ}
    {X : Matrix (Fin r) (Fin r) ℝ} (hX : ∀ i j, |X i j| ≤ B) (hc_lo : r_rms ≠ 0 → 0 < c_lo)
    (hlo : r_rms ≠ 0 → ∀ i, c_lo ≤ s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε))
    (hs4 : r_rms ≠ 0 → ∀ i, s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε) ≤ 4) (i j : Fin r) :
    |rowRmsNormApprox r_rms s ε X i j| ≤
      Real.sqrt s * B * (if r_rms = 0 then 1 else (Real.sqrt c_lo)⁻¹) := by
  simp only [rowRmsNormApprox, Matrix.of_apply, rmsNormApprox, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg s)]
  rw [show |X i j| * (Real.sqrt s * |invSqrtApprox r_rms _|) =
    Real.sqrt s * |X i j| * |invSqrtApprox r_rms _| by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hX i j) (Real.sqrt_nonneg s))
    (abs_invSqrt_scaled_le hc_lo (fun h => hlo h i) (fun h => hs4 h i))
    (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg s) ((abs_nonneg _).trans (hX i j)))

/-- Closed-form canonical-embedding `ℓ_∞` error bound for `ckksRowRmsNorm` from input bound `B`,
scaled row mean-square lower bound `c_lo`, Wilkes radius `M_b`, and input error `E_in`. -/
@[expose] noncomputable def ckksRowRmsNormErr {m : ℕ} (P : LeveledParams m)
    (r r_rms ℓ : ℕ) (s B c_lo M_b E_in : ℝ) : ℝ :=
  let E_sq := mulRescaleErr P (ℓ + 2 * r_rms + 2) B B E_in E_in
  let E_sms := sparseDiagLinearRescaleErr m (P.q (ℓ + 2 * r_rms + 2)) (P.q (ℓ + 2 * r_rms + 1))
    P.b (P.ksLen (ℓ + 2 * r_rms + 2)) (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1)
    (P.Δ (ℓ + 2 * r_rms + 2)) |s| (B ^ 2) E_sq (((2 ^ m : ℕ) : ℝ) / 2)
  let E_inv := ckksInvSqrtErr P M_b r_rms (ℓ + 1) (E_sms + 1 / 2)
  let E_xd := dropLevelsErr P B (2 * r_rms + 1) (ℓ + 2) E_in
  let E_xs := linCombErr P (ℓ + 1) ![Real.sqrt s] B E_xd
  mulRescaleErr P ℓ (Real.sqrt s * B) (if r_rms = 0 then 1 else (Real.sqrt c_lo)⁻¹) E_xs E_inv

/-- Depth-`2 * r_rms + 3` leveled homomorphic CKKS row-wise RMSNorm evaluating
`rowRmsNormApprox r_rms s ε` from level `ℓ + 2 * r_rms + 3` to level `ℓ`, using at most
`2 * r - 2` nonzero rotation keys (skipping key-switching at offset `0`) and materializing
every intermediate and output ciphertext. -/
noncomputable def ckksRowRmsNorm {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r_rms ℓ : ℕ)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r_rms + 2))
      (P.ksLen (ℓ + 2 * r_rms + 2)))
    (s ε : ℝ) (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r_rms + 3))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_sq := RLWE.materializeCiphertext (mulRescale P rlk (ℓ + 2 * r_rms + 2) ct_X ct_X)
  let ct_sms := RLWE.materializeCiphertext
    (ckksRowSumScaled P hr (ℓ + 2 * r_rms + 1) rotRow (s / (r : ℝ)) ct_sq)
  let ct_u := RLWE.materializeCiphertext (ct_sms + ckksScalar P (ℓ + 2 * r_rms + 1) (s * ε))
  let ct_inv := ckksInvSqrt P rlk r_rms (ℓ + 1)
    (congrArg P.q (by omega : ℓ + 2 * r_rms + 1 = ℓ + 1 + 2 * r_rms) ▸ ct_u)
  let ct_xd := ckksDropLevels P (2 * r_rms + 1) (ℓ + 2)
    (congrArg P.q (by omega : ℓ + 2 * r_rms + 3 = ℓ + 2 + (2 * r_rms + 1)) ▸ ct_X)
  let ct_xs := RLWE.materializeCiphertext (ckksLinCombRescale P (ℓ + 1) ![Real.sqrt s] ![ct_xd])
  RLWE.materializeCiphertext (mulRescale P rlk ℓ ct_xs ct_inv)

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksRowRmsNorm` against
`rowRmsNormApprox r_rms s ε X`. Relin-key and input-phase premises are guarded by `0 < r →`, and
Wilkes and rotation-key (`hrk`, vacuous for `r ≤ 1`) premises by `r_rms ≠ 0 →`. -/
theorem ckksRowRmsNorm_phase_and_error_le {m r r_rms ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 0 < r → P.ValidRelinKeys s_key rlk)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r_rms + 2))
      (P.ksLen (ℓ + 2 * r_rms + 2)))
    (hrk : r_rms ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 2 * r_rms + 2)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r_rms + 2)) s_key)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
            (castPoly (q := P.q (ℓ + 2 * r_rms + 2)) s_key)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (s ε : ℝ) (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r_rms + 3)))
    (v_X : Negacyclic ℤ (2 ^ m)) (X : Matrix (Fin r) (Fin r) ℝ) {B c_lo M_b E_in : ℝ}
    (hX : ∀ i j : Fin r, |X i j| ≤ B) (hc_lo : 0 < r → r_rms ≠ 0 → 0 < c_lo)
    (hlo : r_rms ≠ 0 → ∀ i : Fin r, c_lo ≤ s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε))
    (hs4 : r_rms ≠ 0 → ∀ i : Fin r, s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε) ≤ 4)
    (hM_b : r_rms ≠ 0 → ∀ i : Fin r, |s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hph : 0 < r → ct_X.phase (castPoly (q := P.q (ℓ + 2 * r_rms + 3)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r_rms + 3)) v_X)
    (hE : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v_X j -
      (P.Δ (ℓ + 2 * r_rms + 3) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksRowRmsNorm P hr rlk r_rms ℓ rotRow s ε ct_X).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((matToVec (rowRmsNormApprox r_rms s ε X) ((finCongr hr).symm j) : ℝ) :
          ℂ)‖ ≤ ckksRowRmsNormErr P r r_rms ℓ s B c_lo M_b E_in := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨_, (castPoly_centerLiftPoly _).symm, fun j => ((finCongr hr).symm j).elim0⟩
  let u i := s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε)
  let ct_sq := RLWE.materializeCiphertext (mulRescale P rlk (ℓ + 2 * r_rms + 2) ct_X ct_X)
  let ct_u := RLWE.materializeCiphertext (RLWE.materializeCiphertext (ckksRowSumScaled P hr
    (ℓ + 2 * r_rms + 1) rotRow (s / (r : ℝ)) ct_sq) + ckksScalar P (ℓ + 2 * r_rms + 1) (s * ε))
  let E_sms := sparseDiagLinearRescaleErr m (P.q (ℓ + 2 * r_rms + 2)) (P.q (ℓ + 2 * r_rms + 1))
    P.b (P.ksLen (ℓ + 2 * r_rms + 2)) (if 1 < r then P.kskBound else 0) P.secretBound (2 * r - 1)
    (P.Δ (ℓ + 2 * r_rms + 2)) |s| (B ^ 2) (mulRescaleErr P (ℓ + 2 * r_rms + 2) B B E_in E_in)
    (((2 ^ m : ℕ) : ℝ) / 2)
  obtain ⟨v_inv, hp_inv, he_inv⟩ : ∃ v_inv : Negacyclic ℤ (2 ^ m), (ckksInvSqrt P rlk r_rms (ℓ + 1)
      (congrArg P.q (by omega : ℓ + 2 * r_rms + 1 = ℓ + 1 + 2 * r_rms) ▸ ct_u)).phase
      (castPoly s_key) = castPoly v_inv ∧ ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_inv j -
      (P.Δ (ℓ + 1) : ℂ) * (invSqrtApprox r_rms (u (finProdFinEquiv.symm
        ((finCongr hr).symm j)).1) : ℂ)‖ ≤ ckksInvSqrtErr P M_b r_rms (ℓ + 1) (E_sms + 1 / 2) := by
    by_cases hrms : r_rms = 0
    · exact ckksInvSqrt_phase_and_error_le P (fun _ => hrlk hr_pos) _ 0 _ (absurd hrms)
        (absurd hrms) (absurd hrms)
    obtain ⟨v_sq, hp_sq, he_sq⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P (hrlk hr_pos)
      ct_X ct_X v_X v_X _ _ (slot_norm_le_of_entry_le hr hX) (slot_norm_le_of_entry_le hr hX)
      (hph hr_pos) (hph hr_pos) hE hE
    obtain ⟨vs, ps, es⟩ := ckksRowSumScaled_phase_and_error_le P hr (ℓ + 2 * r_rms + 1)
      s_key (fun _ => (hrlk hr_pos).secret_le) rotRow (hrk hrms) (s / (r : ℝ)) ct_sq v_sq
      (Matrix.of fun i l => X i l ^ 2) (fun _ => by simpa only [ct_sq,
        RLWE.materializeCiphertext_eq] using hp_sq) (fun i l => (abs_pow (X i l) 2).symm ▸
        pow_le_pow_left₀ (abs_nonneg _) (hX i l) 2) (fun j => by
        obtain ⟨⟨i₀, l₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
        simpa only [← heq, matToVec_finProdFinEquiv, Matrix.of_apply, sq, Complex.ofReal_mul]
          using he_sq j)
    obtain ⟨ve, pe, ee⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ + 2 * r_rms + 1) s_key (s * ε)
    obtain ⟨hpc, hec⟩ := phase_cast_level P (by omega : ℓ + 2 * r_rms + 1 = ℓ + 1 + 2 * r_rms)
      (by simpa only [ct_u, RLWE.materializeCiphertext_eq, Ciphertext.phase_add, pe, map_add]
        using congrArg (· + castPoly ve) ps : ct_u.phase (castPoly s_key) = castPoly (vs + ve))
      (t := fun j => u (finProdFinEquiv.symm ((finCongr hr).symm j)).1) fun j => by
        rw [show u _ = s / (r : ℝ) * (∑ l, X _ l ^ 2) + s * ε from (mul_add s _ ε).trans
          (congrArg (· + s * ε) ((mul_div_assoc s _ _).symm.trans (div_mul_eq_mul_div s _ _).symm)),
          map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
        exact (norm_add_le _ _).trans (add_le_add (by simpa only [Matrix.of_apply, abs_div,
          (Nat.add_assoc (ℓ + 2 * r_rms) 1 1), (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)),
          (div_mul_cancel₀ |s| ((Nat.cast_ne_zero (R := ℝ)).mpr hr_pos.ne'))] using es j) (ee j))
    exact ckksInvSqrt_phase_and_error_le P (fun _ => hrlk hr_pos) _ (vs + ve) _
      (fun _ _ => hM_b hrms _) (fun _ => hpc) (fun _ => hec)
  obtain ⟨v_xd, hp_xd, he_xd⟩ := ckksDropLevels_mat_phase_and_error_le P hr (hrlk hr_pos).secret_le
    (by omega : ℓ + 2 * r_rms + 3 = ℓ + 2 + (2 * r_rms + 1)) ct_X v_X X hX (hph hr_pos) hE
  obtain ⟨v_xs, hp_xs, he_xs⟩ := ckksLinCombRescale_singleton_phase_and_error_le P
    (hrlk hr_pos).secret_le (Real.sqrt s) _ v_xd _ (slot_le_of_entry_le hr hX) hp_xd he_xd
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P (hrlk hr_pos)
    (RLWE.materializeCiphertext (ckksLinCombRescale P (ℓ + 1) ![Real.sqrt s] ![_])) _ v_xs v_inv
    _ _ (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      (abs_of_nonneg (Real.sqrt_nonneg s))] using
      mul_le_mul_of_nonneg_left (slot_le_of_entry_le hr hX j) (Real.sqrt_nonneg s))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_invSqrt_scaled_le (hc_lo hr_pos) (fun h => hlo h _) (fun h => hs4 h _))
    (by rwa [RLWE.materializeCiphertext_eq]) hp_inv he_xs he_inv
  refine ⟨v', by simpa only [ckksRowRmsNorm, ct_u, ct_sq, RLWE.materializeCiphertext_eq] using hp',
    fun j => le_trans (le_of_eq (congrArg (fun z => ‖embedInt _ v' j - (P.Δ ℓ : ℂ) * z‖) (by
      simp only [rowRmsNormApprox, matToVec, rmsNormApprox]
      exact (congrArg (fun z : ℝ => (z : ℂ)) ((mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (mul_comm _ _)))).trans (Complex.ofReal_mul _ _)))) (he' j)⟩

/-- End-to-end slotwise decryption error bound for `ckksRowRmsNorm` against
`exactRowRmsNorm ε X`. -/
theorem decrypt_ckksRowRmsNorm_error_le {m r r_rms ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r_rms + 2))
      (P.ksLen (ℓ + 2 * r_rms + 2)))
    (hrk : r_rms ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
      ∃ e : Fin (P.ksLen (ℓ + 2 * r_rms + 2)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r_rms + 2)) s_key)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five)
            (castPoly (q := P.q (ℓ + 2 * r_rms + 2)) s_key)) (rotRow δ) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (s ε : ℝ) (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r_rms + 3)))
    (v_X : Negacyclic ℤ (2 ^ m)) (X : Matrix (Fin r) (Fin r) ℝ) {B c_lo M_b E_in : ℝ}
    (hs : 0 < s) (hX : ∀ i j : Fin r, |X i j| ≤ B) (i j : Fin r)
    (hms : r_rms = 0 → 0 < (∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε)
    (hc_lo : r_rms ≠ 0 → 0 < c_lo)
    (hlo : r_rms ≠ 0 → ∀ i : Fin r, c_lo ≤ s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε))
    (hs2 : r_rms ≠ 0 → ∀ i : Fin r, s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε) ≤ 2)
    (hM_b : r_rms ≠ 0 → ∀ i : Fin r, |s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hph : ct_X.phase (castPoly (q := P.q (ℓ + 2 * r_rms + 3)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r_rms + 3)) v_X)
    (hE : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v_X j -
      (P.Δ (ℓ + 2 * r_rms + 3) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (B * (Real.sqrt s * (if r_rms = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
      ckksRowRmsNormErr P r r_rms ℓ s B c_lo M_b E_in < (P.q ℓ : ℝ) / 2) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRowRmsNorm P hr rlk r_rms ℓ rotRow s ε ct_X) (finCongr hr (finProdFinEquiv (i, j))) -
      (exactRowRmsNorm ε X i j : ℂ)‖ ≤
      ckksRowRmsNormErr P r r_rms ℓ s B c_lo M_b E_in / P.Δ ℓ +
        |exactRowRmsNorm ε X i j| *
          |s * ((∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε) - 1| ^ (2 ^ r_rms) := by
  have hms_pos : 0 < (∑ l : Fin r, X i l ^ 2) / (r : ℝ) + ε := by
    by_cases hrms : r_rms = 0
    · exact hms hrms
    · exact pos_of_mul_pos_right ((hc_lo hrms).trans_le (hlo hrms i)) hs.le
  refine decrypt_real_approx_le P
    (ckksRowRmsNorm_phase_and_error_le P hr (fun _ => hrlk) rotRow hrk s ε ct_X v_X X hX
      (fun _ => hc_lo) hlo (fun h i' => (hs2 h i').trans (by norm_num)) hM_b (fun _ => hph) hE)
    (fun j' => ?_) hnowrap (finCongr hr (finProdFinEquiv (i, j))) ?_
  · obtain ⟨⟨i₀, l₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j')
    rw [← heq, matToVec_finProdFinEquiv, rowRmsNormApprox, Matrix.of_apply, rmsNormApprox,
      abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hs)]
    exact mul_le_mul (hX i₀ l₀) (mul_le_mul_of_nonneg_left
      (abs_invSqrt_scaled_le hc_lo (fun h => hlo h i₀)
        (fun h => (hs2 h i₀).trans (by norm_num))) (Real.sqrt_nonneg s)) (by positivity)
      ((abs_nonneg _).trans (hX i₀ l₀))
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Equiv.symm_apply_apply, matToVec_finProdFinEquiv, exactRowRmsNorm,
      rowRmsNormApprox, Matrix.of_apply] using
      abs_rmsNormApprox_sub_rmsNorm_le (X i) j hs hms_pos (fun h => hs2 h i)

/-! ### 2. Encrypted SiLU Feed-Forward Sub-Block -/

/-- Exact SiLU feed-forward sub-block `FFN(H) = SiLU(H * W₁) * W₂`. -/
@[expose] noncomputable def exactFFN {r : ℕ} (H W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun i j => silu ((H * W₁) i j)) * W₂

/-- Analytic approximation of `exactFFN` using `CKKS.siluApprox`. -/
@[expose] noncomputable def ffnApprox {r : ℕ} (r_exp r_inv : ℕ) (c_silu : ℝ)
    (H W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun i j => siluApprox r_exp r_inv c_silu ((H * W₁) i j)) * W₂

/-- Closed-form worst-case canonical-embedding error bound for `ckksFFN`. -/
@[expose] noncomputable def ckksFFNErr {m : ℕ} (P : LeveledParams m) (r r_exp r_inv ℓ : ℕ)
    (c_silu M_H M_W1 M_W2 E_H E_W1 E_W2 B_ffn M_y_silu ε_diag : ℝ) : ℝ :=
  let ℓ_silu := ℓ + 3
  let ℓ_h1 := ℓ_silu + r_exp + r_inv + 4
  let E_z1 := ckksMatMulErr P ℓ_h1 r M_H M_W1 E_H E_W1 ε_diag
  let E_g := ckksSiluErr P r_exp r_inv c_silu B_ffn M_y_silu ℓ_silu E_z1
  let M_g := B_ffn * (|c_silu| * ∏ i : Fin r_inv, (1 + M_y_silu ^ (2 ^ i.val)))
  ckksMatMulErr P ℓ r M_g M_W2 E_g E_W2 ε_diag

/-- Depth-`r_exp + r_inv + 10` leveled homomorphic CKKS SiLU feed-forward sub-block computing
`ffnApprox r_exp r_inv c_silu H W₁ W₂` from level `ℓ + 3 + r_exp + r_inv + 4 + 3` to `ℓ`. -/
noncomputable def ckksFFN {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r_exp r_inv ℓ : ℕ)
    (keys1 : MatMulKeys P (ℓ + 3 + r_exp + r_inv + 4)) (diags1 : MatMulDiags m r)
    (keys2 : MatMulKeys P ℓ) (diags2 : MatMulDiags m r) (c_silu : ℝ)
    (ct_H ct_W1 : Ciphertext (2 ^ m) (P.q (ℓ + 3 + r_exp + r_inv + 4 + 3)))
    (ct_W2 : Ciphertext (2 ^ m) (P.q (ℓ + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_Z1 := RLWE.materializeCiphertext
    (ckksMatMul P (ℓ + 3 + r_exp + r_inv + 4) hr keys1 diags1 ct_H ct_W1)
  let ct_G := RLWE.materializeCiphertext (ckksSilu P rlk r_exp r_inv c_silu (ℓ + 3) ct_Z1)
  RLWE.materializeCiphertext (ckksMatMul P ℓ hr keys2 diags2 ct_G ct_W2)

/-- Phase identity and canonical-embedding error bound for `ckksFFN` against `ffnApprox`. -/
theorem ckksFFN_phase_and_error_le {m r r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 0 < r → P.ValidRelinKeys s_key rlk)
    (keys1 : MatMulKeys P (ℓ + 3 + r_exp + r_inv + 4)) (diags1 : MatMulDiags m r)
    (keys2 : MatMulKeys P ℓ) (diags2 : MatMulDiags m r)
    {ε_diag M_H M_W1 M_W2 E_H E_W1 E_W2 B_ffn M_y_silu : ℝ}
    (hkeys1 : ValidMatMulKeys P (ℓ + 3 + r_exp + r_inv + 4) hr s_key keys1)
    (hdiags1 : ValidMatMulDiags P (ℓ + 3 + r_exp + r_inv + 4) hr ε_diag diags1)
    (hkeys2 : ValidMatMulKeys P ℓ hr s_key keys2)
    (hdiags2 : ValidMatMulDiags P ℓ hr ε_diag diags2) (c_silu : ℝ)
    (ct_H ct_W1 : Ciphertext (2 ^ m) (P.q (ℓ + 3 + r_exp + r_inv + 4 + 3)))
    (ct_W2 : Ciphertext (2 ^ m) (P.q (ℓ + 3)))
    (v_H v_W1 v_W2 : Negacyclic ℤ (2 ^ m)) (H W₁ W₂ : Matrix (Fin r) (Fin r) ℝ)
    (hph_H : 0 < r → ct_H.phase (castPoly s_key) = castPoly v_H)
    (hph_W1 : 0 < r → ct_W1.phase (castPoly s_key) = castPoly v_W1)
    (hph_W2 : 0 < r → ct_W2.phase (castPoly s_key) = castPoly v_W2)
    (hM_H : ∀ i j : Fin r, |H i j| ≤ M_H) (hM_W1 : ∀ i j : Fin r, |W₁ i j| ≤ M_W1)
    (hM_W2 : ∀ i j : Fin r, |W₂ i j| ≤ M_W2)
    (hE_H : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v_H j -
      (P.Δ (ℓ + 3 + r_exp + r_inv + 4 + 3) : ℂ) *
        ((matToVec H ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_H)
    (hE_W1 : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v_W1 j -
      (P.Δ (ℓ + 3 + r_exp + r_inv + 4 + 3) : ℂ) *
        ((matToVec W₁ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W1)
    (hE_W2 : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v_W2 j -
      (P.Δ (ℓ + 3) : ℂ) * ((matToVec W₂ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W2)
    (hB_ffn : ∀ i j : Fin r, |(H * W₁) i j| ≤ B_ffn)
    (hM_y : r_inv ≠ 0 → ∀ i j : Fin r, |1 - c_silu * (1 + expApprox r_exp (-(H * W₁) i j))| ≤
      M_y_silu) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksFFN P hr rlk r_exp r_inv ℓ keys1 diags1 keys2 diags2 c_silu ct_H ct_W1 ct_W2).phase
        (castPoly s_key) = castPoly v' ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((matToVec (ffnApprox r_exp r_inv c_silu H W₁ W₂)
          ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
        ckksFFNErr P r r_exp r_inv ℓ c_silu M_H M_W1 M_W2 E_H E_W1 E_W2 B_ffn M_y_silu ε_diag :=
  by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨centerLiftPoly ((ckksFFN P hr rlk r_exp r_inv ℓ keys1 diags1 keys2 diags2 c_silu
        ct_H ct_W1 ct_W2).phase (castPoly s_key)),
      (castPoly_centerLiftPoly _).symm, fun j => ((finCongr hr).symm j).elim0⟩
  let G : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => siluApprox r_exp r_inv c_silu ((H * W₁) i j)
  obtain ⟨v_z1, hp_z1, he_z1⟩ := ckksMatMul_real_phase_and_error_le P hr keys1 diags1
    hkeys1 hdiags1 ct_H ct_W1 v_H v_W1 H W₁ (hph_H hr_pos) (hph_W1 hr_pos) hM_H hM_W1 hE_H hE_W1
  obtain ⟨v_g, hp_g, he_g⟩ := ckksSilu_phase_and_error_le P (hrlk hr_pos) c_silu _ v_z1
    (fun j => matToVec (H * W₁) ((finCongr hr).symm j)) hp_z1
    (slot_le_of_entry_le hr hB_ffn) he_z1
    (fun hri j => by
      obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [← heq, matToVec_finProdFinEquiv] using hM_y hri i₀ j₀)
  have hM_G (i j : Fin r) :
      |G i j| ≤ B_ffn * (|c_silu| * ∏ k : Fin r_inv, (1 + M_y_silu ^ (2 ^ k.val))) := by
    simp only [G, Matrix.of_apply, siluApprox, sigmoidApprox, abs_mul]
    exact mul_le_mul (hB_ffn i j) (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_invApprox_le_of_le (K := ℝ) (r := r_inv)
            (fun hri => by simpa only [Real.norm_eq_abs] using hM_y hri i j))
      (abs_nonneg c_silu)) (by positivity) ((abs_nonneg _).trans (hB_ffn i j))
  exact ckksMatMul_real_phase_and_error_le P hr keys2 diags2 hkeys2 hdiags2
    (RLWE.materializeCiphertext (ckksSilu P rlk r_exp r_inv c_silu (ℓ + 3) _)) ct_W2 v_g v_W2 G W₂
    (by simpa only [RLWE.materializeCiphertext_eq] using hp_g) (hph_W2 hr_pos) hM_G hM_W2
    (fun j => by
      obtain ⟨⟨i₀, j₀⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm j)
      simpa only [← heq, matToVec_finProdFinEquiv, G, Matrix.of_apply] using he_g j) hE_W2

/-! ### 3. End-to-End Encrypted Pre-RMSNorm Transformer Encoder Block -/

/-- Exact Pre-RMSNorm Transformer encoder block. -/
@[expose] noncomputable def exactTransformerBlock {r : ℕ} (ε : ℝ)
    (X W_Q W_K W_V W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let X_n1 := exactRowRmsNorm ε X
  let H₁ := X + exactAttention (X_n1 * W_Q) (X_n1 * W_K) (X_n1 * W_V)
  H₁ + exactFFN (exactRowRmsNorm ε H₁) W₁ W₂

/-- Analytic approximation matching the polynomial circuit evaluated by `ckksTransformerBlock`. -/
@[expose] noncomputable def transformerBlockApprox {r : ℕ} (r_rms r_exp r_inv : ℕ)
    (s ε c_sm c_silu : ℝ) (X W_Q W_K W_V W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  let X_n1 := rowRmsNormApprox r_rms s ε X
  let S := Matrix.of fun i j => ((1 / Real.sqrt r) • ((X_n1 * W_Q) * (X_n1 * W_K).transpose)) i j -
    c_sm
  let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (X_n1 * W_V)
  H₁ + ffnApprox r_exp r_inv c_silu (rowRmsNormApprox r_rms s ε H₁) W₁ W₂

/-- Rotation and matrix-multiplication key bundle for `ckksTransformerBlock`. -/
structure TransformerBlockKeys {m : ℕ} (P : LeveledParams m) (r_rms r_exp r_inv ℓ : ℕ) where
  /-- Nonzero row-sum rotation keys for Sub-block 1 Pre-RMSNorm. -/
  rotRms1 : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
    (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3 + 2 * r_rms + 2))
    (P.ksLen (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3 +
      2 * r_rms + 2))
  /-- MatMul keys for `Q = X_n1 * W_Q`. -/
  keysQ : MatMulKeys P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 9))
  /-- MatMul keys for `K = X_n1 * W_K`. -/
  keysK : MatMulKeys P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10))
  /-- MatMul keys for `V = X_n1 * W_V`. -/
  keysV : MatMulKeys P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10))
  /-- Transpose rotation keys inside `ckksSelfAttention`. -/
  rotK : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
    (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))
    (P.ksLen (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1))
  /-- Score matmul keys inside `ckksSelfAttention`. -/
  keysS : MatMulKeys P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1 + r_exp + 1)
  /-- Row-sum rotation keys inside `ckksSelfAttention`. -/
  rotRow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
    (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1))
    (P.ksLen (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1))
  /-- Context matmul keys inside `ckksSelfAttention`. -/
  keysO : MatMulKeys P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3))
  /-- Nonzero row-sum rotation keys for Sub-block 2 Pre-RMSNorm. -/
  rotRms2 : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m)
    (P.q (ℓ + (r_exp + r_inv + 10) + 2 * r_rms + 2))
    (P.ksLen (ℓ + (r_exp + r_inv + 10) + 2 * r_rms + 2))
  /-- First matmul keys inside `ckksFFN` (`H₁_n * W₁`). -/
  keysF1 : MatMulKeys P (ℓ + 3 + r_exp + r_inv + 4)
  /-- Second matmul keys inside `ckksFFN` (`G * W₂`). -/
  keysF2 : MatMulKeys P ℓ

/-- Validity predicate for `TransformerBlockKeys` under secret key `s_key`. -/
structure ValidTransformerBlockKeys {m r : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) (r_rms r_exp r_inv ℓ : ℕ) (s_key : Negacyclic ℤ (2 ^ m))
    (keys : TransformerBlockKeys P r_rms r_exp r_inv ℓ) : Prop where
  /-- Validity of nonzero row-sum rotation keys for Pre-RMSNorm 1. -/
  rotRms1_valid : r_rms ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
    ∃ e, IsKSK P.b (castPoly s_key)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s_key))
        (keys.rotRms1 δ) e ∧ ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Validity of `keysQ`. -/
  keysQ_valid : ValidMatMulKeys P _ hr s_key keys.keysQ
  /-- Validity of `keysK`. -/
  keysK_valid : ValidMatMulKeys P _ hr s_key keys.keysK
  /-- Validity of `keysV`. -/
  keysV_valid : ValidMatMulKeys P _ hr s_key keys.keysV
  /-- Validity of transpose rotation keys inside `ckksSelfAttention`. -/
  rotK_valid : ∀ δ ∈ castDiags hr (transposeDiags r), δ.val ≠ 0 →
    ∃ e, IsKSK P.b (castPoly s_key)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s_key))
        (keys.rotK δ) e ∧ ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Validity of `keysS`. -/
  keysS_valid : ValidMatMulKeys P _ hr s_key keys.keysS
  /-- Validity of row-sum rotation keys inside `ckksSelfAttention`. -/
  rotRow_valid : r_inv ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
    ∃ e, IsKSK P.b (castPoly s_key)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s_key))
        (keys.rotRow δ) e ∧ ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Validity of `keysO`. -/
  keysO_valid : ValidMatMulKeys P _ hr s_key keys.keysO
  /-- Validity of nonzero row-sum rotation keys for Pre-RMSNorm 2. -/
  rotRms2_valid : r_rms ≠ 0 → ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
    ∃ e, IsKSK P.b (castPoly s_key)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s_key))
        (keys.rotRms2 δ) e ∧ ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Validity of `keysF1`. -/
  keysF1_valid : ValidMatMulKeys P _ hr s_key keys.keysF1
  /-- Validity of `keysF2`. -/
  keysF2_valid : ValidMatMulKeys P ℓ hr s_key keys.keysF2

/-- Plaintext diagonal bundles for the seven `ckksMatMul` stages inside `ckksTransformerBlock`. -/
structure TransformerBlockDiags (m r : ℕ) where
  /-- Diagonals for `Q = X_n1 * W_Q`. -/
  diagsQ : MatMulDiags m r
  /-- Diagonals for `K = X_n1 * W_K`. -/
  diagsK : MatMulDiags m r
  /-- Diagonals for `V = X_n1 * W_V`. -/
  diagsV : MatMulDiags m r
  /-- Diagonals for `S = Q * Kᵀ / √r`. -/
  diagsS : MatMulDiags m r
  /-- Diagonals for `Attn = W * V`. -/
  diagsO : MatMulDiags m r
  /-- Diagonals for `Z₁ = H₁_n * W₁`. -/
  diagsF1 : MatMulDiags m r
  /-- Diagonals for `F = G * W₂`. -/
  diagsF2 : MatMulDiags m r

/-- Approximation validity predicate for all seven `MatMulDiags` inside `TransformerBlockDiags`.
-/
structure ValidTransformerBlockDiags {m r : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) (r_rms r_exp r_inv ℓ : ℕ) (ε_diag : ℝ)
    (diags : TransformerBlockDiags m r) : Prop where
  /-- Validity of `diagsQ`. -/
  diagsQ_valid : ValidMatMulDiags P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 9)) hr ε_diag diags.diagsQ
  /-- Validity of `diagsK`. -/
  diagsK_valid : ValidMatMulDiags P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10)) hr ε_diag diags.diagsK
  /-- Validity of `diagsV`. -/
  diagsV_valid : ValidMatMulDiags P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10)) hr ε_diag diags.diagsV
  /-- Validity of `diagsS`. -/
  diagsS_valid : ValidMatMulDiags P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1 + r_exp + 1)
    hr ε_diag diags.diagsS
  /-- Validity of `diagsO`. -/
  diagsO_valid : ValidMatMulDiags P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3))
    hr ε_diag diags.diagsO
  /-- Validity of `diagsF1`. -/
  diagsF1_valid : ValidMatMulDiags P (ℓ + 3 + r_exp + r_inv + 4) hr ε_diag diags.diagsF1
  /-- Validity of `diagsF2`. -/
  diagsF2_valid : ValidMatMulDiags P ℓ hr ε_diag diags.diagsF2

/-- Canonical CKKS encoding of all seven `MatMulDiags` inside `TransformerBlockDiags`. -/
noncomputable def encodeTransformerBlockDiags {m r : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) (r_rms r_exp r_inv ℓ : ℕ) : TransformerBlockDiags m r where
  diagsQ := encodeMatMulDiags hm P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 9)) hr
  diagsK := encodeMatMulDiags hm P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10)) hr
  diagsV := encodeMatMulDiags hm P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10)) hr
  diagsS := encodeMatMulDiags hm P
    (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + 3 + 1 + r_inv + 1 + r_exp + 1) hr
  diagsO := encodeMatMulDiags hm P (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3)) hr
  diagsF1 := encodeMatMulDiags hm P (ℓ + 3 + r_exp + r_inv + 4) hr
  diagsF2 := encodeMatMulDiags hm P ℓ hr

/-- `encodeTransformerBlockDiags` satisfies `ValidTransformerBlockDiags` with
`ε_diag = 2 ^ m / 2`. -/
theorem validTransformerBlockDiags_encodeTransformerBlockDiags {m r : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (hr : r * r = 2 ^ m / 2) (r_rms r_exp r_inv ℓ : ℕ) :
    ValidTransformerBlockDiags P hr r_rms r_exp r_inv ℓ (((2 ^ m : ℕ) : ℝ) / 2)
      (encodeTransformerBlockDiags hm P hr r_rms r_exp r_inv ℓ) :=
  ⟨validMatMulDiags_encodeMatMulDiags hm P _ hr, validMatMulDiags_encodeMatMulDiags hm P _ hr,
   validMatMulDiags_encodeMatMulDiags hm P _ hr, validMatMulDiags_encodeMatMulDiags hm P _ hr,
   validMatMulDiags_encodeMatMulDiags hm P _ hr, validMatMulDiags_encodeMatMulDiags hm P _ hr,
   validMatMulDiags_encodeMatMulDiags hm P _ hr⟩

/-- Closed-form worst-case canonical-embedding error bound for `ckksTransformerBlock`. -/
@[expose] noncomputable def ckksTransformerBlockErr {m : ℕ} (P : LeveledParams m)
    (r r_rms r_exp r_inv ℓ : ℕ) (s c_silu M_X M_W E_X E_W c_lo M_b B_sm M_y_sm B_ffn M_y_silu
      ε_diag : ℝ) : ℝ :=
  let d_rms := 2 * r_rms + 3
  let d_ffn := r_exp + r_inv + 10
  let ℓ_H1 := ℓ + d_ffn + d_rms
  let ℓ_KV := ℓ_H1 + d_ffn
  let ℓ_Q := ℓ_H1 + (r_exp + r_inv + 9)
  let M_inv := if r_rms = 0 then 1 else (Real.sqrt c_lo)⁻¹
  let M_n := Real.sqrt s * M_X * M_inv
  let E_Xn1 := ckksRowRmsNormErr P r r_rms (ℓ_KV + 3) s M_X c_lo M_b E_X
  let E_Q := ckksMatMulErr P ℓ_Q r M_n M_W (dropLevelsErr P M_n 1 (ℓ_Q + 3) E_Xn1) E_W ε_diag
  let E_KV := ckksMatMulErr P ℓ_KV r M_n M_W E_Xn1 E_W ε_diag
  let M_proj := (r : ℝ) * M_n * M_W
  let E_H1 := dropLevelsErr P M_X (d_ffn + 3 + d_rms) ℓ_H1 E_X +
    ckksSelfAttentionErr P r r_exp r_inv ℓ_H1 M_proj M_proj M_proj E_Q E_KV E_KV B_sm M_y_sm ε_diag
  let M_H1 := M_X + (r : ℝ) * (Real.exp B_sm * ∏ i : Fin r_inv, (1 + M_y_sm ^ (2 ^ i.val))) * M_proj
  let E_H1n := ckksRowRmsNormErr P r r_rms (ℓ + d_ffn) s M_H1 c_lo M_b E_H1
  dropLevelsErr P M_H1 (d_rms + d_ffn) ℓ E_H1 +
    ckksFFNErr P r r_exp r_inv ℓ c_silu (Real.sqrt s * M_H1 * M_inv) M_W M_W E_H1n E_W E_W
      B_ffn M_y_silu ε_diag

/-- Depth-`4 * r_rms + 2 * r_exp + 2 * r_inv + 29` leveled homomorphic CKKS Pre-RMSNorm
Transformer encoder block evaluating `transformerBlockApprox`, materializing shared
intermediates via `RLWE.materializeCiphertext`. -/
noncomputable def ckksTransformerBlock {m r : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r_rms r_exp r_inv ℓ : ℕ)
    (keys : TransformerBlockKeys P r_rms r_exp r_inv ℓ) (diags : TransformerBlockDiags m r)
    (s ε c_sm c_silu : ℝ)
    (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3 + (2 * r_rms + 3))))
    (ct_WQ : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 9) + 3)))
    (ct_WK ct_WV : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3)))
    (ct_W1 : Ciphertext (2 ^ m) (P.q (ℓ + 3 + r_exp + r_inv + 4 + 3)))
    (ct_W2 : Ciphertext (2 ^ m) (P.q (ℓ + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let d_rms := 2 * r_rms + 3
  let d_ffn := r_exp + r_inv + 10
  let ℓ_ffn := ℓ + d_ffn
  let ℓ_H1 := ℓ_ffn + d_rms
  let ℓ_KV := ℓ_H1 + d_ffn
  let ℓ_Q := ℓ_H1 + (r_exp + r_inv + 9)
  let ℓ_Xn1 := ℓ_KV + 3
  let ct_Xn1 := RLWE.materializeCiphertext (ckksRowRmsNorm P hr rlk r_rms ℓ_Xn1 keys.rotRms1 s ε
    ct_X)
  let ct_Xn1d := ckksDropLevels P 1 (ℓ_Q + 3)
    (congrArg P.q (by omega : ℓ_Xn1 = (ℓ_Q + 3) + 1) ▸ ct_Xn1)
  let ct_Q := RLWE.materializeCiphertext (ckksMatMul P ℓ_Q hr keys.keysQ diags.diagsQ ct_Xn1d ct_WQ)
  let ct_K := RLWE.materializeCiphertext (ckksMatMul P ℓ_KV hr keys.keysK diags.diagsK ct_Xn1 ct_WK)
  let ct_V := RLWE.materializeCiphertext (ckksMatMul P ℓ_KV hr keys.keysV diags.diagsV ct_Xn1 ct_WV)
  let ct_Attn := RLWE.materializeCiphertext (ckksSelfAttention P hr rlk r_exp r_inv ℓ_H1
    keys.rotK keys.keysS diags.diagsS keys.rotRow keys.keysO diags.diagsO c_sm
    (congrArg P.q (by omega : ℓ_Q = ℓ_H1 + 3 + 1 + r_inv + 1 + r_exp + 1 + 3) ▸ ct_Q)
    (congrArg P.q (by omega : ℓ_KV = ℓ_H1 + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) ▸ ct_K)
    (congrArg P.q (by omega : ℓ_KV = ℓ_H1 + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) ▸ ct_V))
  let ct_Xd := ckksDropLevels P (d_ffn + 3 + d_rms) ℓ_H1
    (congrArg P.q (by omega : ℓ_Xn1 + d_rms = ℓ_H1 + (d_ffn + 3 + d_rms)) ▸ ct_X)
  let ct_H1 := RLWE.materializeCiphertext (ct_Xd + ct_Attn)
  let ct_H1n := RLWE.materializeCiphertext (ckksRowRmsNorm P hr rlk r_rms ℓ_ffn keys.rotRms2 s ε
    ct_H1)
  let ct_F := ckksFFN P hr rlk r_exp r_inv ℓ keys.keysF1 diags.diagsF1 keys.keysF2 diags.diagsF2
    c_silu (congrArg P.q (by omega : ℓ_ffn = ℓ + 3 + r_exp + r_inv + 4 + 3) ▸ ct_H1n) ct_W1 ct_W2
  let ct_H1d := ckksDropLevels P (d_rms + d_ffn) ℓ
    (congrArg P.q (by omega : ℓ_H1 = ℓ + (d_rms + d_ffn)) ▸ ct_H1)
  RLWE.materializeCiphertext (ct_H1d + ct_F)

private theorem abs_matMul_entry_le {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ} {M_A M_B : ℝ}
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ i j, |B i j| ≤ M_B) (hM_A : 0 ≤ M_A) (i j : Fin r) :
    |(A * B) i j| ≤ (r : ℝ) * M_A * M_B := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin r, |A i k * B k j|
      ≤ ∑ _k : Fin r, M_A * M_B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hM_A
    _ = (r : ℝ) * M_A * M_B := by simp [mul_assoc]

private theorem phase_add_mat_le {m r ℓ : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    {s_key : Negacyclic ℤ (2 ^ m)} {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)}
    {v₁ v₂ : Negacyclic ℤ (2 ^ m)} {A B : Matrix (Fin r) (Fin r) ℝ} {E₁ E₂ : ℝ}
    (hp₁ : ct₁.phase (castPoly s_key) = castPoly v₁)
    (hp₂ : ct₂.phase (castPoly s_key) = castPoly v₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j -
      (P.Δ ℓ : ℂ) * ((matToVec A ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j -
      (P.Δ ℓ : ℂ) * ((matToVec B ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E₂) :
    (RLWE.materializeCiphertext (ct₁ + ct₂)).phase (castPoly s_key) = castPoly (v₁ + v₂) ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ + v₂) j -
        (P.Δ ℓ : ℂ) * ((matToVec (A + B) ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E₁ + E₂ := by
  simpa only [RLWE.materializeCiphertext_eq, matToVec, Function.comp_apply, Matrix.vec,
    Matrix.transpose_apply, Matrix.add_apply] using
    add_real_approx_phase_and_error_le P hp₁ hp₂ hE₁ hE₂

/-- Phase identity and canonical-embedding error bound for `ckksTransformerBlock` against
`transformerBlockApprox`. -/
theorem ckksTransformerBlock_phase_and_error_le {m r r_rms r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 0 < r → P.ValidRelinKeys s_key rlk)
    (keys : TransformerBlockKeys P r_rms r_exp r_inv ℓ) (diags : TransformerBlockDiags m r)
    {M_X M_W E_X E_W c_lo M_b B_sm M_y_sm B_ffn M_y_silu ε_diag : ℝ}
    (hkeys : ValidTransformerBlockKeys P hr r_rms r_exp r_inv ℓ s_key keys)
    (hdiags : ValidTransformerBlockDiags P hr r_rms r_exp r_inv ℓ ε_diag diags)
    (s ε c_sm c_silu : ℝ)
    (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3 + (2 * r_rms + 3))))
    (ct_WQ : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 9) + 3)))
    (ct_WK ct_WV : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3)))
    (ct_W1 : Ciphertext (2 ^ m) (P.q (ℓ + 3 + r_exp + r_inv + 4 + 3)))
    (ct_W2 : Ciphertext (2 ^ m) (P.q (ℓ + 3)))
    (v_X v_WQ v_WK v_WV v_W1 v_W2 : Negacyclic ℤ (2 ^ m))
    (X W_Q W_K W_V W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) (hMX : ∀ i j, |X i j| ≤ M_X)
    (hMQ : ∀ i j, |W_Q i j| ≤ M_W) (hMK : ∀ i j, |W_K i j| ≤ M_W)
    (hMV : ∀ i j, |W_V i j| ≤ M_W) (hM1 : ∀ i j, |W₁ i j| ≤ M_W) (hM2 : ∀ i j, |W₂ i j| ≤ M_W)
    (hph_X : 0 < r → ct_X.phase (castPoly s_key) = castPoly v_X)
    (hph_Q : 0 < r → ct_WQ.phase (castPoly s_key) = castPoly v_WQ)
    (hph_K : 0 < r → ct_WK.phase (castPoly s_key) = castPoly v_WK)
    (hph_V : 0 < r → ct_WV.phase (castPoly s_key) = castPoly v_WV)
    (hph_1 : 0 < r → ct_W1.phase (castPoly s_key) = castPoly v_W1)
    (hph_2 : 0 < r → ct_W2.phase (castPoly s_key) = castPoly v_W2)
    (hE_X : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_X j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3 +
        (2 * r_rms + 3)) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_X)
    (hE_Q : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WQ j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 9) + 3) : ℂ) *
        ((matToVec W_Q ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_K : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WK j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3) : ℂ) *
        ((matToVec W_K ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_V : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WV j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3) : ℂ) *
        ((matToVec W_V ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_1 : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_W1 j -
      (P.Δ (ℓ + 3 + r_exp + r_inv + 4 + 3) : ℂ) *
        ((matToVec W₁ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_2 : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_W2 j -
      (P.Δ (ℓ + 3) : ℂ) * ((matToVec W₂ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hc_lo : 0 < r → r_rms ≠ 0 → 0 < c_lo)
    (hlo1 : r_rms ≠ 0 → ∀ i, c_lo ≤ s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε))
    (hs41 : r_rms ≠ 0 → ∀ i, s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε) ≤ 4)
    (hMb1 : r_rms ≠ 0 → ∀ i, |s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hB_sm : let Xn := rowRmsNormApprox r_rms s ε X
      ∀ i j, |((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm| ≤ B_sm)
    (hMy_sm : r_inv ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      ∀ i, |1 - ∑ k, expApprox r_exp
        (((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i k - c_sm)| ≤ M_y_sm)
    (hlo2 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, c_lo ≤ s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε))
    (hs42 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε) ≤ 4)
    (hMb2 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, |s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hB_ffn : let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i j, |(rowRmsNormApprox r_rms s ε H₁ * W₁) i j| ≤ B_ffn)
    (hMy_silu : r_inv ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i j, |1 - c_silu * (1 + expApprox r_exp (-(rowRmsNormApprox r_rms s ε H₁ * W₁) i j))| ≤
        M_y_silu) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksTransformerBlock P hr rlk r_rms r_exp r_inv ℓ keys diags s ε c_sm c_silu
        ct_X ct_WQ ct_WK ct_WV ct_W1 ct_W2).phase (castPoly s_key) = castPoly v' ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((matToVec (transformerBlockApprox r_rms r_exp r_inv s ε c_sm c_silu
          X W_Q W_K W_V W₁ W₂) ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
        ckksTransformerBlockErr P r r_rms r_exp r_inv ℓ s c_silu M_X M_W E_X E_W c_lo M_b
          B_sm M_y_sm B_ffn M_y_silu ε_diag := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨_, (castPoly_centerLiftPoly _).symm, fun j => ((finCongr hr).symm j).elim0⟩
  let Xn := rowRmsNormApprox r_rms s ε X
  let S := Matrix.of fun i j => ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
  let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
  let M_n := Real.sqrt s * M_X * (if r_rms = 0 then 1 else (Real.sqrt c_lo)⁻¹)
  have hXn : ∀ i j, |Xn i j| ≤ M_n := abs_rowRmsNormApprox_entry_le hMX (hc_lo hr_pos) hlo1 hs41
  have hMn_nn : 0 ≤ M_n := (abs_nonneg _).trans (hXn ⟨0, hr_pos⟩ ⟨0, hr_pos⟩)
  have hM_H1 i j : |H₁ i j| ≤ M_X + (r : ℝ) * (Real.exp B_sm *
      ∏ k : Fin r_inv, (1 + M_y_sm ^ (2 ^ k.val))) * ((r : ℝ) * M_n * M_W) :=
    (abs_add_le _ _).trans (add_le_add (hMX i j) (abs_matMul_entry_le (fun a b =>
      abs_rowSoftmaxApprox_le ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) c_sm a b
        (hB_sm a b) (fun hr' => hMy_sm hr' a)) (abs_matMul_entry_le hXn hMV hMn_nn)
      (mul_nonneg (Real.exp_pos B_sm).le (Finset.prod_nonneg fun k _ =>
        have := (abs_nonneg _).trans (hMy_sm (Nat.ne_of_gt k.pos) ⟨0, hr_pos⟩)
        by positivity)) i j))
  let ℓ₁ := ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3)
  obtain ⟨vn, hpn, hen⟩ := ckksRowRmsNorm_phase_and_error_le P hr hrlk keys.rotRms1
    hkeys.rotRms1_valid s ε ct_X v_X X hMX hc_lo hlo1 hs41 hMb1 hph_X hE_X
  obtain ⟨vd, hpd, hed⟩ := ckksDropLevels_mat_phase_and_error_le P hr (hrlk hr_pos).secret_le
    (by omega : ℓ₁ + (r_exp + r_inv + 10) + 3 = (ℓ₁ + (r_exp + r_inv + 9) + 3) + 1) _ vn Xn hXn
    hpn hen
  obtain ⟨vQ, hpQ, heQ⟩ := ckksMatMul_real_phase_and_error_le P hr keys.keysQ diags.diagsQ
    hkeys.keysQ_valid hdiags.diagsQ_valid _ ct_WQ vd v_WQ Xn W_Q hpd (hph_Q hr_pos) hXn hMQ hed hE_Q
  obtain ⟨vK, hpK, heK⟩ := ckksMatMul_real_phase_and_error_le P hr keys.keysK diags.diagsK
    hkeys.keysK_valid hdiags.diagsK_valid _ ct_WK vn v_WK Xn W_K hpn (hph_K hr_pos) hXn hMK hen hE_K
  obtain ⟨vV, hpV, heV⟩ := ckksMatMul_real_phase_and_error_le P hr keys.keysV diags.diagsV
    hkeys.keysV_valid hdiags.diagsV_valid _ ct_WV vn v_WV Xn W_V hpn (hph_V hr_pos) hXn hMV hen hE_V
  obtain ⟨hpQc, heQc⟩ := phase_cast_level P (by omega : ℓ₁ + (r_exp + r_inv + 9) =
    ℓ₁ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3) hpQ heQ
  obtain ⟨hpKc, heKc⟩ := phase_cast_level P (by omega : ℓ₁ + (r_exp + r_inv + 10) =
    ℓ₁ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) hpK heK
  obtain ⟨hpVc, heVc⟩ := phase_cast_level P (by omega : ℓ₁ + (r_exp + r_inv + 10) =
    ℓ₁ + 3 + 1 + r_inv + 1 + r_exp + 1 + 3 + 1) hpV heV
  obtain ⟨vA, hpA, heA⟩ := ckksSelfAttention_phase_and_error_le P hr hrlk keys.rotK
    hkeys.rotK_valid keys.keysS diags.diagsS keys.rotRow hkeys.rotRow_valid keys.keysO diags.diagsO
    hkeys.keysS_valid hdiags.diagsS_valid hkeys.keysO_valid hdiags.diagsO_valid c_sm _ _ _ vQ vK vV
    (Xn * W_Q) (Xn * W_K) (Xn * W_V) (fun _ => hpQc) (fun _ => hpKc) (fun _ => hpVc)
    (abs_matMul_entry_le hXn hMQ hMn_nn) (abs_matMul_entry_le hXn hMK hMn_nn)
    (abs_matMul_entry_le hXn hMV hMn_nn) heQc heKc heVc hB_sm hMy_sm
  obtain ⟨vx, hpx, hex⟩ := ckksDropLevels_mat_phase_and_error_le P hr (hrlk hr_pos).secret_le
    (by omega : ℓ₁ + (r_exp + r_inv + 10) + 3 + (2 * r_rms + 3) =
      ℓ₁ + ((r_exp + r_inv + 10) + 3 + (2 * r_rms + 3))) ct_X v_X X hMX (hph_X hr_pos) hE_X
  obtain ⟨hpH, heH⟩ := phase_add_mat_le P hr hpx
    (by simpa only [RLWE.materializeCiphertext_eq] using hpA) hex heA
  obtain ⟨vHn, hpHn, heHn⟩ := ckksRowRmsNorm_phase_and_error_le P hr hrlk keys.rotRms2
    hkeys.rotRms2_valid s ε _ (vx + vA) H₁ hM_H1 hc_lo hlo2 hs42 hMb2 (fun _ => hpH) heH
  obtain ⟨hpHc, heHc⟩ := phase_cast_level P (by omega : ℓ + (r_exp + r_inv + 10) =
    ℓ + 3 + r_exp + r_inv + 4 + 3) (by simpa only [RLWE.materializeCiphertext_eq] using hpHn) heHn
  obtain ⟨vF, hpF, heF⟩ := ckksFFN_phase_and_error_le P hr hrlk keys.keysF1 diags.diagsF1
    keys.keysF2 diags.diagsF2 hkeys.keysF1_valid hdiags.diagsF1_valid hkeys.keysF2_valid
    hdiags.diagsF2_valid c_silu _ ct_W1 ct_W2 vHn v_W1 v_W2 _ W₁ W₂ (fun _ => hpHc) hph_1 hph_2
    (abs_rowRmsNormApprox_entry_le hM_H1 (hc_lo hr_pos) hlo2 hs42) hM1 hM2 heHc hE_1 hE_2
    hB_ffn hMy_silu
  obtain ⟨vh, hph', heh'⟩ := ckksDropLevels_mat_phase_and_error_le P hr (hrlk hr_pos).secret_le
    (by omega : ℓ₁ = ℓ + ((2 * r_rms + 3) + (r_exp + r_inv + 10))) _ (vx + vA) H₁ hM_H1 hpH heH
  refine ⟨vh + vF, ?_⟩
  simpa only [ckksTransformerBlock, ckksTransformerBlockErr, transformerBlockApprox, ℓ₁,
    RLWE.materializeCiphertext_eq, Xn, S, H₁, M_n] using phase_add_mat_le P hr hph' hpF heh' heF

/-- End-to-end slotwise approximate decryption error bound for `ckksTransformerBlock` against
`exactTransformerBlock`, adding the homomorphic bound `ckksTransformerBlockErr / P.Δ ℓ` to a
caller-supplied entrywise analytic bound `hE_blk`. -/
theorem decrypt_ckksTransformerBlock_error_le {m r r_rms r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (keys : TransformerBlockKeys P r_rms r_exp r_inv ℓ) (diags : TransformerBlockDiags m r)
    {M_X M_W E_X E_W c_lo M_b B_sm M_y_sm B_ffn M_y_silu ε_diag M_out E_blk : ℝ}
    (hkeys : ValidTransformerBlockKeys P hr r_rms r_exp r_inv ℓ s_key keys)
    (hdiags : ValidTransformerBlockDiags P hr r_rms r_exp r_inv ℓ ε_diag diags)
    (s ε c_sm c_silu : ℝ)
    (ct_X : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3 + (2 * r_rms + 3))))
    (ct_WQ : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 9) + 3)))
    (ct_WK ct_WV : Ciphertext (2 ^ m) (P.q (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) +
      (r_exp + r_inv + 10) + 3)))
    (ct_W1 : Ciphertext (2 ^ m) (P.q (ℓ + 3 + r_exp + r_inv + 4 + 3)))
    (ct_W2 : Ciphertext (2 ^ m) (P.q (ℓ + 3)))
    (v_X v_WQ v_WK v_WV v_W1 v_W2 : Negacyclic ℤ (2 ^ m))
    (X W_Q W_K W_V W₁ W₂ : Matrix (Fin r) (Fin r) ℝ) (hMX : ∀ i j, |X i j| ≤ M_X)
    (hMQ : ∀ i j, |W_Q i j| ≤ M_W) (hMK : ∀ i j, |W_K i j| ≤ M_W)
    (hMV : ∀ i j, |W_V i j| ≤ M_W) (hM1 : ∀ i j, |W₁ i j| ≤ M_W) (hM2 : ∀ i j, |W₂ i j| ≤ M_W)
    (hph_X : ct_X.phase (castPoly s_key) = castPoly v_X)
    (hph_Q : ct_WQ.phase (castPoly s_key) = castPoly v_WQ)
    (hph_K : ct_WK.phase (castPoly s_key) = castPoly v_WK)
    (hph_V : ct_WV.phase (castPoly s_key) = castPoly v_WV)
    (hph_1 : ct_W1.phase (castPoly s_key) = castPoly v_W1)
    (hph_2 : ct_W2.phase (castPoly s_key) = castPoly v_W2)
    (hE_X : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_X j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3 +
        (2 * r_rms + 3)) : ℂ) * ((matToVec X ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_X)
    (hE_Q : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WQ j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 9) + 3) : ℂ) *
        ((matToVec W_Q ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_K : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WK j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3) : ℂ) *
        ((matToVec W_K ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_V : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_WV j -
      (P.Δ (ℓ + (r_exp + r_inv + 10) + (2 * r_rms + 3) + (r_exp + r_inv + 10) + 3) : ℂ) *
        ((matToVec W_V ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_1 : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_W1 j -
      (P.Δ (ℓ + 3 + r_exp + r_inv + 4 + 3) : ℂ) *
        ((matToVec W₁ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hE_2 : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_W2 j -
      (P.Δ (ℓ + 3) : ℂ) * ((matToVec W₂ ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ E_W)
    (hc_lo : r_rms ≠ 0 → 0 < c_lo)
    (hlo1 : r_rms ≠ 0 → ∀ i, c_lo ≤ s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε))
    (hs41 : r_rms ≠ 0 → ∀ i, s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε) ≤ 4)
    (hMb1 : r_rms ≠ 0 → ∀ i, |s * ((∑ l, X i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hB_sm : let Xn := rowRmsNormApprox r_rms s ε X
      ∀ i j, |((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm| ≤ B_sm)
    (hMy_sm : r_inv ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      ∀ i, |1 - ∑ k, expApprox r_exp
        (((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i k - c_sm)| ≤ M_y_sm)
    (hlo2 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, c_lo ≤ s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε))
    (hs42 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε) ≤ 4)
    (hMb2 : r_rms ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i, |s * ((∑ l, H₁ i l ^ 2) / (r : ℝ) + ε) - 1| ≤ M_b)
    (hB_ffn : let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i j, |(rowRmsNormApprox r_rms s ε H₁ * W₁) i j| ≤ B_ffn)
    (hMy_silu : r_inv ≠ 0 → let Xn := rowRmsNormApprox r_rms s ε X
      let S := Matrix.of fun i j =>
        ((1 / Real.sqrt r) • ((Xn * W_Q) * (Xn * W_K).transpose)) i j - c_sm
      let H₁ := X + rowSoftmaxApprox r_exp r_inv S * (Xn * W_V)
      ∀ i j, |1 - c_silu * (1 + expApprox r_exp (-(rowRmsNormApprox r_rms s ε H₁ * W₁) i j))| ≤
        M_y_silu)
    (hM_out : ∀ i j, |transformerBlockApprox r_rms r_exp r_inv s ε c_sm c_silu
      X W_Q W_K W_V W₁ W₂ i j| ≤ M_out)
    (hnowrap : P.Δ ℓ * M_out + ckksTransformerBlockErr P r r_rms r_exp r_inv ℓ s c_silu M_X M_W
      E_X E_W c_lo M_b B_sm M_y_sm B_ffn M_y_silu ε_diag < (P.q ℓ : ℝ) / 2)
    (i j : Fin r)
    (hE_blk : |transformerBlockApprox r_rms r_exp r_inv s ε c_sm c_silu
      X W_Q W_K W_V W₁ W₂ i j - exactTransformerBlock ε X W_Q W_K W_V W₁ W₂ i j| ≤ E_blk) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTransformerBlock P hr rlk r_rms r_exp r_inv ℓ keys diags s ε c_sm c_silu
          ct_X ct_WQ ct_WK ct_WV ct_W1 ct_W2) (finCongr hr (finProdFinEquiv (i, j))) -
      (exactTransformerBlock ε X W_Q W_K W_V W₁ W₂ i j : ℂ)‖ ≤
      ckksTransformerBlockErr P r r_rms r_exp r_inv ℓ s c_silu M_X M_W E_X E_W c_lo M_b
        B_sm M_y_sm B_ffn M_y_silu ε_diag / P.Δ ℓ + E_blk := by
  refine decrypt_real_approx_le P
    (ckksTransformerBlock_phase_and_error_le P hr (fun _ => hrlk) keys diags hkeys hdiags
      s ε c_sm c_silu ct_X ct_WQ ct_WK ct_WV ct_W1 ct_W2 v_X v_WQ v_WK v_WV v_W1 v_W2
      X W_Q W_K W_V W₁ W₂ hMX hMQ hMK hMV hM1 hM2 (fun _ => hph_X) (fun _ => hph_Q)
      (fun _ => hph_K) (fun _ => hph_V) (fun _ => hph_1) (fun _ => hph_2)
      hE_X hE_Q hE_K hE_V hE_1 hE_2 (fun _ => hc_lo) hlo1 hs41 hMb1 hB_sm hMy_sm hlo2 hs42 hMb2
      hB_ffn hMy_silu)
    (slot_le_of_entry_le hr hM_out) hnowrap (finCongr hr (finProdFinEquiv (i, j))) ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Equiv.symm_apply_apply, matToVec_finProdFinEquiv] using hE_blk

/-! ### 4. Boundary Witness -/

-- Degenerate boundary witness: `r = 0, m = 0` (empty `Fin 0`, arbitrary `P : LeveledParams 0`).
private example (P : LeveledParams 0) :
    let hr : 0 * 0 = 2 ^ 0 / 2 := by decide
    let rlk : (k : ℕ) → KeySwitchKey 1 (P.q k) (P.ksLen k) := fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    let rot {k : ℕ} : Fin 0 → KeySwitchKey 1 (P.q k) (P.ksLen k) := fun i => i.elim0
    let mmk (ℓ : ℕ) : MatMulKeys P ℓ := ⟨rot, rot, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let mmd : MatMulDiags 0 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
    let keys : TransformerBlockKeys P 1 1 1 0 :=
      ⟨rot, mmk _, mmk _, mmk _, rot, mmk _, rot, mmk _, rot, mmk _, mmk _⟩
    let diags : TransformerBlockDiags 0 0 := ⟨mmd, mmd, mmd, mmd, mmd, mmd, mmd⟩
    let ct0 {k : ℕ} : Ciphertext 1 (P.q k) := ⟨0, 0⟩
    (∃ v, (ckksRowRmsNorm P hr rlk 1 0 rot 1 1 ct0).phase (castPoly 0) = castPoly v ∧
      ∀ j : Fin (2 ^ 0 / 2), ‖embedInt (pow_ne_zero 0 two_ne_zero) v j -
        (P.Δ 0 : ℂ) * ((matToVec (rowRmsNormApprox 1 1 1 (Matrix.of fun i => i.elim0))
          ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤ ckksRowRmsNormErr P 0 1 0 1 0 1 0 0) ∧
    (∃ v, (ckksTransformerBlock P hr rlk 1 1 1 0 keys diags 1 1 0 0 ct0 ct0 ct0 ct0 ct0 ct0).phase
        (castPoly 0) = castPoly v ∧
      ∀ j : Fin (2 ^ 0 / 2), ‖embedInt (pow_ne_zero 0 two_ne_zero) v j -
        (P.Δ 0 : ℂ) * ((matToVec (transformerBlockApprox 1 1 1 1 1 0 0
          (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0)
          (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0))
          ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
        ckksTransformerBlockErr P 0 1 1 1 0 1 0 0 0 0 0 1 0 0 0 0 0 0) := by
  intro hr rlk rot mmk mmd keys diags ct0
  let Z : Matrix (Fin 0) (Fin 0) ℝ := Matrix.of fun i => i.elim0
  have hmk (ℓ : ℕ) : ValidMatMulKeys P ℓ hr 0 (mmk ℓ) :=
    ⟨fun h => (Nat.not_lt_zero 0 h).elim, fun k => k.elim0, fun k => k.elim0,
     fun h => (Nat.not_lt_zero 0 h).elim⟩
  have hmd (ℓ : ℕ) : ValidMatMulDiags P ℓ hr 0 mmd :=
    ⟨fun δ => δ.elim0, fun δ => δ.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact ⟨ckksRowRmsNorm_phase_and_error_le P hr (fun h => (Nat.not_lt_zero 0 h).elim) rot
      (fun _ δ => δ.elim0) 1 1 ct0 0 Z (B := 0) (c_lo := 1) (M_b := 0) (E_in := 0)
      (fun i => i.elim0) (fun h => (Nat.not_lt_zero 0 h).elim) (fun _ i => i.elim0)
      (fun _ i => i.elim0) (fun _ i => i.elim0) (fun h => (Nat.not_lt_zero 0 h).elim)
      (fun j => j.elim0),
    ckksTransformerBlock_phase_and_error_le P hr (fun h => (Nat.not_lt_zero 0 h).elim) keys diags
      ⟨fun _ δ => δ.elim0, hmk _, hmk _, hmk _, fun δ => δ.elim0, hmk _, fun _ δ => δ.elim0, hmk _,
       fun _ δ => δ.elim0, hmk _, hmk _⟩
      ⟨hmd _, hmd _, hmd _, hmd _, hmd _, hmd _, hmd _⟩
      1 1 0 0 ct0 ct0 ct0 ct0 ct0 ct0 0 0 0 0 0 0 Z Z Z Z Z Z
      (M_X := 0) (M_W := 0) (E_X := 0) (E_W := 0) (c_lo := 1) (M_b := 0) (B_sm := 0) (M_y_sm := 0)
      (B_ffn := 0) (M_y_silu := 0) (ε_diag := 0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun h => (Nat.not_lt_zero 0 h).elim)
      (fun h => (Nat.not_lt_zero 0 h).elim) (fun h => (Nat.not_lt_zero 0 h).elim)
      (fun h => (Nat.not_lt_zero 0 h).elim) (fun h => (Nat.not_lt_zero 0 h).elim)
      (fun h => (Nat.not_lt_zero 0 h).elim) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun h => (Nat.not_lt_zero 0 h).elim) (fun _ i => i.elim0) (fun _ i => i.elim0)
      (fun _ i => i.elim0) (fun i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0)
      (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0)⟩

end Cslib.Crypto.RLWE.CKKS
