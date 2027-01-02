/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Init

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Precision-Boosting CKKS Bootstrapping (META-BTS)

Formalizes residual-amplified CKKS bootstrapping refinement steps (`ckksMetaBootstrapStep`) and
iterated `t`-step META-BTS bootstrapping (`ckksMetaBootstrap`) over `Negacyclic (ZMod _) (2 ^ m)` on
top of `CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean` (background: [BaeCheonChoKimKim2022],
[CheonHanKimKimSong2018], [CheonKimKimSong2017]):

1. **Residual refinement step (`ckksMetaBootstrapStep`,
   `ckksMetaBootstrapStep_phase_and_error_le`):** given `ct_in` encrypting `v_in` modulo `q₀` and
   `ct_cur` encrypting `K • v_in + e_cur` modulo `P.q ℓ_out` (`hdiv : q₀ ∣ P.q ℓ_out`,
   `‖e_cur‖_∞ ≤ B_cur`), reuses `modRaise (P.q ℓ_out) q₀ ct_cur` (exact modulo `q₀` since
   `q₀ ∣ P.q ℓ_out`), subtracts `(K : ZMod q₀) • ct_in`, amplifies by `M : ℕ` (`1 ≤ M`,
   `2 * (M * B_cur) < q₀`), bootstraps with output scale `1 / M` encoded in `diagsStep`, and
   subtracts the correction from `ct_cur`. The `M` and `1 / M` factors cancel exactly, yielding
   residual error bounded by `ckksBootstrapErr ... (M * B_cur) ... (1 / M) ...`.
2. **Iterated `t`-step pipeline (`ckksMetaBootstrap`, `ckksMetaBootstrapErr`,
   `ckksMetaBootstrap_phase_and_error_le`, `decrypt_ckksMetaBootstrap_error_le`,
   `ckksBootstrapErr_refine_lt`):** runs `ckksBootstrap` at
   `t = 0` (at integer scale `K`) and chains `t` refinement steps using
   `abs_coeffs_int_le_of_embedInt` at `1 ≤ m` (handling `m = 0` vacuously via `centerLiftPoly`),
   proves end-to-end decryption recovery at scale `K * Δ_msg` under `K * B_v + E < P.q ℓ_out / 2`,
   and establishes strict single-step error-bound decrease `E_1 < E_0` when reusing bootstrap
   parameters with `1 ≤ m`, `0 < q₀`, `1 < K * M`, `M * B_cur ≤ B_v`, and
   `0 ≤ ε_approx` (via `ckksChebBSGSErr_pos` and `doubleAngleErr_pos`).

## Scope

* All error bounds are deterministic worst-case canonical-embedding and decryption bounds reusing
  `ckksBootstrap`, `ckksBootstrap_phase_and_error_le`, `modRaise`, and
  `modRaise_phase_and_quot_l1_le` verbatim. No probabilistic noise model, RNS implementation,
  computational RLWE security reduction, or runtime claim is proved; `ckksMetaBootstrapStep`,
  `ckksMetaBootstrap`, and `ckksMetaBootstrapErr` are `noncomputable` because `ckksBootstrap`
  and `ckksBootstrapErr` are `noncomputable`.
* Exact reduction via `modRaise (P.q ℓ_out) q₀` requires `q₀ ∣ P.q ℓ_out` (so the wrap
  term `(P.q ℓ_out : ℤ) • I` vanishes modulo `q₀`); the theorem hypotheses guard this on
  `1 ≤ m →` (step), `1 ≤ m → t ≠ 0 →` (iterated), and `t ≠ 0 →` (decrypt). Integer scale `K : ℕ`
  keeps `(K : ZMod q₀) • ct_in` exact modulo `q₀`.
* Folding `1 / M` into `Δ_s2c` at fixed `ℓ_out` (with no post-`SlotToCoeff` rescale) leaves the
  `M`-independent floor `h * ε_s2c * (2 * (P.Δ ℓ_out + E_ev) + 2 * B_ksS)`; accordingly,
  `ckksBootstrapErr_refine_lt` proves strict decrease `E_1 < E_0`, not a `1 / M` contraction.
* On `ckksMetaBootstrapStep_phase_and_error_le` and `ckksMetaBootstrap_phase_and_error_le`, all key,
  scale, range, diagonal, Chebyshev, and residual-bound premises (plus input phase/error premises
  on the step theorem) are guarded on `1 ≤ m →` (at `m = 0` there are `0` complex slots and the
  phase identity holds unconditionally via `centerLiftPoly`).
* `ckksMetaBootstrap` applies `ckksBootstrap` using the same bootstrap keys in every refinement
  step (allowing distinct `M`, `diagsStep`, and `cStep` per step); automatic parameter selection
  for `M`, `diagsStep`, and `cStep` is out of scope.
* Witness `W1` demonstrates joint satisfiability at `m = 1, b = 1, s = 1, r = 20, ℓ_out = 0,
  q₀ = 2 ^ 80 < 2 ^ 180 = P.q 0, K = 1, t = 2, M = fun _ => 4, B_cur = fun _ => 2 ^ 65`, proving
  strict error-bound decrease `E_2 = E_1 < E_0` and end-to-end decryption error `< 1 / 3` (strictly
  below `‖z j‖ = 1 / 2`). Witness `W2` checks `t = 0` recovery and the `m = 0` vacuous-slot
  boundary (without `hdiv`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep`: single residual-amplified CKKS bootstrapping
  refinement step using `modRaise (P.q ℓ_out) q₀` (with interface unfolding identity
  `ckksMetaBootstrapStep_def`).
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap`: iterated `t`-step META-BTS bootstrapping pipeline.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapErr`: exposed final-step canonical-embedding error
  bound for `ckksMetaBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap_congr_rlk`: key-locality lemma showing
  `ckksMetaBootstrap` depends on `rlk` only at active levels
  `ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1` with `k ≠ ℓ_out + r + s + 1`.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep_phase_and_error_le`: residual phase and
  canonical-embedding error bound for `ckksMetaBootstrapStep` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap_phase_and_error_le`: iterated phase and error bound
  for `ckksMetaBootstrap` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksMetaBootstrap_error_le`: end-to-end decryption error bound
  at scale `K * Δ_msg` under `K * B_v + E < P.q ℓ_out / 2`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapErr_refine_lt`: strict single-step error-bound decrease
  `E_1 < E_0` when reusing bootstrap parameters with `1 ≤ m`, `0 < q₀`, `1 < K * M`,
  `M * B_cur ≤ B_v`, and `0 ≤ ε_approx`.

## References

Background references only.

* [Youngjin Bae, Jung Hee Cheon, Wonhee Cho, Jaehyung Kim, and Taekyung Kim, *META-BTS:
  Bootstrapping Precision Beyond the Limit*, Proceedings of the 2022 ACM SIGSAC Conference on
  Computer and Communications Security (CCS 2022), pp. 223–234, ACM,
  2022][BaeCheonChoKimKim2022].
* [Jung Hee Cheon, Kyoohyung Han, Andrey Kim, Miran Kim, and Yongsoo Song, *Bootstrapping for
  Approximate Homomorphic Encryption*, Advances in Cryptology – EUROCRYPT 2018, pp. 360–384,
  Springer International Publishing, 2018][CheonHanKimKimSong2018].
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017][CheonKimKimSong2017].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Polynomial.Chebyshev

/-! ### 1. Single META-BTS Residual Refinement Step -/

/-- Single META-BTS residual refinement step: lowers `ct_cur` from `P.q ℓ_out` to `q₀` via
`modRaise (P.q ℓ_out) q₀` (exact when `q₀ ∣ P.q ℓ_out`), subtracts `K • ct_in` to isolate the
residual error, amplifies by `M`, bootstraps with output scale `1 / M` encoded in `diagsStep`,
and subtracts the correction from `ct_cur`. -/
noncomputable def ckksMetaBootstrapStep {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (K M : ℕ)
    (ct_in : Ciphertext (2 ^ m) q₀)
    (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out)) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ct_res := modRaise (P.q ℓ_out) q₀ ct_cur - (K : ZMod q₀) • ct_in
  let ct_amp := (M : ZMod q₀) • ct_res
  let ct_corr := ckksBootstrap P keys diagsStep cStep ct_amp
  ct_cur - ct_corr

/-- Unfolding identity for `ckksMetaBootstrapStep`. -/
theorem ckksMetaBootstrapStep_def {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (K M : ℕ) (ct_in : Ciphertext (2 ^ m) q₀)
    (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out)) :
    ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur =
      ct_cur - ckksBootstrap P keys diagsStep cStep
        ((M : ZMod q₀) • (modRaise (P.q ℓ_out) q₀ ct_cur - (K : ZMod q₀) • ct_in)) :=
  by rw [ckksMetaBootstrapStep]

/-- Phase and canonical-embedding error bound for one `ckksMetaBootstrapStep`: the `M`
amplification and `1 / M` bootstrap output scale cancel identically, yielding residual error
bounded by `ckksBootstrapErr` at input bound `M * B_cur` and output scale `1 / M`. Guards all
nontrivial premises on `1 ≤ m →` (at `m = 0`, `Fin (2 ^ m / 2)` is empty and the phase identity
holds unconditionally via `centerLiftPoly`). -/
theorem ckksMetaBootstrapStep_phase_and_error_le {m b s r ℓ_out q₀ K M B_cur : ℕ}
    (hM : 1 ≤ m → 1 ≤ M) (hBcur : 1 ≤ m → 2 * (M * B_cur) < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (hdiv : 1 ≤ m → q₀ ∣ P.q ℓ_out) {B_range ε_c2s ε_s2c ε_approx : ℝ} (hBr : 1 ≤ m → 0 < B_range)
    (hK_range : 1 ≤ m →
      ((M * B_cur : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      ((1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diagsStep)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum cStep y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out))
    (v_in e_cur : Negacyclic ℤ (2 ^ m))
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hph_cur : 1 ≤ m → ct_cur.phase (castPoly (q := P.q ℓ_out) s_key) =
      castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_cur))
    (he_cur : 1 ≤ m → ∀ i : Fin (2 ^ m), |e_cur.coeffs i| ≤ B_cur) :
    ∃ e_next : Negacyclic ℤ (2 ^ m),
      (ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur).phase
        (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_next) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e_next j‖ ≤
          ckksBootstrapErr P b s r ℓ_out q₀ (M * B_cur) ksC2s ksS2c cStep B_range
            (1 / (M : ℝ)) ε_c2s ε_s2c ε_approx := by
  by_cases hm : 1 ≤ m
  swap
  · let ct_res := ckksMetaBootstrapStep P keys diagsStep cStep K M ct_in ct_cur
    let v_out := centerLiftPoly (ct_res.phase (castPoly (q := P.q ℓ_out) s_key))
    refine ⟨v_out - (K : ℤ) • v_in, ?_, fun j => absurd (one_le_of_fin_half j) hm⟩
    rw [add_sub_cancel, castPoly_centerLiftPoly]
  let hd := pow_ne_zero m two_ne_zero
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hM hm)
  obtain ⟨I, hph_mr, _⟩ := modRaise_phase_and_quot_l1_le s_key ((K : ℤ) • v_in + e_cur) ct_cur
    (hph_cur hm)
  have hph_drop : (modRaise (P.q ℓ_out) q₀ ct_cur).phase (castPoly (q := q₀) s_key) =
      castPoly (q := q₀) ((K : ℤ) • v_in + e_cur) := by
    rw [hph_mr]
    obtain ⟨c, hc⟩ := hdiv hm
    rw [map_add, show castPoly (q := q₀) ((P.q ℓ_out : ℤ) • I) = 0 by
      ext i
      simp only [castPoly, coeffs_mapPoly, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
        Negacyclic.coeffs_zero, Pi.zero_apply, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast,
        hc, Nat.cast_mul, ZMod.natCast_self, zero_mul], add_zero]
  have hph_amp :
      ((M : ZMod q₀) • (modRaise (P.q ℓ_out) q₀ ct_cur - (K : ZMod q₀) • ct_in)).phase
        (castPoly (q := q₀) s_key) = castPoly (q := q₀) ((M : ℤ) • e_cur) := by
    rw [Ciphertext.phase_smul, Ciphertext.phase_sub, Ciphertext.phase_smul, hph_drop, hph_in hm]
    rw [castPoly, map_add, map_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod q₀),
      add_sub_cancel_left, Nat.cast_smul_eq_nsmul (ZMod q₀), ← natCast_zsmul, ← map_zsmul]
  have he_amp : ∀ i : Fin (2 ^ m), |((M : ℤ) • e_cur).coeffs i| ≤ (M * B_cur : ℕ) := fun i => by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Int.natCast_nonneg M), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (he_cur hm i) (Int.natCast_nonneg M)
  obtain ⟨v_corr, hph_corr, hE_corr⟩ := ckksBootstrap_phase_and_error_le (hBcur hm) P s_key keys
    (hkeys hm) diagsStep cStep (hBr hm)
    (one_div_pos.mpr hM_pos) (hK_range hm) (hdiags hm) (happrox hm) _ ((M : ℤ) • e_cur)
    he_amp hph_amp
  refine ⟨e_cur - v_corr, ?_, fun j => ?_⟩
  · dsimp only [ckksMetaBootstrapStep]
    rw [Ciphertext.phase_sub, hph_cur hm, hph_corr, ← map_sub]
    congr 1
    abel
  · have hcancel : ((1 / (M : ℝ) : ℝ) : ℂ) * embedInt hd ((M : ℤ) • e_cur) j =
        embedInt hd e_cur j := by
      have hsmul : embedInt hd ((M : ℤ) • e_cur) j = ((M : ℝ) : ℂ) * embedInt hd e_cur j := by
        simp only [zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast, map_natCast,
          Pi.natCast_apply, Complex.ofReal_natCast]
      rw [hsmul, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hM_pos.ne',
        Complex.ofReal_one, one_mul]
    have hnorm : ‖embedInt hd (e_cur - v_corr) j‖ =
        ‖embedInt hd v_corr j - ((1 / (M : ℝ) : ℝ) : ℂ) * embedInt hd ((M : ℤ) • e_cur) j‖ := by
      rw [hcancel, map_sub, Pi.sub_apply, norm_sub_rev]
    exact hnorm.symm ▸ hE_corr j

/-! ### 2. Iterated `t`-Step META-BTS Pipeline -/

/-- Iterated `t`-step META-BTS bootstrapping: runs `ckksBootstrap` at `t = 0` and chains `t`
applications of `ckksMetaBootstrapStep` with per-step amplification factors `M`, diagonals
`diagsStep`, and Chebyshev coefficients `cStep`. -/
@[expose] noncomputable def ckksMetaBootstrap {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (K : ℕ) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ) :
    (t : ℕ) → (Fin t → ℕ) → (Fin t → BootstrapDiags m) → (Fin t → Fin (2 ^ (b + s)) → ℝ) →
    Ciphertext (2 ^ m) q₀ → Ciphertext (2 ^ m) (P.q ℓ_out)
  | 0, _, _, _, ct_in => ckksBootstrap P keys diags0 c0 ct_in
  | t + 1, M, diagsStep, cStep, ct_in =>
    let ct_prev := ckksMetaBootstrap P keys K diags0 c0 t
      (fun i => M i.castSucc) (fun i => diagsStep i.castSucc) (fun i => cStep i.castSucc) ct_in
    ckksMetaBootstrapStep P keys (diagsStep (Fin.last t)) (cStep (Fin.last t))
      K (M (Fin.last t)) ct_in ct_prev

/-- `ckksMetaBootstrap` depends on `rlk` only at active levels
`ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1` with `k ≠ ℓ_out + r + s + 1` (and identical
`CoeffToSlot` / `SlotToCoeff` keys). -/
theorem ckksMetaBootstrap_congr_rlk {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    {k₁ k₂ : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c}
    (hrlk : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + r + b + s + 1 → k ≠ ℓ_out + r + s + 1 →
      k₁.rlk k = k₂.rlk k)
    (hrotC : k₁.rotC2s = k₂.rotC2s) (hckC : k₁.ckC2s = k₂.ckC2s)
    (hrotS : k₁.rotS2c = k₂.rotS2c)
    (K : ℕ) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksMetaBootstrap P k₁ K diags0 c0 t M diagsStep cStep ct_in =
      ckksMetaBootstrap P k₂ K diags0 c0 t M diagsStep cStep ct_in := by
  induction t with
  | zero => exact ckksBootstrap_congr_rlk P hrlk hrotC hckC hrotS diags0 c0 ct_in
  | succ t ih =>
    simp only [ckksMetaBootstrap, ckksMetaBootstrapStep,
      ih (fun i => M i.castSucc) (fun i => diagsStep i.castSucc) (fun i => cStep i.castSucc),
      ckksBootstrap_congr_rlk P hrlk hrotC hckC hrotS]

/-- Final-step canonical-embedding error bound for `t`-step `ckksMetaBootstrap`. -/
@[expose] noncomputable def ckksMetaBootstrapErr {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v K : ℕ) (ksC2s ksS2c : KeySwitchSpec)
    (c0 : Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_rangeStep : Fin t → ℝ)
    (ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  match t with
  | 0 => ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c0 B_range0 (K : ℝ) ε_c2s ε_s2c ε_approx
  | t' + 1 =>
    ckksBootstrapErr P b s r ℓ_out q₀ (M (Fin.last t') * B_cur (Fin.last t')) ksC2s ksS2c
      (cStep (Fin.last t')) (B_rangeStep (Fin.last t')) (1 / (M (Fin.last t') : ℝ))
      ε_c2s ε_s2c ε_approx

private theorem metaBootstrap_phase_and_error_le_pos {m b s r ℓ_out q₀ B_v K : ℕ} (hm : 1 ≤ m)
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    {B_range0 ε_c2s ε_s2c ε_approx : ℝ} (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in) :
    ∀ (t : ℕ) (_hdiv : t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
      (diagsStep : Fin t → BootstrapDiags m) (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
      (B_rangeStep : Fin t → ℝ),
      (∀ k : Fin t, 1 ≤ M k) →
      (∀ k : Fin t, 2 * (M k * B_cur k) < q₀) →
      (∀ k : Fin t, 0 < B_rangeStep k) →
      (∀ k : Fin t,
        ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
          B_rangeStep k) →
      (∀ k : Fin t, ValidBootstrapDiags
        (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
        ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k)) →
      (∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
        |chebSum (cStep k) y -
          Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
          ε_approx) →
      (∀ k : Fin t,
        ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
          (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
          (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
          ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ)) →
      ∃ e_out : Negacyclic ℤ (2 ^ m),
        (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in).phase
          (castPoly (q := P.q ℓ_out) s_key) =
          castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_out) ∧
        ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) e_out j‖ ≤
            ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
              cStep B_rangeStep ε_c2s ε_s2c ε_approx
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos
      obtain ⟨v_out, hph_out, hE_out⟩ := ckksBootstrap_phase_and_error_le hBv P s_key keys hkeys
        diags0 c0 hBr0 hK_R hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in
      refine ⟨v_out - (K : ℤ) • v_in, ?_, fun j => ?_⟩
      · rw [ckksMetaBootstrap, hph_out]
        congr 1
        abel
      · have hcast : embedInt (pow_ne_zero m two_ne_zero) (v_out - (K : ℤ) • v_in) j =
            embedInt (pow_ne_zero m two_ne_zero) v_out j -
              ((K : ℝ) : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j := by
          simp only [map_sub, Pi.sub_apply, zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast,
            map_natCast, Pi.natCast_apply, Complex.ofReal_natCast]
        exact hcast.symm ▸ hE_out j
  | t + 1, hdiv, M, B_cur, diagsStep, cStep, B_rangeStep, hM, hBcur, hBr, hKr, hdS, haS, hBstep =>
      by
      have hd : q₀ ∣ P.q ℓ_out := hdiv (Nat.succ_ne_zero t)
      obtain ⟨e_prev, hph_prev, hE_prev⟩ := metaBootstrap_phase_and_error_le_pos hm hBv hK_pos P
        s_key keys hkeys diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t (fun _ => hd)
        (fun i => M i.castSucc) (fun i => B_cur i.castSucc) (fun i => diagsStep i.castSucc)
        (fun i => cStep i.castSucc) (fun i => B_rangeStep i.castSucc)
        (fun i => hM _) (fun i => hBcur _) (fun i => hBr _) (fun i => hKr _) (fun i => hdS _)
        (fun i => haS _) (fun i => hBstep i.castSucc)
      have he_prev : ∀ idx : Fin (2 ^ m), |e_prev.coeffs idx| ≤ B_cur (Fin.last t) := fun idx => by
        have hbd : |(e_prev.coeffs idx : ℝ)| ≤ (B_cur (Fin.last t) : ℝ) :=
          abs_coeffs_int_le_of_embedInt hm e_prev
            (fun j => (hE_prev j).trans (hBstep (Fin.last t))) idx
        exact_mod_cast hbd
      exact ckksMetaBootstrapStep_phase_and_error_le (fun _ => hM (Fin.last t))
        (fun _ => hBcur (Fin.last t)) P s_key keys (fun _ => hkeys) (diagsStep (Fin.last t))
        (cStep (Fin.last t)) (fun _ => hd) (fun _ => hBr (Fin.last t)) (fun _ => hKr (Fin.last t))
        (fun _ => hdS (Fin.last t)) (fun _ => haS (Fin.last t)) ct_in _ v_in e_prev
        (fun _ => hph_in) (fun _ => hph_prev) (fun _ => he_prev)

/-- Iterated phase and canonical-embedding error bound for `t`-step `ckksMetaBootstrap`: guards
every nontrivial key, scale, range, diagonal, Chebyshev, and residual-bound premise on `1 ≤ m →`
(at `m = 0`, `Fin (2 ^ m / 2)` is empty and the phase identity holds via `centerLiftPoly`). -/
theorem ckksMetaBootstrap_phase_and_error_le {m b s r ℓ_out q₀ B_v K : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : 1 ≤ m → t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ) (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx : ℝ}
    (hBv : 1 ≤ m → 2 * B_v < q₀) (hK_pos : 1 ≤ m → 1 ≤ K)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (hBr0 : 1 ≤ m → 0 < B_range0)
    (hK0 : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : 1 ≤ m → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hM : 1 ≤ m → ∀ k : Fin t, 1 ≤ M k)
    (hBcur : 1 ≤ m → ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : 1 ≤ m → ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : 1 ≤ m → ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : 1 ≤ m → ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : 1 ≤ m → ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : 1 ≤ m → ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ)) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in).phase
        (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_out) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e_out j‖ ≤
          ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
            cStep B_rangeStep ε_c2s ε_s2c ε_approx := by
  by_cases hm : 1 ≤ m
  · exact metaBootstrap_phase_and_error_le_pos hm (hBv hm) (hK_pos hm) P s_key keys (hkeys hm)
      diags0 c0 (hBr0 hm) (hK0 hm) (hdiags0 hm) (happrox0 hm) ct_in v_in (hv_in hm)
      (hph_in hm) t (hdiv hm) M B_cur diagsStep cStep B_rangeStep (hM hm) (hBcur hm) (hBr hm)
      (hKr hm) (hdS hm) (haS hm) (hBstep hm)
  · let ph := (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in).phase
      (castPoly (q := P.q ℓ_out) s_key)
    refine ⟨centerLiftPoly ph - (K : ℤ) • v_in, ?_, fun j => absurd (one_le_of_fin_half j) hm⟩
    rw [add_sub_cancel, castPoly_centerLiftPoly]

/-- End-to-end decryption error bound for `t`-step `ckksMetaBootstrap`: if `v_in` encodes `z` at
scale `Δ_msg` within `E_msg` and `(K : ℝ) * (B_v : ℝ) + E < (P.q ℓ_out : ℝ) / 2` (preventing
wrap-around modulo `P.q ℓ_out`), then decrypting at scale `K * Δ_msg` recovers `z j` within
`E_msg / Δ_msg + E_final / (K * Δ_msg)`. (Existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`.) -/
theorem decrypt_ckksMetaBootstrap_error_le {m b s r ℓ_out q₀ B_v K : ℕ}
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ) (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ} (hΔ_msg : 0 < Δ_msg) (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hM : ∀ k : Fin t, 1 ≤ M k) (hBcur : ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (hnowrap : (K : ℝ) * (B_v : ℝ) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decrypt (pow_ne_zero m two_ne_zero) ((K : ℝ) * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
          cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg) := by
  let hd := pow_ne_zero m two_ne_zero
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos
  set E := ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
    cStep B_rangeStep ε_c2s ε_s2c ε_approx
  obtain ⟨e_out, hph_out, hE_out⟩ := metaBootstrap_phase_and_error_le_pos hm hBv hK_pos P s_key
    keys hkeys diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t hdiv M B_cur
    diagsStep cStep B_rangeStep hM hBcur hBr hKr hdS haS hBstep
  have hslot (k : Fin (2 ^ m / 2)) :
      ‖embedInt hd ((K : ℤ) • v_in + e_out) k - ((K : ℝ) : ℂ) * embedInt hd v_in k‖ ≤ E := by
    have hsm : embedInt hd ((K : ℤ) • v_in + e_out) k - ((K : ℝ) : ℂ) * embedInt hd v_in k =
        embedInt hd e_out k := by
      simp only [map_add, Pi.add_apply, zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast,
        map_natCast, Pi.natCast_apply, Complex.ofReal_natCast]
      ring
    exact hsm.symm ▸ hE_out k
  have hnw : ∀ i : Fin (2 ^ m), |(((K : ℤ) • v_in + e_out).coeffs i : ℝ)| < (P.q ℓ_out : ℝ) / 2 :=
    fun i => by
      have hv : |(v_in.coeffs i : ℝ)| ≤ (B_v : ℝ) := by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hv_in i)
      have he : |(e_out.coeffs i : ℝ)| ≤ E := abs_coeffs_int_le_of_embedInt hm e_out hE_out i
      have h1 : |(K : ℝ) * (v_in.coeffs i : ℝ)| ≤ (K : ℝ) * (B_v : ℝ) := by
        rw [abs_mul, abs_of_pos hK_R]
        exact mul_le_mul_of_nonneg_left hv hK_R.le
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      linarith [abs_add_le ((K : ℝ) * (v_in.coeffs i : ℝ)) (e_out.coeffs i : ℝ)]
  have herrj :
      ‖embedInt hd ((K : ℤ) • v_in + e_out) j - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z j‖ ≤
        (K : ℝ) * E_msg + E := by
    have h1 : ‖((K : ℝ) : ℂ) * embedInt hd v_in j - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z j‖ ≤
        (K : ℝ) * E_msg := by
      rw [show ((K : ℝ) : ℂ) * embedInt hd v_in j - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z j =
          ((K : ℝ) : ℂ) * (embedInt hd v_in j - (Δ_msg : ℂ) * z j) by
            rw [Complex.ofReal_mul]
            ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_R]
      exact mul_le_mul_of_nonneg_left hz hK_R.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (((K : ℝ) : ℂ) * embedInt hd v_in j) _).trans
      (by linarith [hslot j, h1])
  rw [decrypt_apply, hph_out, centerLiftPoly_castPoly_eq_of_real hnw]
  refine (norm_decode_sub_le hd (mul_pos hK_R hΔ_msg) _ z j herrj).trans_eq ?_
  field_simp [hK_R.ne', hΔ_msg.ne']

/-- Strict single-step error-bound decrease when a refinement step reuses the same bootstrap
parameters with `1 ≤ m`, `0 < q₀`, `1 < K * M`, `M * B_cur ≤ B_v`, and `0 ≤ ε_approx`.
Positivity of the evaluation error follows unconditionally from `ckksChebBSGSErr_pos` and
`doubleAngleErr_pos`, requiring no assumption on `ksS2c` or `ε_c2s`. -/
theorem ckksBootstrapErr_refine_lt {m b s r ℓ_out q₀ B_v K M B_cur : ℕ}
    (hm : 1 ≤ m) (hq₀ : 0 < q₀) (hKM : 1 < K * M) (hMB : M * B_cur ≤ B_v)
    (P : LeveledParams m) (ksC2s ksS2c : KeySwitchSpec)
    (c : Fin (2 ^ (b + s)) → ℝ) {B_range ε_c2s ε_s2c ε_approx : ℝ}
    (hε_approx : 0 ≤ ε_approx) :
    ckksBootstrapErr P b s r ℓ_out q₀ (M * B_cur) ksC2s ksS2c c B_range (1 / (M : ℝ))
      ε_c2s ε_s2c ε_approx <
    ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range (K : ℝ)
      ε_c2s ε_s2c ε_approx := by
  have hh_pos : (0 : ℝ) < (2 ^ m / 2 : ℕ) := by exact_mod_cast halfDim_pos hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by simp [h0] at hKM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by simp [h0] at hKM
  have hlt_sc : (1 : ℝ) / (M : ℝ) < (K : ℝ) :=
    (div_lt_iff₀ hM_pos).mpr (by exact_mod_cast hKM)
  have hd_pos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  have hBks_nn : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (ksS2c.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ) := by positivity
  have hEv_pos (E_in : ℝ) : 0 < doubleAngleErr P r ℓ_out
      (ckksChebBSGSErr P b s (ℓ_out + r) E_in c + P.Δ (ℓ_out + r) * ε_approx) :=
    doubleAngleErr_pos P r ℓ_out (add_pos_of_pos_of_nonneg
      (ckksChebBSGSErr_pos P b s (ℓ_out + r) E_in c)
      (mul_nonneg (P.Δ_pos (ℓ_out + r)).le hε_approx))
  have hfac_pos : (0 : ℝ) < ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out :=
    div_pos (div_pos (Nat.cast_pos.mpr hq₀) Real.two_pi_pos) (P.Δ_pos ℓ_out)
  have hΔ1_pos : 0 < (1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_pos (one_div_pos.mpr hM_pos) hfac_pos
  have hΔ0_pos : 0 < (K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_pos hK_pos hfac_pos
  have hΔ_lt : (1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out <
      (K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_right hlt_sc hfac_pos
  have hsin_le :
      (1 / (M : ℝ)) * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * ((M * B_cur : ℕ) : ℝ) ^ 3) ≤
        (K : ℝ) * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * (B_v : ℝ) ^ 3) := by
    have hMB_R : ((M * B_cur : ℕ) : ℝ) ^ 3 ≤ (B_v : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hMB) 3
    exact mul_le_mul hlt_sc.le (mul_le_mul_of_nonneg_left hMB_R (by positivity))
      (by positivity) hK_pos.le
  simp only [ckksBootstrapErr]
  rw [abs_of_pos hΔ1_pos, abs_of_pos hΔ0_pos]
  refine add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ?_ ?_) ?_
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ_lt.le hh_pos.le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBks_nn)
    linarith only [h1]
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hΔ_lt (hEv_pos _))
      (mul_pos (by norm_num : (0 : ℝ) < 2) hh_pos)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsin_le hd_pos.le

/-! ### 3. Concrete Error-Bound-Decrease and Boundary Witnesses -/

private noncomputable def metaWitParams : LeveledParams 1 where
  q | 0 => 2 ^ 180 | n + 1 => 2 ^ (500 + 180 * n)
  q_pos j := by cases j <;> positivity
  Δ | 0 => (2 : ℝ) ^ 40 | _ + 1 => (2 : ℝ) ^ 180
  Δ_pos j := by cases j <;> positivity
  scale_step k := by
    cases k with
    | zero =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
    | succ n =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
  b := 1
  ksLen | 0 => 180 | n + 1 => 500 + 180 * n
  q_le_gadget j := by cases j <;> exact le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private noncomputable def metaWitCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 17
  let β := -Real.pi / (2 : ℝ) ^ 21
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

private theorem metaWit_cheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum metaWitCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 20)| ≤ 1 / (2 : ℝ) ^ 60 := by
  have hθ_bd : |(Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21| ≤ 1 / (2 : ℝ) ^ 14 := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num)),
      abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    exact (add_le_add (mul_le_mul (div_le_div_of_nonneg_right hpi (by norm_num)) hy
      (abs_nonneg _) (by norm_num)) (div_le_div_of_nonneg_right hpi (by norm_num))).trans
      (by norm_num)
  have hval : chebSum metaWitCoeffs y =
      1 - ((Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21) ^ 2 / 2 := by
    change ∑ i : Fin 4, metaWitCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    rw [Fin.sum_univ_four, show ((0 : Fin 4).val : ℤ) = 0 from rfl,
      show ((1 : Fin 4).val : ℤ) = 1 from rfl, show ((2 : Fin 4).val : ℤ) = 2 from rfl,
      T_zero, T_one, T_two]
    simp only [metaWitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, zero_mul, add_zero]
    ring
  rw [show (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 20 =
      (Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21 by
        push_cast
        ring,
    hval, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans (by norm_num))).trans
    (by linarith only [pow_le_pow_left₀ (abs_nonneg _) hθ_bd 4])

private theorem metaWit_da20_le :
    let E_c2s := 2 * (((2 ^ 1 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
      (|metaWitParams.Δ 23 / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 1 / 2 : ℕ) : ℝ) +
        ((2 ^ 1 / 2 : ℕ) : ℝ) * 10) *
        (((2 ^ 1 : ℕ) : ℝ) * (metaWitParams.ksLen 23 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
          ((2 ^ 1 - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) +
      (((2 ^ 1 : ℕ) : ℝ) * (metaWitParams.ksLen 23 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
        ((2 ^ 1 - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))
    doubleAngleErr metaWitParams 20 0
      (ckksChebBSGSErr metaWitParams 1 1 20 E_c2s metaWitCoeffs +
        metaWitParams.Δ 20 * (1 / (2 : ℝ) ^ 60)) ≤ (2 : ℝ) ^ 25 := by
  intro E_c2s
  set c := metaWitCoeffs
  set x0 := ckksChebBSGSErr metaWitParams 1 1 20 E_c2s c + metaWitParams.Δ 20 * (1 / (2 : ℝ) ^ 60)
  have h2d (a b k : ℕ) (h : b = a + k) : (2 : ℝ) ^ a / (2 : ℝ) ^ b = 1 / (2 : ℝ) ^ k := by
    rw [h, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero)]
  have hqrat (k : ℕ) : (metaWitParams.q (k + 1) : ℝ) / (metaWitParams.q (k + 2) : ℝ) =
      1 / (2 : ℝ) ^ 180 := by
    simpa only [metaWitParams, Nat.cast_pow, Nat.cast_ofNat] using
      h2d (500 + 180 * k) (500 + 180 * (k + 1)) 180 (by omega)
  have hp : (∀ k, metaWitParams.Δ (k + 1) = (2 : ℝ) ^ 180) ∧ (∀ k, metaWitParams.ksLen (k + 1) =
      500 + 180 * k) ∧ metaWitParams.b = 1 ∧ metaWitParams.kskBound = 1 ∧
      metaWitParams.secretBound = 1 := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have hc (i : Fin 4) : |c i| ≤ 2 := by
    have h1 := And.intro Real.pi_pos Real.pi_lt_four
    fin_cases i <;> simp only [c, metaWitCoeffs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_le] <;>
      exact ⟨by nlinarith, by nlinarith⟩
  have ⟨h0_lo, h0_hi⟩ : (2 : ℝ) ^ 110 ≤ x0 ∧ x0 ≤ (2 : ℝ) ^ 121 := by
    simp only [x0, E_c2s, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr,
      dropErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, chebQuot, chebRem, ↓reduceDIte,
      ↓reduceIte, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Fin.reduceFinMk, Fin.cast_eq_self,
      hqrat 19, hqrat 20, hqrat 21, hp.1 19, hp.1 20, hp.1 21, hp.1 22, hp.2.1 20, hp.2.1 22,
      hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    have h3z : |c 3| = 0 := by simp [c, metaWitCoeffs]
    norm_num
    exact ⟨by linarith only [abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (c 2),
        abs_nonneg (c 0 - c 2), abs_nonneg (c 1 - c 3), h3z],
      by linarith only [hc 0, hc 1, hc 2, h3z, abs_sub (c 1) (c 3), abs_sub (c 0) (c 2)]⟩
  have hda19 : doubleAngleErr metaWitParams 19 1 x0 ≤ (2 : ℝ) ^ 161 := ((doubleAngleErr_le_pow_mul
    metaWitParams (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 19 1 (le_trans (by norm_num)
    h0_lo) (by linarith only [h0_hi]) fun k hk x h1 h2 => by
      simp only [show 1 + k = k + 1 by omega, mulRescaleErr, rescaleNoise,
        show k + 1 + 1 = k + 2 by omega, hqrat k, hp.1 (k + 1), hp.2.1 (k + 1), hp.2.2.1,
        hp.2.2.2.1, hp.2.2.2.2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
      have hkR : (k : ℝ) ≤ 19 := by exact_mod_cast hk.le
      constructor <;> nlinarith only [h0_lo, h1, h2, hkR, sq_nonneg x]).trans
    (mul_le_mul_of_nonneg_left h0_hi (by positivity))).trans (by norm_num)
  set y := doubleAngleErr metaWitParams 19 1 x0
  set B : ℝ := (2 : ℝ) ^ 320
  have hsq : y * y ≤ B * 2 ^ 2 := (mul_self_le_mul_self (doubleAngleErr_nonneg metaWitParams 19 1
    ((by norm_num : (0 : ℝ) ≤ 2 ^ 110).trans h0_lo)) hda19).trans_eq (by rw [← pow_add, ← pow_add])
  have hm : (2 : ℝ) ^ 180 * 1 * y ≤ B * 2 ^ 21 := by simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hda19 (by positivity)).trans_eq (by rw [← pow_add, ← pow_add])
  have hmul : (1 : ℝ) / B * ((2 : ℝ) ^ 180 * 1 * y + (2 : ℝ) ^ 180 * 1 * y + y * y + 2000) ≤
      (2 : ℝ) ^ 23 := (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add (add_le_add hm hm) hsq)
    ((by norm_num : (2000 : ℝ) ≤ 2 ^ 11).trans (pow_le_pow_right₀ (by norm_num) (by decide)))).trans
    (((fun z : ℝ => by ring : ∀ z : ℝ, z * 2 ^ 21 + z * 2 ^ 21 + z * 2 ^ 2 + z =
      z * (2 ^ 21 * 2 + 2 ^ 2 + 1)) B).le.trans (mul_le_mul_of_nonneg_left (by norm_num :
      (2 : ℝ) ^ 21 * 2 + 2 ^ 2 + 1 ≤ 2 ^ 23) (by positivity)))) (by positivity)).trans_eq (by
    rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero _ two_ne_zero), one_mul])
  change 2 * mulRescaleErr metaWitParams 0 1 1 y y + 1 / 2 ≤ (2 : ℝ) ^ 25
  have hrat : (metaWitParams.q 0 : ℝ) / (metaWitParams.q 1 : ℝ) = 1 / B := by
    simpa only [metaWitParams, Nat.cast_pow, Nat.cast_ofNat] using h2d 180 500 320 (by decide)
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
    hp.1 0, hp.2.1 0, hrat, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_zero, add_zero,
    show (2 : ℝ) ^ 1 * 500 * 2 ^ 1 * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1 = 2000 by norm_num,
    show (2 : ℝ) ^ 1 / 2 * (1 + (2 : ℝ) ^ 1 * 1) = 3 by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hmul le_rfl) (by norm_num))
    le_rfl).trans (by norm_num)

-- W1: Joint-satisfiability witness at `m = 1` (`d = 2`, `h = 1`), `b = 1, s = 1, r = 20`,
-- `ℓ_out = 0, q₀ = 2 ^ 80 < 2 ^ 180 = metaWitParams.q 0, K = 1, t = 2`,
-- `M = fun _ => 4, B_cur = fun _ => 2 ^ 65`: proves `q₀ < P.q 0`, `q₀ ∣ P.q 0`,
-- strict decrease `E_2 < E_0`, and end-to-end decryption error `< 1 / 3`.
private example :
    let P := metaWitParams
    let q₀ : ℕ := 2 ^ 80
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 23, 1⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1⟩
    let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let e_err : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 5]
    let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 1)) : KeySwitchKey (2 ^ 1) q ℓ :=
      kskEncrypt 1 (castPoly s_key) tgt (fun _ => a q) (fun _ => e_err)
    let keys : BootstrapKeys P 23 0 ksC2s ksS2c :=
      ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
       fun k => mkKsk (P.q 23) (P.ksLen 23)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 23) s_key)),
       mkKsk (P.q 23) (P.ksLen 23)
        (galoisAutomorph 3 (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero))
          (castPoly (q := P.q 23) s_key)),
       fun k => mkKsk (P.q 0) (P.ksLen 0)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 0) s_key))⟩
    let Δ_c2s := P.Δ 23 / (2 * (2 : ℝ) ^ 82)
    let Δ_s2c0 := (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0
    let Δ_s2c1 := (1 / (4 : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0
    let diags0 : BootstrapDiags 1 :=
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δ_s2c0 fun j => slotToCoeffMat 1 hi j (j + k)⟩
    let diags1 : BootstrapDiags 1 :=
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δ_s2c1 fun j => slotToCoeffMat 1 hi j (j + k)⟩
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 / 2 : ℂ)
    let ct_in := encrypt (castPoly (q := q₀) s_key) (a q₀)
      (encode (m := 1) (by decide) ((2 : ℝ) ^ 67) z) e_err
    let E0 := ckksBootstrapErr P 1 1 20 0 q₀ (2 ^ 68) ksC2s ksS2c metaWitCoeffs
      ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60)
    let E2 := ckksMetaBootstrapErr P 1 1 20 0 q₀ (2 ^ 68) 1 ksC2s ksS2c metaWitCoeffs
      ((2 : ℝ) ^ 82) 2 (fun _ => 4) (fun _ => 2 ^ 65) (fun _ => metaWitCoeffs)
      (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60)
    q₀ < P.q 0 ∧ q₀ ∣ P.q 0 ∧ E2 < E0 ∧
      ∀ j, ‖decrypt (pow_ne_zero 1 two_ne_zero) ((1 : ℝ) * (2 : ℝ) ^ 67)
        (castPoly (q := P.q 0) s_key)
        (ckksMetaBootstrap (r := 20) P keys 1 diags0 metaWitCoeffs 2
          (fun _ => 4) (fun _ => diags1) (fun _ => metaWitCoeffs) ct_in) j - z j‖ < 1 / 3 := by
  intro P q₀ ksC2s ksS2c s_key e_err a mkKsk keys Δ_c2s Δ_s2c0 Δ_s2c1 diags0 diags1 z ct_in E0 E2
  have hltq : q₀ < P.q 0 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hdiv : q₀ ∣ P.q 0 := Nat.pow_dvd_pow 2 (by decide)
  have he : ∀ i : Fin (2 ^ 1), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hkeys : ValidBootstrapKeys s_key keys := by
    have hvk (P' : LeveledParams 1) (hb1 : P'.b = 1) (hk1 : P'.kskBound = 1)
        (hs1 : P'.secretBound = 1) : ValidBootstrapKeys s_key (⟨fun k => mkKsk (P'.q k)
          (P'.ksLen k) (castPoly (q := P'.q k) s_key ^ 2), fun k => mkKsk (P'.q 23) (P'.ksLen 23)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P'.q 23) s_key)),
          mkKsk (P'.q 23) (P'.ksLen 23) (galoisAutomorph 3
            (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero)) (castPoly (q := P'.q 23) s_key)),
          fun k => mkKsk (P'.q 0) (P'.ksLen 0) (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five)
            (castPoly (q := P'.q 0) s_key))⟩ :
          BootstrapKeys P' 23 0 ⟨1, P'.ksLen 23, 1⟩ ⟨1, P'.ksLen 0, 1⟩) := by
      have hg' (k : ℕ) : P'.q k ≤ 2 ^ (P'.ksLen k * 1) := by simpa only [hb1] using P'.q_le_gadget k
      have hmk (q ℓ : ℕ) (t : Negacyclic (ZMod q) (2 ^ 1)) :
          IsKSK 1 (castPoly s_key) t (mkKsk q ℓ t) (fun _ => e_err) :=
        isKSK_kskEncrypt 1 (castPoly s_key) t _ _
      exact ⟨⟨by simpa only [hs1] using (fun i : Fin (2 ^ 1) => by fin_cases i <;> decide),
          fun _ => ⟨_, by simpa only [hb1] using hmk _ _ _, by simpa only [hk1] using fun _ => he⟩⟩,
        ⟨hg' 23, fun _ => ⟨_, hmk _ _ _, fun _ => he⟩⟩,
        ⟨hg' 23, ⟨_, hmk _ _ _, fun _ => he⟩⟩, ⟨hg' 0, fun _ => ⟨_, hmk _ _ _, fun _ => he⟩⟩⟩
    exact hvk P rfl rfl rfl
  have hdiags (Δs : ℝ) : ValidBootstrapDiags Δ_c2s Δs 10 10
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δs fun j => slotToCoeffMat 1 hi j (j + k)⟩ :=
    ⟨fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δ_c2s _ _).trans (by norm_num),
     fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δs _ _).trans (by norm_num)⟩
  let v_in := encode (m := 1) (by decide) ((2 : ℝ) ^ 67) z + e_err
  have hz (j : Fin (2 ^ 1 / 2)) : ‖embedInt (pow_ne_zero 1 two_ne_zero) v_in j -
      ((2 ^ 67 : ℝ) : ℂ) * z j‖ ≤ 3 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 67) (B := 1) z e_err
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hvin (i : Fin (2 ^ 1)) : |v_in.coeffs i| ≤ (2 ^ 68 : ℕ) := by
    exact_mod_cast ((abs_coeffs_int_le_of_approx (by decide : 1 ≤ 1) (by positivity) v_in z
      (M := 1 / 2) (fun _ => by simp [z]) hz i).trans (by norm_num) :
      |(v_in.coeffs i : ℝ)| ≤ (2 : ℝ) ^ 68)
  have hsc_le : (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0 ≤ (2 : ℝ) ^ 40 / 6 := by
    rw [one_mul, show (q₀ : ℝ) = (2 : ℝ) ^ 40 * 2 ^ 40 by norm_num [q₀],
      show P.Δ 0 = (2 : ℝ) ^ 40 from rfl, div_div, show (2 : ℝ) ^ 40 * 2 ^ 40 /
        (2 * Real.pi * 2 ^ 40) = (2 : ℝ) ^ 40 / (2 * Real.pi) by
        field_simp [pow_ne_zero 40 (two_ne_zero (α := ℝ))]]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hE0_lt : E0 < (2 : ℝ) ^ 65 := by
    have hΔ23_pos : 0 < P.Δ 23 / (2 * (2 : ℝ) ^ 82) := div_pos (P.Δ_pos 23) (by positivity)
    have hsc_pos : 0 < (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0 :=
      div_pos (mul_pos one_pos (div_pos (by positivity) Real.two_pi_pos)) (P.Δ_pos 0)
    have ht4 : (2 : ℝ) * 1 * (2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2) *
        ((2 ^ 68 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ 50 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by nlinarith only [Real.pi_pos, Real.pi_lt_four] : 2 * Real.pi ^ 2 ≤ 32)
        (by positivity)) (by positivity)) (by norm_num)).trans (by norm_num [q₀])
    have hda_le' := metaWit_da20_le
    dsimp only [E0, ksC2s, ksS2c, P] at hda_le' ⊢
    simp only [ckksBootstrapErr, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
      Nat.cast_one, Nat.cast_ofNat] at hda_le' ht4 ⊢
    rw [abs_of_pos hΔ23_pos, abs_of_pos hsc_pos,
      show metaWitParams.ksLen 0 = 180 from rfl, show metaWitParams.Δ 0 = (2 : ℝ) ^ 40 from rfl]
    rw [abs_of_pos hΔ23_pos] at hda_le'
    rw [show metaWitParams.Δ 0 = (2 : ℝ) ^ 40 from rfl] at hsc_le
    have hda_nn' (u : ℝ) : 0 ≤ doubleAngleErr metaWitParams 20 0
        (ckksChebBSGSErr metaWitParams 1 1 20 u metaWitCoeffs +
          metaWitParams.Δ 20 * (1 / (2 : ℝ) ^ 60)) :=
      doubleAngleErr_nonneg metaWitParams 20 0 (add_pos_of_pos_of_nonneg
        (ckksChebBSGSErr_pos metaWitParams 1 1 20 u metaWitCoeffs)
        (mul_nonneg (metaWitParams.Δ_pos 20).le (by positivity))).le
    linarith only [hsc_le, hda_le',
      mul_le_mul hsc_le hda_le' (hda_nn' _) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 40 / 6), ht4]
  have hE2_lt_E0 : E2 < E0 := by
    simpa only [E0, E2, ckksMetaBootstrapErr, Nat.cast_one, Nat.cast_ofNat] using
      ckksBootstrapErr_refine_lt (m := 1) (b := 1) (s := 1) (r := 20) (ℓ_out := 0) (q₀ := q₀)
        (B_v := 2 ^ 68) (K := 1) (M := 4) (B_cur := 2 ^ 65) le_rfl (by positivity)
        (by decide) (by decide) P ksC2s ksS2c metaWitCoeffs (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  refine ⟨hltq, hdiv, hE2_lt_E0, fun j => lt_of_le_of_lt ?_ (show
      3 / (2 : ℝ) ^ 67 + E2 / ((1 : ℝ) * 2 ^ 67) < 1 / 3 by
        norm_num
        linarith only [hE2_lt_E0, hE0_lt])⟩
  simpa only [Nat.cast_one] using decrypt_ckksMetaBootstrap_error_le (by norm_num [q₀]) le_rfl P
    s_key keys hkeys diags0 metaWitCoeffs 2 (fun _ => hdiv) (fun _ => 4) (fun _ => 2 ^ 65)
    (fun _ => diags1) (fun _ => metaWitCoeffs) ((2 : ℝ) ^ 82) (fun _ => (2 : ℝ) ^ 82)
    (by positivity) (by positivity) (by norm_num [P, metaWitParams, q₀])
    (by simpa only [Δ_c2s, Δ_s2c0, diags0, q₀, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat] using hdiags Δ_s2c0) metaWit_cheb_approx ct_in v_in z hvin
    (phase_encrypt _ _ _ _) (fun _ => by decide) (fun _ => by norm_num [q₀])
    (fun _ => by positivity) (fun _ => by norm_num [P, metaWitParams, q₀])
    (fun _ => by
      simpa only [Δ_c2s, Δ_s2c1, diags1, q₀, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
        Nat.cast_ofNat] using hdiags Δ_s2c1) (fun _ => metaWit_cheb_approx) (fun k => by
      fin_cases k
      · simpa only [ckksMetaBootstrapErr, Fin.val_zero, E0, q₀, Nat.cast_one, Nat.cast_pow,
          Nat.cast_ofNat] using hE0_lt.le
      · simpa only [ckksMetaBootstrapErr, Fin.val_one, E2, q₀, Nat.cast_pow,
          Nat.cast_ofNat] using (hE2_lt_E0.trans hE0_lt).le)
    (by
      rw [show P.q 0 = 2 ^ 180 from rfl, Nat.cast_one]
      change (1 : ℝ) * ((2 ^ 68 : ℕ) : ℝ) + E2 < ((2 ^ 180 : ℕ) : ℝ) / 2
      norm_num
      linarith only [hE2_lt_E0, hE0_lt]) j (hz j)

-- W2: Boundary checks — `t = 0` recovery and `m = 0` vacuous-slot phase identity (arbitrary keys,
-- diagonals, coefficients, `K = 0`, `M = 0`, and no `hdiv` premise).
private example {b s r ℓ_out q₀ : ℕ} (P : LeveledParams 0) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ 0))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags0 : BootstrapDiags 0) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (diagsStep : Fin 2 → BootstrapDiags 0) (cStep : Fin 2 → Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ 0) q₀) (v_in : Negacyclic ℤ (2 ^ 0)) :
    ckksMetaBootstrap P keys 0 diags0 c0 0 Fin.elim0 Fin.elim0 Fin.elim0 ct_in =
        ckksBootstrap P keys diags0 c0 ct_in ∧
      ∃ e_out : Negacyclic ℤ (2 ^ 0),
        (ckksMetaBootstrap P keys 0 diags0 c0 2 (fun _ => 0) diagsStep cStep ct_in).phase
          (castPoly (q := P.q ℓ_out) s_key) =
          castPoly (q := P.q ℓ_out) ((0 : ℤ) • v_in + e_out) ∧
        ∀ j : Fin (2 ^ 0 / 2),
          ‖embedInt (pow_ne_zero 0 two_ne_zero) e_out j‖ ≤
            ckksMetaBootstrapErr P b s r ℓ_out q₀ 0 0 ksC2s ksS2c c0 0 2 (fun _ => 0)
              (fun _ => 0) cStep (fun _ => 0) 0 0 0 := by
  let hab : ∀ {p : Prop}, 1 ≤ 0 → p := fun h => absurd h (by decide)
  exact ⟨rfl,
    ckksMetaBootstrap_phase_and_error_le P s_key keys diags0 c0 2 hab (fun _ => 0)
      (fun _ => 0) diagsStep cStep 0 (fun _ => 0) hab hab hab hab hab hab hab ct_in v_in hab hab
      hab hab hab hab hab hab hab⟩

end Cslib.Crypto.RLWE.CKKS
