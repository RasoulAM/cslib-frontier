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
   parameters with `1 ≤ m`, `0 < q₀`, `1 ≤ M`, `1 < K * M`, `M * B_cur ≤ B_v`, and
   `0 ≤ ε_approx` (via `ckksChebBSGSErr_pos` and `doubleAngleErr_pos`).

## Scope

* All error bounds are deterministic worst-case canonical-embedding and decryption bounds reusing
  `ckksBootstrap`, `ckksBootstrap_phase_and_error_le`, `modRaise`, and
  `modRaise_phase_and_quot_l1_le` verbatim. No probabilistic noise model, RNS implementation,
  computational RLWE security reduction, or runtime claim is proved; `ckksMetaBootstrapStep`,
  `ckksMetaBootstrap`, and `ckksMetaBootstrapErr` are `noncomputable` because `ckksBootstrap`
  and `ckksBootstrapErr` are `noncomputable`.
* Exact reduction via `modRaise (P.q ℓ_out) q₀` requires `hdiv : q₀ ∣ P.q ℓ_out` (so the wrap
  term `(P.q ℓ_out : ℤ) • I` vanishes modulo `q₀`). Integer scale `K : ℕ` keeps
  `(K : ZMod q₀) • ct_in` exact modulo `q₀`.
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
* Witness `W1` demonstrates joint satisfiability at `m = 1, b = 1, s = 1, r = 20, ℓ_out = 1,
  q₀ = 2 ^ 80 < 2 ^ 220 = P.q 1, K = 1, t = 2, M = ![4, 4], B_cur = ![2 ^ 65, 2 ^ 65]`, proving
  strict error-bound decrease `E_2 = E_1 < E_0` and end-to-end decryption error `< 1 / 3` (strictly
  below `‖z j‖ = 1 / 2`). Witness `W2` checks `t = 0` recovery and the `m = 0` vacuous-slot
  boundary.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep`: single residual-amplified CKKS bootstrapping
  refinement step using `modRaise (P.q ℓ_out) q₀`.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap`: iterated `t`-step META-BTS bootstrapping pipeline.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapErr`: exposed final-step canonical-embedding error
  bound for `ckksMetaBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep_phase_and_error_le`: residual phase and
  canonical-embedding error bound for `ckksMetaBootstrapStep` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap_phase_and_error_le`: iterated phase and error bound
  for `ckksMetaBootstrap` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksMetaBootstrap_error_le`: end-to-end decryption error bound
  at scale `K * Δ_msg` under `K * B_v + E < P.q ℓ_out / 2`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapErr_refine_lt`: strict single-step error-bound decrease
  `E_1 < E_0` when reusing bootstrap parameters with `1 ≤ m`, `0 < q₀`, `1 ≤ M`, `1 < K * M`,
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
    (hdiv : q₀ ∣ P.q ℓ_out) {B_range ε_c2s ε_s2c ε_approx : ℝ} (hBr : 1 ≤ m → 0 < B_range)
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
    obtain ⟨c, hc⟩ := hdiv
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
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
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
    ∀ (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
      (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_rangeStep : Fin t → ℝ),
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
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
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
  | t + 1, M, B_cur, diagsStep, cStep, B_rangeStep, hM, hBcur, hBr, hKr, hdS, haS, hBstep => by
      obtain ⟨e_prev, hph_prev, hE_prev⟩ := metaBootstrap_phase_and_error_le_pos hm hBv hK_pos P
        s_key keys hkeys hdiv diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t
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
        (cStep (Fin.last t)) hdiv (fun _ => hBr (Fin.last t)) (fun _ => hKr (Fin.last t))
        (fun _ => hdS (Fin.last t)) (fun _ => haS (Fin.last t)) ct_in _ v_in e_prev
        (fun _ => hph_in) (fun _ => hph_prev) (fun _ => he_prev)

/-- Iterated phase and canonical-embedding error bound for `t`-step `ckksMetaBootstrap`: guards
every nontrivial key, scale, range, diagonal, Chebyshev, and residual-bound premise on `1 ≤ m →`
(at `m = 0`, `Fin (2 ^ m / 2)` is empty and the phase identity holds via `centerLiftPoly`). -/
theorem ckksMetaBootstrap_phase_and_error_le {m b s r ℓ_out q₀ B_v K : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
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
      hdiv diags0 c0 (hBr0 hm) (hK0 hm) (hdiags0 hm) (happrox0 hm) ct_in v_in (hv_in hm)
      (hph_in hm) t M B_cur diagsStep cStep B_rangeStep (hM hm) (hBcur hm) (hBr hm) (hKr hm)
      (hdS hm) (haS hm) (hBstep hm)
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
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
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
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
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
    (j : Fin (2 ^ m / 2)) :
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
    keys hkeys hdiv diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t M B_cur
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
  have herr (k : Fin (2 ^ m / 2)) :
      ‖embedInt hd ((K : ℤ) • v_in + e_out) k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k‖ ≤
        (K : ℝ) * E_msg + E := by
    have h1 : ‖((K : ℝ) : ℂ) * embedInt hd v_in k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k‖ ≤
        (K : ℝ) * E_msg := by
      rw [show ((K : ℝ) : ℂ) * embedInt hd v_in k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k =
          ((K : ℝ) : ℂ) * (embedInt hd v_in k - (Δ_msg : ℂ) * z k) by
            rw [Complex.ofReal_mul]
            ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_R]
      exact mul_le_mul_of_nonneg_left (hz k) hK_R.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (((K : ℝ) : ℂ) * embedInt hd v_in k) _).trans
      (by linarith [hslot k, h1])
  refine (decrypt_approx_error_le hd (mul_pos hK_R hΔ_msg) _ _ _ z hph_out hnw herr j).trans_eq ?_
  field_simp [hK_R.ne', hΔ_msg.ne']

/-- Strict single-step error-bound decrease when a refinement step reuses the same bootstrap
parameters with `1 ≤ m`, `0 < q₀`, `1 ≤ M`, `1 < K * M`, `M * B_cur ≤ B_v`, and `0 ≤ ε_approx`.
Positivity of the evaluation error follows unconditionally from `ckksChebBSGSErr_pos` and
`doubleAngleErr_pos`, requiring no assumption on `ksS2c` or `ε_c2s`. -/
theorem ckksBootstrapErr_refine_lt {m b s r ℓ_out q₀ B_v K M B_cur : ℕ}
    (hm : 1 ≤ m) (hq₀ : 0 < q₀) (hM : 1 ≤ M) (hKM : 1 < K * M) (hMB : M * B_cur ≤ B_v)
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
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM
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
  q | 0 => 2 ^ 180 | 1 => 2 ^ 220 | n + 2 => 2 ^ (540 + 180 * n)
  q_pos j := by cases j with | zero => positivity | succ j => cases j <;> positivity
  Δ | 0 => (2 : ℝ) ^ 40 | 1 => (2 : ℝ) ^ 40 | _ + 2 => (2 : ℝ) ^ 180
  Δ_pos j := by cases j with | zero => positivity | succ j => cases j <;> positivity
  scale_step k := by
    cases k with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero =>
        dsimp only
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
          eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
      | succ n =>
        change (2 : ℝ) ^ 180 =
          ((2 ^ (540 + 180 * n) : ℕ) : ℝ) / ((2 ^ (540 + 180 * (n + 1)) : ℕ) : ℝ) *
            ((2 : ℝ) ^ 180) ^ 2
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
          eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
        exact congrArg ((2 : ℝ) ^ ·) (by omega)
  b := 1
  ksLen | 0 => 180 | 1 => 220 | n + 2 => 540 + 180 * n
  q_le_gadget j := by
    cases j with
    | zero => exact le_of_eq (by change 2 ^ 180 = 2 ^ (180 * 1); rw [mul_one])
    | succ j =>
      cases j with
      | zero => exact le_of_eq (by change 2 ^ 220 = 2 ^ (220 * 1); rw [mul_one])
      | succ n => exact le_of_eq (by change 2 ^ _ = 2 ^ (_ * 1); rw [mul_one])
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem metaWit_qrat (k : ℕ) :
    (metaWitParams.q (k + 2) : ℝ) / (metaWitParams.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180 := by
  change ((2 ^ (540 + 180 * k) : ℕ) : ℝ) / ((2 ^ (540 + 180 * (k + 1)) : ℕ) : ℝ) = _
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show 540 + 180 * (k + 1) = (540 + 180 * k) + 180 by omega,
    pow_add (2 : ℝ) (540 + 180 * k) 180, div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero)]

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
    calc |(Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21|
        ≤ |(Real.pi / (2 : ℝ) ^ 17) * y| + |Real.pi / (2 : ℝ) ^ 21| := abs_sub _ _
      _ = (Real.pi / (2 : ℝ) ^ 17) * |y| + Real.pi / (2 : ℝ) ^ 21 := by
          rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num)),
            abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      _ ≤ (4 / (2 : ℝ) ^ 17) * 1 + 4 / (2 : ℝ) ^ 21 := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 14 := by norm_num
  have hval : chebSum metaWitCoeffs y =
      1 - ((Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21) ^ 2 / 2 := by
    change ∑ i : Fin 4, metaWitCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    rw [Fin.sum_univ_four, show ((0 : Fin 4).val : ℤ) = 0 from rfl,
      show ((1 : Fin 4).val : ℤ) = 1 from rfl, show ((2 : Fin 4).val : ℤ) = 2 from rfl,
      T_zero, T_one, T_two]
    dsimp only [metaWitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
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
    let P := metaWitParams
    let E_c2s := 2 * (((2 ^ 1 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
      (|P.Δ 24 / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 1 / 2 : ℕ) : ℝ) +
        ((2 ^ 1 / 2 : ℕ) : ℝ) * 10) *
        (((2 ^ 1 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
          ((1 : ℕ) : ℝ))) +
      (((2 ^ 1 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
        ((1 : ℕ) : ℝ))
    let x0 := ckksChebBSGSErr P 1 1 21 E_c2s metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60)
    doubleAngleErr P 20 1 x0 ≤ (2 : ℝ) ^ 25 := by
  intro P E_c2s x0
  have hc : ∀ i : Fin 4, |metaWitCoeffs i| ≤ 2 := fun i => by
    have h1 := Real.pi_pos
    have h2 := Real.pi_lt_four
    fin_cases i
    · simp only [metaWitCoeffs, Fin.zero_eta, Matrix.cons_val_zero, abs_le]
      constructor
      all_goals nlinarith
    · simp only [metaWitCoeffs, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
      constructor
      all_goals nlinarith
    · simp only [metaWitCoeffs, Fin.reduceFinMk, Matrix.cons_val, abs_le]
      constructor
      all_goals nlinarith
    · simp [metaWitCoeffs]
  have hΔ2 : ∀ k, P.Δ (k + 2) = (2 : ℝ) ^ 180 := fun _ => rfl
  have hl2 : ∀ k, P.ksLen (k + 2) = 540 + 180 * k := fun _ => rfl
  have hb1 : P.b = 1 := rfl
  have hks1 : P.kskBound = 1 := rfl
  have hs1 : P.secretBound = 1 := rfl
  have ⟨h0_lo, h0_hi⟩ : (2 : ℝ) ^ 110 ≤ x0 ∧ x0 ≤ (2 : ℝ) ^ 121 := by
    have hq21 : (P.q 21 : ℝ) / (P.q 22 : ℝ) = 1 / (2 : ℝ) ^ 180 := metaWit_qrat 19
    have hq22 : (P.q 22 : ℝ) / (P.q 23 : ℝ) = 1 / (2 : ℝ) ^ 180 := metaWit_qrat 20
    have hq23 : (P.q 23 : ℝ) / (P.q 24 : ℝ) = 1 / (2 : ℝ) ^ 180 := metaWit_qrat 21
    have h3 : metaWitCoeffs 3 = 0 := by simp [metaWitCoeffs]
    dsimp only [x0, E_c2s]
    simp only [ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, chebQuot, chebRem,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, ↓reduceDIte, ↓reduceIte,
      Fin.reduceFinMk, Fin.cast_eq_self,
      hq21, hq22, hq23, hΔ2 19, hΔ2 20, hΔ2 21, hΔ2 22,
      hl2 20, hl2 22, hb1, hks1, hs1]
    have hnn0 := abs_nonneg (metaWitCoeffs 0)
    have hnn1 := abs_nonneg (metaWitCoeffs 1)
    have hnn2 := abs_nonneg (metaWitCoeffs 2)
    have hnn13 := abs_nonneg (metaWitCoeffs 1 - metaWitCoeffs 3)
    have hab13 := abs_sub (metaWitCoeffs 1) (metaWitCoeffs 3)
    have h3z : |metaWitCoeffs 3| = 0 := by simp [metaWitCoeffs]
    have hnn02 := abs_nonneg (metaWitCoeffs 0 - metaWitCoeffs 2)
    have hab02 := abs_sub (metaWitCoeffs 0) (metaWitCoeffs 2)
    norm_num
    constructor
    all_goals linarith only [hc 0, hc 1, hc 2, hnn0, hnn1, hnn2, hnn13, hab13, h3z, hnn02, hab02]
  have hx0_nn : 0 ≤ x0 := (by norm_num : (0 : ℝ) ≤ 2 ^ 110).trans h0_lo
  have hda19 : doubleAngleErr P 19 2 x0 ≤ (2 : ℝ) ^ 161 :=
    ((doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 19 2
      hx0_nn (by linarith only [h0_hi]) fun k hk x h1 h2 => by
        rw [show 2 + k = k + 2 by omega]
        simp only [mulRescaleErr, rescaleNoise]
        rw [show k + 2 + 1 = k + 3 by omega,
          show (P.q (k + 2) : ℝ) / (P.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180 from metaWit_qrat k,
          show k + 3 = (k + 1) + 2 by omega, hΔ2 (k + 1), hl2 (k + 1), hb1, hks1, hs1]
        simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
        have hkR : (k : ℝ) ≤ 19 := by exact_mod_cast hk.le
        constructor
        all_goals nlinarith only [h0_lo, h1, h2, hkR, sq_nonneg x]).trans
      (mul_le_mul_of_nonneg_left h0_hi (by positivity))).trans (by norm_num)
  set y := doubleAngleErr P 19 2 x0
  have h19_nn : 0 ≤ y := doubleAngleErr_nonneg P 19 2 hx0_nn
  change 2 * mulRescaleErr P 1 1 1 y y + 1 / 2 ≤ (2 : ℝ) ^ 25
  have hq1 : P.q 1 = 2 ^ 220 := rfl
  have hq2 : P.q 2 = 2 ^ (540 + 180 * 0) := by dsimp only [P, metaWitParams]
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hb1, hks1, hs1, hq1, hq2,
    hΔ2 0, hl2 0, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hqrat1 : (2 : ℝ) ^ 220 / (2 : ℝ) ^ (540 + 180 * 0) = 1 / (2 : ℝ) ^ 320 := by
    rw [show (540 + 180 * 0 : ℕ) = 220 + 320 by decide, pow_add, div_mul_eq_div_div,
      div_self (pow_ne_zero _ two_ne_zero)]
  have hsq : y * y ≤ (2 : ℝ) ^ 322 :=
    (mul_self_le_mul_self h19_nn hda19).trans_eq (by rw [← pow_add])
  have hm : (2 : ℝ) ^ 180 * 1 * y ≤ (2 : ℝ) ^ 341 := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hda19 (by positivity)).trans_eq (by rw [← pow_add])
  have hconst : ((2 ^ 1 : ℕ) : ℝ) * ((540 + 180 * 0 : ℕ) : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
      ((2 ^ 1 - 1 : ℕ) : ℝ) * 1 = 2160 := by norm_num
  have hrn : ((2 ^ 1 : ℕ) : ℝ) / 2 * (1 + ((2 ^ 1 : ℕ) : ℝ) * 1) = 3 := by norm_num
  have hsum : (2 : ℝ) ^ 180 * 1 * y + (2 : ℝ) ^ 180 * 1 * y + y * y + 2160 ≤
      (2 : ℝ) ^ 320 * (2 : ℝ) ^ 23 := by
    have hpow : (2 : ℝ) ^ 341 + (2 : ℝ) ^ 341 + (2 : ℝ) ^ 322 + 2160 ≤
        (2 : ℝ) ^ 320 * (2 : ℝ) ^ 23 := by
      have h2160 : (2160 : ℝ) ≤ (2 : ℝ) ^ 320 :=
        (by norm_num : (2160 : ℝ) ≤ (2 : ℝ) ^ 12).trans
          (pow_le_pow_right₀ (by norm_num) (by decide))
      rw [show (341 : ℕ) = 320 + 21 by decide, show (322 : ℕ) = 320 + 2 by decide,
        pow_add, pow_add]
      have hfac := mul_le_mul_of_nonneg_left
        (by norm_num : (2 : ℝ) ^ 21 * 2 + (2 : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ 23)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 320)
      rw [show (2 : ℝ) ^ 320 * ((2 : ℝ) ^ 21 * 2 + (2 : ℝ) ^ 2 + 1) =
        (2 : ℝ) ^ 320 * (2 : ℝ) ^ 21 + (2 : ℝ) ^ 320 * (2 : ℝ) ^ 21 +
          (2 : ℝ) ^ 320 * (2 : ℝ) ^ 2 + (2 : ℝ) ^ 320 by ring] at hfac
      exact (add_le_add le_rfl h2160).trans hfac
    exact (add_le_add (add_le_add (add_le_add hm hm) hsq) le_rfl).trans hpow
  rw [hqrat1]
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hconst hrn ⊢
  rw [hconst, hrn]
  have hmul : (1 : ℝ) / (2 : ℝ) ^ 320 *
      ((2 : ℝ) ^ 180 * 1 * y + (2 : ℝ) ^ 180 * 1 * y + y * y + 2160) ≤ (2 : ℝ) ^ 23 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero _ two_ne_zero), one_mul])
  linarith only [hmul, (by norm_num : 2 * ((2 : ℝ) ^ 23 + 3) + 1 / 2 ≤ (2 : ℝ) ^ 25)]

-- W1: Joint-satisfiability witness at `m = 1` (`d = 2`, `h = 1`), `b = 1, s = 1, r = 20`,
-- `ℓ_out = 1, q₀ = 2 ^ 80 < 2 ^ 220 = P.q 1, K = 1, t = 2, M = ![4, 4], B_cur = ![2 ^ 65, 2 ^ 65]`:
-- proves `q₀ < P.q 1`, strict decrease `E_2 < E_0` (exercising the `t' + 1` branch of `hBstep`),
-- and end-to-end `decrypt_ckksMetaBootstrap_error_le < 1 / 3` (strictly below `‖z j‖ = 1 / 2`).
private example :
    let P := metaWitParams
    let q₀ : ℕ := 2 ^ 80
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 24, 1⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 1, 1⟩
    let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let e_err : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 5]
    let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 1)) : KeySwitchKey (2 ^ 1) q ℓ :=
      kskEncrypt 1 (castPoly s_key) tgt (fun _ => a q) (fun _ => e_err)
    let keys : BootstrapKeys P 24 1 ksC2s ksS2c :=
      ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
       fun k => mkKsk (P.q 24) (P.ksLen 24)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 24) s_key)),
       mkKsk (P.q 24) (P.ksLen 24)
        (galoisAutomorph 3 (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero))
          (castPoly (q := P.q 24) s_key)),
       fun k => mkKsk (P.q 1) (P.ksLen 1)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 1) s_key))⟩
    let Δ_c2s := P.Δ 24 / (2 * (2 : ℝ) ^ 82)
    let Δ_s2c0 := (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1
    let Δ_s2c1 := (1 / (4 : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1
    let diags0 : BootstrapDiags 1 :=
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δ_s2c0 fun j => slotToCoeffMat 1 hi j (j + k)⟩
    let diags1 : BootstrapDiags 1 :=
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δ_s2c1 fun j => slotToCoeffMat 1 hi j (j + k)⟩
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 / 2 : ℂ)
    let ct_in := encrypt (castPoly (q := q₀) s_key) (a q₀)
      (encode (m := 1) (by decide) ((2 : ℝ) ^ 67) z) e_err
    let E0 := ckksBootstrapErr P 1 1 20 1 q₀ (2 ^ 68) ksC2s ksS2c metaWitCoeffs
      ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60)
    let E2 := ckksMetaBootstrapErr P 1 1 20 1 q₀ (2 ^ 68) 1 ksC2s ksS2c metaWitCoeffs
      ((2 : ℝ) ^ 82) 2 (fun _ => 4) (fun _ => 2 ^ 65) (fun _ => metaWitCoeffs)
      (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60)
    q₀ < P.q 1 ∧ q₀ ∣ P.q 1 ∧ E2 < E0 ∧
      ∀ j, ‖decrypt (pow_ne_zero 1 two_ne_zero) ((1 : ℝ) * (2 : ℝ) ^ 67)
        (castPoly (q := P.q 1) s_key)
        (ckksMetaBootstrap (r := 20) P keys 1 diags0 metaWitCoeffs 2
          (fun _ => 4) (fun _ => diags1) (fun _ => metaWitCoeffs) ct_in) j - z j‖ < 1 / 3 := by
  intro P q₀ ksC2s ksS2c s_key e_err a mkKsk keys Δ_c2s Δ_s2c0 Δ_s2c1 diags0 diags1 z ct_in E0 E2
  have hltq : q₀ < P.q 1 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hdiv : q₀ ∣ P.q 1 := Nat.pow_dvd_pow 2 (by decide)
  have he : ∀ i : Fin (2 ^ 1), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hkeys : ValidBootstrapKeys s_key keys := by
    have hvk (P' : LeveledParams 1) (hb1 : P'.b = 1) (hks1 : P'.kskBound = 1)
        (hs1 : P'.secretBound = 1) :
        ValidBootstrapKeys s_key (⟨fun k => mkKsk (P'.q k) (P'.ksLen k)
            (castPoly (q := P'.q k) s_key ^ 2),
          fun k => mkKsk (P'.q 24) (P'.ksLen 24)
            (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P'.q 24) s_key)),
          mkKsk (P'.q 24) (P'.ksLen 24)
            (galoisAutomorph 3 (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero))
              (castPoly (q := P'.q 24) s_key)),
          fun k => mkKsk (P'.q 1) (P'.ksLen 1)
            (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P'.q 1) s_key))⟩ :
          BootstrapKeys P' 24 1 ⟨1, P'.ksLen 24, 1⟩ ⟨1, P'.ksLen 1, 1⟩) := by
      have hg' (k : ℕ) : P'.q k ≤ 2 ^ (P'.ksLen k * 1) := by
        simpa only [hb1] using P'.q_le_gadget k
      have hmk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 1)) :
          IsKSK 1 (castPoly s_key) tgt (mkKsk q ℓ tgt) (fun _ => e_err) :=
        isKSK_kskEncrypt 1 (castPoly s_key) tgt _ _
      exact ⟨⟨by simpa only [hs1] using (fun i : Fin (2 ^ 1) => by fin_cases i <;> decide),
          fun k => ⟨fun _ => e_err, by simpa only [hb1] using hmk _ _ _,
            by simpa only [hks1] using fun _ => he⟩⟩,
        ⟨hg' 24, fun _ => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
        ⟨hg' 24, ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
        ⟨hg' 1, fun _ => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩⟩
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
  have hsc_le : (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1 ≤ (2 : ℝ) ^ 40 / 6 := by
    change (1 : ℝ) * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 40 ≤ _
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, div_div,
      show (2 : ℝ) ^ 80 / (2 * Real.pi * (2 : ℝ) ^ 40) = (2 : ℝ) ^ 40 / (2 * Real.pi) by
        rw [show (80 : ℕ) = 40 + 40 by decide, pow_add]
        field_simp [pow_ne_zero 40 (two_ne_zero (α := ℝ))]]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hE0_lt : E0 < (2 : ℝ) ^ 65 := by
    have hΔ24_pos : 0 < P.Δ 24 / (2 * (2 : ℝ) ^ 82) := div_pos (P.Δ_pos 24) (by positivity)
    have hsc_pos : 0 < (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1 :=
      div_pos (mul_pos one_pos (div_pos (by positivity) Real.two_pi_pos)) (P.Δ_pos 1)
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
    have ht4 : (2 : ℝ) * 1 * (2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2) *
        ((2 ^ 68 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ 50 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [hpi2] : 2 * Real.pi ^ 2 ≤ 32)
          (by positivity)) (by positivity)) (by norm_num)).trans (by norm_num [q₀])
    have hl1 : P.ksLen 1 = 220 := rfl
    have hks_v : ((2 ^ 1 : ℕ) : ℝ) * (ksS2c.ℓ : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
        ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ) = 880 := by
      dsimp only [ksS2c]
      rw [hl1]
      norm_num
    dsimp only [E0]
    simp only [ckksBootstrapErr]
    rw [hks_v, show ((2 ^ 1 / 2 : ℕ) : ℝ) = 1 by norm_num,
      show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num,
      show 1 + 20 + 1 + 1 + 1 = 24 by decide,
      abs_of_pos hΔ24_pos, abs_of_pos hsc_pos, Nat.cast_one]
    have hda_le' := metaWit_da20_le
    dsimp only [ksC2s] at hda_le' ⊢
    simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
      Nat.cast_one, Nat.cast_ofNat] at hda_le' ht4 ⊢
    rw [abs_of_pos (show 0 < metaWitParams.Δ 24 / (2 * 2 ^ 82) from hΔ24_pos)] at hda_le'
    have hΔ1 : P.Δ 1 = (2 : ℝ) ^ 40 := rfl
    rw [hΔ1] at hsc_le ⊢
    have hda_nn' (u : ℝ) : 0 ≤ doubleAngleErr P 20 1
        (ckksChebBSGSErr P 1 1 21 u metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60)) :=
      doubleAngleErr_nonneg P 20 1 (add_pos_of_pos_of_nonneg
        (ckksChebBSGSErr_pos P 1 1 21 u metaWitCoeffs)
        (mul_nonneg (P.Δ_pos 21).le (by positivity))).le
    have hsc_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 40 / 6 := by positivity
    linarith only [hsc_le, hda_le', mul_le_mul hsc_le hda_le' (hda_nn' _) hsc_nn, ht4]
  have hE2_lt_E0 : E2 < E0 := by
    simpa only [E0, E2, ckksMetaBootstrapErr, Nat.cast_one, Nat.cast_ofNat] using
      ckksBootstrapErr_refine_lt (m := 1) (b := 1) (s := 1) (r := 20) (ℓ_out := 1) (q₀ := q₀)
        (B_v := 2 ^ 68) (K := 1) (M := 4) (B_cur := 2 ^ 65) le_rfl (by positivity) (by decide)
        (by decide) (by decide) P ksC2s ksS2c metaWitCoeffs (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have hdec := decrypt_ckksMetaBootstrap_error_le (by norm_num [q₀]) le_rfl P s_key keys hkeys
    hdiv diags0 metaWitCoeffs 2 (fun _ => 4) (fun _ => 2 ^ 65)
    (fun _ => diags1) (fun _ => metaWitCoeffs) ((2 : ℝ) ^ 82) (fun _ => (2 : ℝ) ^ 82)
    (by positivity) (by positivity)
    (by
      have hs1 : P.secretBound = 1 := rfl
      norm_num [hs1, q₀])
    (by simpa only [Δ_c2s, Δ_s2c0, diags0, q₀, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat] using hdiags Δ_s2c0)
    metaWit_cheb_approx ct_in v_in z hvin (phase_encrypt _ _ _ _) hz (fun _ => by decide)
    (fun _ => by norm_num [q₀]) (fun _ => by positivity)
    (fun _ => by
      have hs1 : P.secretBound = 1 := rfl
      norm_num [hs1, q₀])
    (fun _ => by simpa only [Δ_c2s, Δ_s2c1, diags1, q₀, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat] using hdiags Δ_s2c1)
    (fun _ => metaWit_cheb_approx) (fun k => by
      fin_cases k
      · simpa only [ckksMetaBootstrapErr, Fin.val_zero, E0, q₀, Nat.cast_one, Nat.cast_pow,
          Nat.cast_ofNat] using hE0_lt.le
      · simpa only [ckksMetaBootstrapErr, Fin.val_one, E2, q₀, Nat.cast_pow,
          Nat.cast_ofNat] using (hE2_lt_E0.trans hE0_lt).le)
    (by
      have hq1 : P.q 1 = 2 ^ 220 := rfl
      have hE2_eq : ckksMetaBootstrapErr P 1 1 20 1 (2 ^ 80) (2 ^ 68) 1 ksC2s ksS2c metaWitCoeffs
          ((2 : ℝ) ^ 82) 2 (fun _ => 4) (fun _ => 2 ^ 65) (fun _ => metaWitCoeffs)
          (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60) = E2 := rfl
      rw [hq1, hE2_eq]
      norm_num
      linarith only [hE2_lt_E0, hE0_lt])
  refine ⟨hltq, hdiv, hE2_lt_E0, fun j =>
    lt_of_le_of_lt (by simpa only [Nat.cast_one] using hdec j) ?_⟩
  change 3 / (2 : ℝ) ^ 67 + E2 / ((1 : ℝ) * (2 : ℝ) ^ 67) < 1 / 3
  norm_num
  linarith only [hE2_lt_E0, hE0_lt]

-- W2: Boundary checks — `t = 0` recovery and `m = 0` vacuous-slot phase identity (arbitrary keys,
-- diagonals, coefficients, `K = 0`, `M = 0`).
private example {b s r ℓ_out q₀ : ℕ} (P : LeveledParams 0) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ 0))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags 0) (c0 : Fin (2 ^ (b + s)) → ℝ)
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
    ckksMetaBootstrap_phase_and_error_le P s_key keys hdiv diags0 c0 2 (fun _ => 0) (fun _ => 0)
      diagsStep cStep 0 (fun _ => 0) hab hab hab hab hab hab hab ct_in v_in hab hab hab hab hab
      hab hab hab hab⟩

end Cslib.Crypto.RLWE.CKKS
