/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2D
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed Homomorphic 2D Zero-Padded Cross-Correlation for CKKS

Canonical-embedding semantics, approximate phase and error bounds, and unrescaled / rescaled
decryption bounds for depth-0 plaintext-kernel one-sided (bottom/right) zero-padded 2D
cross-correlation (`SlotBatching.slotConv2D`) over the `2 ^ m / 2` complex slots of
`CslibFrontier.Crypto.Computational.RLWE.CKKS`, reusing `SlotBatching.pack2D`,
`SlotBatching.conv2DZeroPad`, `SlotBatching.conv2DMaskSlots`, `SlotBatching.conv2DPlainPoly`,
`SlotBatching.slotConv2DActiveCount`, `SlotBatching.slotConv2DNoise`, and
`SlotBatching.slotConv2D_phase_and_noise_le` directly (background: [CheonKimKimSong2017],
[CheonHanKimKimSong2018], [GentryHaleviSmart2012], [GentryHaleviSmart2012b]):

1. **Exact complex-slot plaintext 2D convolution identity (`canonicalEmbed_conv2DPlainPoly`):**
   proves over `ℂ` that `canonicalEmbed (conv2DPlainPoly H W mask p)` equals
   `SlotBatching.pack2D hHW (SlotBatching.conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0`
   whenever `p` embeds `img` and each active mask embeds `conv2DMaskSlots`.
2. **Approximate CKKS phase and canonical-embedding error bounds (`ckksConv2DApproxErrBound`,
   `ckksConv2DApproxErrBound_nonneg`, `slotConv2D_ckks_phase_and_error_le`):** composes
   `SlotBatching.slotConv2D_phase_and_noise_le` at `η = 1` with the slotwise product estimate
   `CKKS.norm_mul_approx_add_le` for approximate encrypted images and approximate encoded masks
   (including `CKKS.encode`), outputting at scale `Δ_m * Δ_x`.
3. **Unrescaled and rescaled CKKS decryption (`decrypt_slotConv2D_ckks_error_le`,
   `decrypt_rescale_slotConv2D_ckks_error_le`):** derives direct no-wrap bounds from
   `CKKS.abs_coeffs_int_le_of_approx` against the exact kernel-weighted slot bound `K_norm * B_x`
   (no redundant uniform magnitude parameter `M`), and applies `CKKS.rescale_phase_error_le` for
   post-convolution modulus rescaling `q → q'`.

## Scope

* All results are deterministic algebraic identities and worst-case canonical-embedding error
  bounds over `Negacyclic (ZMod q) (2 ^ m)` reusing `SlotBatching.slotConv2D` (zero
  relinearization keys, multiplicative depth `0`, `min kH H * min kW W - 1` nonzero rotations using
  truncated `ℕ` subtraction, hence `0` when active count is `≤ 1`).
* Single-channel CKKS embeds one `H × W` grid into `2 ^ m / 2` complex slots by passing
  `fun _ : Fin 2 => img` and `fun _ : Fin 2 => kernel` into row `0` of `SlotBatching.pack2D`,
  `SlotBatching.conv2DZeroPad`, and `SlotBatching.conv2DMaskSlots` with zero duplicate packing
  definitions.
* Sharpness guards match `SlotBatching.slotConv2D_phase_and_noise_le`: `hq` is gated on
  `1 < slotConv2DActiveCount H W kH kW →`, `hksk`/`he_ksk`/`hmask_bd` quantify only over active
  nonzero shifts `dr.val * W + dc.val ≠ 0`, and `hph`/`hvin`/`himg`/`hdec` are gated on
  `slotConv2DActiveCount H W kH kW ≠ 0 →`. Empty kernels (`kH = 0` or `kW = 0`) yield exact zero
  output and error; `1 × 1` kernels incur zero rotation key-switching error.
* Probabilistic/sub-Gaussian noise bounds, circular 2D convolution, multi-channel strided layers,
  RNS/hybrid key switching, and security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksConv2DApproxErrBound`: closed-form canonical-embedding error bound
  for approximate `SlotBatching.slotConv2D` at scale `Δ_m * Δ_x`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.norm_conv2DZeroPad_le`: kernel-weighted `ℓ_∞` magnitude bound for
  `SlotBatching.conv2DZeroPad`.
* `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_conv2DPlainPoly`: exact complex-slot plaintext 2D
  convolution identity for `SlotBatching.conv2DPlainPoly`.
* `Cslib.Crypto.RLWE.CKKS.ckksConv2DApproxErrBound_nonneg`: nonnegativity of
  `ckksConv2DApproxErrBound`.
* `Cslib.Crypto.RLWE.CKKS.embedInt_conv2DPlainPoly_approx_le`: canonical-embedding approximation
  error bound for `SlotBatching.conv2DPlainPoly` at scale `Δ_m * Δ_x`.
* `Cslib.Crypto.RLWE.CKKS.slotConv2D_ckks_phase_and_error_le`: exact phase and worst-case
  canonical-embedding error bound for `SlotBatching.slotConv2D` with approximate masks and input.
* `Cslib.Crypto.RLWE.CKKS.decrypt_slotConv2D_ckks_error_le`: unrescaled CKKS slotwise decryption
  error bound for `SlotBatching.slotConv2D`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_rescale_slotConv2D_ckks_error_le`: rescaled (`q → q'`) CKKS
  slotwise decryption error bound for `CKKS.rescale q q' (SlotBatching.slotConv2D ...)`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS,
  pp. 360–384, Springer, 2018.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417,
  pp. 850–867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching

/-! ### Private Helpers -/

private theorem sum_active_kernel_norm_eq_zero {H W kH kW : ℕ}
    (kernel : Fin kH → Fin kW → ℂ) (hact0 : slotConv2DActiveCount H W kH kW = 0) :
    (∑ dr : Fin kH, ∑ dc : Fin kW,
      if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else (0 : ℝ)) = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) hact0

private theorem slot_eq_finProd {H W h : ℕ} (hHW : H * W = h) (j : Fin h) :
    let rc := finProdFinEquiv.symm (finCongr hHW.symm j)
    j = Fin.cast hHW (finProdFinEquiv (rc.1, rc.2)) := by
  apply Fin.ext
  exact (Nat.mod_add_div j.val W).symm

/-! ### 1. Exact Complex-Slot Plaintext 2D Convolution Identity -/

/-- Kernel-weighted `ℓ_∞` magnitude bound for single-channel `SlotBatching.conv2DZeroPad`. -/
theorem norm_conv2DZeroPad_le {H W kH kW : ℕ}
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ) {B_x : ℝ}
    (himg : ∀ r c, ‖img r c‖ ≤ B_x) (r : Fin H) (c : Fin W) :
    ‖conv2DZeroPad (fun _ => kernel) (fun _ => img) 0 r c‖ ≤
      (∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0) * B_x := by
  have hBx : 0 ≤ B_x := (norm_nonneg _).trans (himg r c)
  rw [conv2DZeroPad, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun dr _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun dc _ => ?_)
  by_cases h : r.val + dr.val < H ∧ c.val + dc.val < W
  · have hact : dr.val < H ∧ dc.val < W := ⟨by omega, by omega⟩
    rw [dite_eq_left h, ite_eq_left hact, norm_mul]
    exact mul_le_mul_of_nonneg_left (himg _ _) (norm_nonneg _)
  · rw [dite_eq_right h, norm_zero]
    split_ifs <;> positivity

/-- Exact complex-slot plaintext 2D convolution identity: applying `canonicalEmbed` to
`SlotBatching.conv2DPlainPoly` on an encoded `H × W` image recovers `SlotBatching.conv2DZeroPad`
in every slot when each active mask encodes `SlotBatching.conv2DMaskSlots`. -/
theorem canonicalEmbed_conv2DPlainPoly {m H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    (mask : Fin kH → Fin kW → Negacyclic ℂ (2 ^ m)) (p : Negacyclic ℂ (2 ^ m))
    (hp : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ j, canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p j =
        pack2D hHW (fun _ => img) 0 j)
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W →
      ∀ j, canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (mask dr dc) j =
        conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j)
    (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (conv2DPlainPoly H W mask p) j =
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j := by
  have hm : 1 ≤ m := one_le_of_fin_half j
  let rc := finProdFinEquiv.symm (finCongr hHW.symm j)
  rw [slot_eq_finProd hHW j, pack2D_apply, conv2DPlainPoly, conv2DZeroPad]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  by_cases hact : dr.val < H ∧ dc.val < W
  · have hne0 : slotConv2DActiveCount H W kH kW ≠ 0 := by
      unfold slotConv2DActiveCount
      exact Nat.mul_ne_zero (by omega) (by omega)
    rw [ite_eq_left hact, map_mul, Pi.mul_apply, hmask dr dc hact, conv2DMaskSlots_apply,
      canonicalEmbed_automorph_five_pow hm, hp hne0]
    by_cases h : rc.1.val + dr.val < H ∧ rc.2.val + dc.val < W
    · have hidx : (⟨((Fin.cast hHW (finProdFinEquiv (rc.1, rc.2))).val +
            (dr.val * W + dc.val)) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ :
            Fin (2 ^ m / 2)) =
          Fin.cast hHW (finProdFinEquiv (⟨rc.1.val + dr.val, h.1⟩, ⟨rc.2.val + dc.val, h.2⟩)) :=
        Fin.ext ((rotCol_val (dr.val * W + dc.val) _).symm.trans
          (congrArg Fin.val (rotCol_finProd hHW rc.1 rc.2 dr.val dc.val h.1 h.2)))
      rw [dite_eq_left h, ite_eq_left h, hidx, pack2D_apply]
    · rw [dite_eq_right h, ite_eq_right h, zero_mul]
  · rw [ite_eq_right hact, map_zero, Pi.zero_apply,
      dite_eq_right fun ⟨h1, h2⟩ => hact ⟨by omega, by omega⟩]

/-! ### 2. Approximate CKKS Phase and Canonical-Embedding Error Bounds -/

/-- Closed-form worst-case canonical-embedding error bound for `SlotBatching.slotConv2D` at output
scale `Δ_m * Δ_x` with kernel-mask approximation error `E_m`, encrypted-input error `E_in`, input
slot magnitude bound `B_x`, and key-switching error bound `B_ksk`. -/
@[expose] noncomputable def ckksConv2DApproxErrBound {kH kW : ℕ} (d b ℓ B_ksk B_mask H W : ℕ)
    (kernel : Fin kH → Fin kW → ℂ) (Δ_m Δ_x B_x E_m E_in : ℝ) : ℝ :=
  let c_act : ℝ := (slotConv2DActiveCount H W kH kW : ℝ)
  let K_norm : ℝ := ∑ dr : Fin kH, ∑ dc : Fin kW,
    if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
  Δ_m * K_norm * E_in + c_act * (Δ_x * B_x * E_m + E_m * E_in) +
    (d : ℝ) * (slotConv2DNoise d b ℓ B_ksk B_mask H W kH kW : ℝ)

/-- Nonnegativity of `ckksConv2DApproxErrBound` under nonnegative scales, image bound, and
approximation error bounds. -/
theorem ckksConv2DApproxErrBound_nonneg {kH kW : ℕ} (d b ℓ B_ksk B_mask H W : ℕ)
    (kernel : Fin kH → Fin kW → ℂ) {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : 0 ≤ Δ_m) (hΔ_x : 0 ≤ Δ_x) (hB_x : 0 ≤ B_x) (hE_m : 0 ≤ E_m) (hE_in : 0 ≤ E_in) :
    0 ≤ ckksConv2DApproxErrBound d b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in := by
  unfold ckksConv2DApproxErrBound
  have hK : 0 ≤ ∑ dr : Fin kH, ∑ dc : Fin kW,
      if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  positivity

private theorem slotConv2D_ckks_term_le {m H W kH kW : ℕ} (hm : 1 ≤ m)
    (hHW : H * W = 2 ^ m / 2)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (v_in : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ} (hΔ_m : 0 ≤ Δ_m) (hΔ_x : 0 ≤ Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvin : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : ∀ r c, ‖img r c‖ ≤ B_x)
    (j : Fin (2 ^ m / 2)) (dr : Fin kH) (dc : Fin kW) :
    let hd := pow_ne_zero m two_ne_zero
    let rc := finProdFinEquiv.symm (finCongr hHW.symm j)
    ‖embedInt hd (if dr.val < H ∧ dc.val < W then
        mask dr dc * galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) v_in
      else 0) j -
      ((Δ_m * Δ_x : ℝ) : ℂ) *
        (if h : rc.1.val + dr.val < H ∧ rc.2.val + dc.val < W then
          kernel dr dc * img ⟨rc.1.val + dr.val, h.1⟩ ⟨rc.2.val + dc.val, h.2⟩ else 0)‖ ≤
      (if dr.val < H ∧ dc.val < W then Δ_m * ‖kernel dr dc‖ * E_in else 0) +
        (if dr.val < H ∧ dc.val < W then Δ_x * B_x * E_m + E_m * E_in else 0) := by
  intro hd rc
  have hj : j = Fin.cast hHW (finProdFinEquiv (rc.1, rc.2)) := slot_eq_finProd hHW j
  by_cases hact : dr.val < H ∧ dc.val < W
  · simp only [hact, and_self, ↓reduceIte, map_mul, Pi.mul_apply, embedInt_apply,
      mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm]
    let j' : Fin (2 ^ m / 2) :=
      ⟨(j.val + (dr.val * W + dc.val)) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
    have ha_bd : ‖(Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤
        Δ_m * ‖kernel dr dc‖ := by
      rw [hj, conv2DMaskSlots_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΔ_m]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero, mul_zero] using mul_nonneg hΔ_m (norm_nonneg (kernel dr dc))
    have hb_bd : ‖(Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j'‖ ≤ Δ_x * B_x := by
      simpa only [pack2D, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ_x] using
        mul_le_mul_of_nonneg_left (himg _ _) hΔ_x
    have hab : ((Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j) *
        ((Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j') =
        ((Δ_m * Δ_x : ℝ) : ℂ) *
          (if h : rc.1.val + dr.val < H ∧ rc.2.val + dc.val < W then
            kernel dr dc * img ⟨rc.1.val + dr.val, h.1⟩ ⟨rc.2.val + dc.val, h.2⟩ else 0) := by
      rw [hj, conv2DMaskSlots_apply, Complex.ofReal_mul]
      by_cases h : rc.1.val + dr.val < H ∧ rc.2.val + dc.val < W
      · rw [dite_eq_left h, ite_eq_left h, show j' = Fin.cast hHW (finProdFinEquiv
            (⟨rc.1.val + dr.val, h.1⟩, ⟨rc.2.val + dc.val, h.2⟩)) from
          Fin.ext (by
            simpa only [j', hj] using (rotCol_val (dr.val * W + dc.val) _).symm.trans
              (congrArg Fin.val (rotCol_finProd hHW rc.1 rc.2 dr.val dc.val h.1 h.2))),
          pack2D_apply]
        ring
      · simp [h]
    simpa only [add_zero, hab, add_assoc] using norm_mul_approx_add_le (k := 0) (K := 0) ha_bd hb_bd
      (by simpa only [embedInt_apply] using hmask_approx dr dc hact j)
      (by simpa only [embedInt_apply] using hvin j') (by simp)
  · simp [hact, show ¬ (rc.1.val + dr.val < H ∧ rc.2.val + dc.val < W) by omega]

/-- Worst-case canonical-embedding approximation bound for `SlotBatching.conv2DPlainPoly` under
approximate integer masks and approximate input encoding at output scale `Δ_m * Δ_x`. -/
theorem embedInt_conv2DPlainPoly_approx_le {m H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (v_in : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ} (hΔ_m : 0 ≤ Δ_m) (hΔ_x : 0 ≤ Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvin : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : ∀ r c, ‖img r c‖ ≤ B_x)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (conv2DPlainPoly H W mask v_in) j -
      ((Δ_m * Δ_x : ℝ) : ℂ) *
        pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      Δ_m * (∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0) * E_in +
        (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) := by
  have hm : 1 ≤ m := one_le_of_fin_half j
  rw [show pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j =
      conv2DZeroPad (fun _ => kernel) (fun _ => img) 0
        (finProdFinEquiv.symm (finCongr hHW.symm j)).1
        (finProdFinEquiv.symm (finCongr hHW.symm j)).2 from rfl,
    conv2DPlainPoly, conv2DZeroPad]
  simp only [map_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun dr _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun dc _ =>
      slotConv2D_ckks_term_le hm hHW mask v_in kernel img hΔ_m hΔ_x
        hmask_approx hvin himg j dr dc))).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, sum_active_const]
  rw [Finset.sum_mul]
  refine congrArg (· + _) (Finset.sum_congr rfl fun dr _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun dc _ => by split_ifs <;> ring

/-- Exact phase and worst-case canonical-embedding error bound for `SlotBatching.slotConv2D`
under approximate encrypted inputs and approximate integer masks (e.g. `CKKS.encode`): reuses
`SlotBatching.slotConv2D_phase_and_noise_le` at `η = 1` with sharp guards for empty and `1 × 1`
kernels. -/
theorem slotConv2D_ckks_phase_and_error_le {m q b ℓ B_ksk B_mask H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq_pos : 1 < slotConv2DActiveCount H W kH kW → 0 < q)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 ≤ Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 ≤ Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x) :
    let hd := pow_ne_zero m two_ne_zero
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (slotConv2D b ℓ H W rotKeys mask ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j -
          ((Δ_m * Δ_x : ℝ) : ℂ) *
            pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
          ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · refine ⟨0, by rw [slotConv2D_eq_zero_of_active_zero (b := b) rotKeys mask ct hact0]
                  simp [Ciphertext.phase], fun j => ?_⟩
    rw [slot_eq_finProd hHW j, pack2D_apply, conv2DZeroPad_eq_zero_of_active_zero _ _ hact0]
    simp [ckksConv2DApproxErrBound, sum_active_kernel_norm_eq_zero kernel hact0,
      slotConv2DNoise, hact0]
  obtain ⟨e_ks, hph_out, he_ks⟩ := slotConv2D_phase_and_noise_le (η := 1) hq_pos hq s rotKeys
    e_ksk (fun dr dc h1 h2 => by simpa only [Nat.cast_one, one_zsmul] using hksk dr dc h1 h2)
    he_ksk mask hmask_bd ct v_in hph
  refine ⟨conv2DPlainPoly H W mask v_in + e_ks, by simpa only [Nat.cast_one, one_zsmul] using
    hph_out, fun j => ?_⟩
  have hmain := embedInt_conv2DPlainPoly_approx_le hHW mask v_in kernel img (hΔ_m hact0)
    (hΔ_x hact0) hmask_approx (hvin hact0) (himg hact0) j
  rw [map_add, Pi.add_apply, add_sub_right_comm, ckksConv2DApproxErrBound]
  exact (norm_add_le _ _).trans (add_le_add hmain (norm_embedInt_le (pow_ne_zero m two_ne_zero)
    e_ks (B := (slotConv2DNoise (2 ^ m) b ℓ B_ksk B_mask H W kH kW : ℝ))
    (fun i => by exact_mod_cast he_ks i) j))

/-! ### 3. Unrescaled and Rescaled CKKS Decryption Bounds -/

/-- Unrescaled CKKS slotwise decryption error bound for `SlotBatching.slotConv2D`: derives the
no-wrap condition directly from `CKKS.abs_coeffs_int_le_of_approx` and the exact kernel-weighted
slot bound `K_norm * B_x` (no redundant uniform magnitude parameter `M`). -/
theorem decrypt_slotConv2D_ckks_error_le {m q b ℓ B_ksk B_mask H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in <
        (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) s
        (slotConv2D b ℓ H W rotKeys mask ct) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · have hdec0 : decrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) s 0 j = 0 := by
      rw [decrypt_apply, Ciphertext.phase_zero, decode_apply]
      simp [centerLiftPoly]
    rw [slotConv2D_eq_zero_of_active_zero (b := b) rotKeys mask ct hact0, hdec0,
      slot_eq_finProd hHW j, pack2D_apply, conv2DZeroPad_eq_zero_of_active_zero _ _ hact0]
    simp [ckksConv2DApproxErrBound, sum_active_kernel_norm_eq_zero kernel hact0,
      slotConv2DNoise, hact0]
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hact' := hact0
  simp only [slotConv2DActiveCount, Nat.mul_eq_zero, not_or] at hact'
  have hB_x : 0 ≤ B_x := (norm_nonneg _).trans (himg hact0 ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hE_m : 0 ≤ E_m := (norm_nonneg _).trans
    (hmask_approx ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨show 0 < H by omega, show 0 < W by omega⟩ j)
  have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hvin hact0 j)
  have hE_nn := ckksConv2DApproxErrBound_nonneg (2 ^ m) b ℓ B_ksk B_mask H W kernel
    (hΔ_m hact0).le (hΔ_x hact0).le hB_x hE_m hE_in
  have hq_pos : 1 < slotConv2DActiveCount H W kH kW → 0 < q := fun _ => by
    have hK_nn : 0 ≤ ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hpos : (0 : ℝ) < (q : ℝ) := by
      have := hdec hact0
      nlinarith [mul_nonneg (mul_pos (hΔ_m hact0) (hΔ_x hact0)).le (mul_nonneg hK_nn hB_x)]
    exact_mod_cast hpos
  obtain ⟨v_out, hph_out, herr_out⟩ := slotConv2D_ckks_phase_and_error_le hHW hq_pos hq s
    rotKeys e_ksk hksk he_ksk mask hmask_bd kernel img (fun _ => (hΔ_m hact0).le)
    (fun _ => (hΔ_x hact0).le) hmask_approx ct v_in hph hvin himg
  have hM : ∀ l : Fin (2 ^ m / 2),
      ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 l‖ ≤
        (∑ dr : Fin kH, ∑ dc : Fin kW,
          if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0) * B_x := fun l => by
    rw [slot_eq_finProd hHW l, pack2D_apply]
    exact norm_conv2DZeroPad_le kernel img (himg hact0) _ _
  have hnowrap : ∀ i : Fin (2 ^ m), |(v_out.coeffs i : ℝ)| < (q : ℝ) / 2 := fun i =>
    (abs_coeffs_int_le_of_approx hm (mul_pos (hΔ_m hact0) (hΔ_x hact0)).le v_out _ hM herr_out
      i).trans_lt (hdec hact0)
  exact decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (mul_pos (hΔ_m hact0) (hΔ_x hact0))
    s _ v_out _ hph_out hnowrap herr_out j

private theorem norm_rescale_embed_sub_le {m q q' : ℕ} {Δ E_out B_rs : ℝ}
    (v_out v' : Negacyclic ℤ (2 ^ m)) (e_rs : Negacyclic ℝ (2 ^ m))
    (target : Fin (2 ^ m / 2) → ℂ)
    (hv'_eq : mapPoly (Int.castRingHom ℝ) v' =
      ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v_out + e_rs)
    (herr_out : ∀ l, ‖embedInt (pow_ne_zero m two_ne_zero) v_out l - (Δ : ℂ) * target l‖ ≤ E_out)
    (he_rs_emb : ∀ l, ‖canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
      (mapPoly Complex.ofRealHom e_rs) l‖ ≤ B_rs)
    (l : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) v' l -
      ((((q' : ℝ) / (q : ℝ)) * Δ : ℝ) : ℂ) * target l‖ ≤
      (q' : ℝ) / (q : ℝ) * E_out + B_rs := by
  let r : ℝ := (q' : ℝ) / (q : ℝ)
  rw [show embedInt (pow_ne_zero m two_ne_zero) v' l - ((r * Δ : ℝ) : ℂ) * target l =
      (r : ℂ) * (embedInt (pow_ne_zero m two_ne_zero) v_out l - (Δ : ℂ) * target l) +
        canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (mapPoly Complex.ofRealHom e_rs) l by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, hv'_eq, map_add,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, r]
    ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ (he_rs_emb l))
  simpa [r, abs_of_nonneg (by positivity : 0 ≤ r)] using
    mul_le_mul_of_nonneg_left (herr_out l) (by positivity : 0 ≤ r)

/-- Rescaled (`q → q'`) CKKS slotwise decryption error bound for
`CKKS.rescale q q' (SlotBatching.slotConv2D ...)`: combines `decrypt_slotConv2D_ckks_error_le`'s
error estimate with `CKKS.rescale_phase_error_le` at output scale `(q' / q) * (Δ_m * Δ_x)`. -/
theorem decrypt_rescale_slotConv2D_ckks_error_le {m q q' b ℓ B_ksk B_mask H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq_pos : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s_int : Negacyclic ℤ (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b (castPoly (q := q) s_int)
        (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (castPoly (q := q) s_int))
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 →
      ct.phase (castPoly (q := q) s_int) = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in
      let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
      let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      Δ' * (K_norm * B_x) + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in
    let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
    let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly (q := q') s_int)
        (rescale q q' (slotConv2D b ℓ H W rotKeys mask ct)) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' := by
  intro E_out B_rs Δ'
  have hBrs_nn : 0 ≤ B_rs := mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by norm_num))
  have hratio_nn : 0 ≤ (q' : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΔ'_nn : 0 ≤ Δ' := mul_nonneg hratio_nn (mul_pos hΔ_m hΔ_x).le
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · have hrs0 : rescale q q' (0 : Ciphertext (2 ^ m) q) = 0 := by
      apply Ciphertext.ext <;> exact Negacyclic.ext (funext fun _ => by simp [ZMod.modulusSwitch])
    have hdec0 : decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly (q := q') s_int) 0 j = 0 := by
      rw [decrypt_apply, Ciphertext.phase_zero, decode_apply]
      simp [centerLiftPoly]
    rw [slotConv2D_eq_zero_of_active_zero (b := b) rotKeys mask ct hact0, hrs0, hdec0,
      slot_eq_finProd hHW j, pack2D_apply, conv2DZeroPad_eq_zero_of_active_zero _ _ hact0,
      sub_zero, norm_zero]
    have hnum_nn : 0 ≤ (q' : ℝ) / (q : ℝ) * E_out + B_rs := by
      simp [E_out, ckksConv2DApproxErrBound, sum_active_kernel_norm_eq_zero kernel hact0,
        slotConv2DNoise, hact0, hBrs_nn]
    exact div_nonneg hnum_nn hΔ'_nn
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hact' := hact0
  simp only [slotConv2DActiveCount, Nat.mul_eq_zero, not_or] at hact'
  have hE_nn : 0 ≤ E_out := ckksConv2DApproxErrBound_nonneg (2 ^ m) b ℓ B_ksk B_mask H W kernel
    hΔ_m.le hΔ_x.le ((norm_nonneg _).trans (himg hact0 ⟨0, by omega⟩ ⟨0, by omega⟩))
    ((norm_nonneg _).trans
      (hmask_approx ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨show 0 < H by omega, show 0 < W by omega⟩ j))
    ((norm_nonneg _).trans (hvin hact0 j))
  have hErs_nn : 0 ≤ (q' : ℝ) / (q : ℝ) * E_out + B_rs :=
    add_nonneg (mul_nonneg hratio_nn hE_nn) hBrs_nn
  let target := pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0
  have hM : ∀ l : Fin (2 ^ m / 2), ‖target l‖ ≤
      (∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0) * B_x := fun l => by
    rw [show target l = pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 l from rfl,
      slot_eq_finProd hHW l, pack2D_apply]
    exact norm_conv2DZeroPad_le kernel img (himg hact0) _ _
  have hq_p : 0 < q := hq_pos hact0
  have _ : NeZero q := ⟨hq_p.ne'⟩
  have hq'_p : 0 < q' := by
    have hhalf : (0 : ℝ) < (q' : ℝ) / 2 :=
      lt_of_le_of_lt (add_nonneg (mul_nonneg hΔ'_nn ((norm_nonneg _).trans (hM j))) hErs_nn)
        (hdec hact0)
    exact_mod_cast (by linarith : (0 : ℝ) < (q' : ℝ))
  have hΔ'_pos : 0 < Δ' := mul_pos (div_pos (Nat.cast_pos.mpr hq'_p) (Nat.cast_pos.mpr hq_p))
    (mul_pos hΔ_m hΔ_x)
  obtain ⟨v_out, hph_out, herr_out⟩ := slotConv2D_ckks_phase_and_error_le hHW
    (fun _ => hq_p) hq (castPoly (q := q) s_int) rotKeys e_ksk hksk he_ksk mask
    hmask_bd kernel img (fun _ => hΔ_m.le) (fun _ => hΔ_x.le) hmask_approx ct v_in hph hvin himg
  obtain ⟨v', e_rs, hph', hv'_eq, _, he_rs_emb⟩ :=
    rescale_phase_error_le (pow_ne_zero m two_ne_zero) (q' := q') s_int _ v_out hph_out
  have herr' := fun l => norm_rescale_embed_sub_le v_out v' e_rs target hv'_eq herr_out he_rs_emb l
  have hnowrap : ∀ i : Fin (2 ^ m), |(v'.coeffs i : ℝ)| < (q' : ℝ) / 2 := fun i =>
    (abs_coeffs_int_le_of_approx hm hΔ'_nn v' target hM herr' i).trans_lt (hdec hact0)
  exact decrypt_approx_error_le (pow_ne_zero m two_ne_zero) hΔ'_pos _ _ v' target hph'
    hnowrap herr' j

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private def witImgC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4

private def witKernelC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => 1

private def witExpC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 6 | 0, 1 => -2 | 1, 0 => 11 | 1, 1 => 4

private theorem witConv2D_bounds :
    let E_out := ckksConv2DApproxErrBound (2 ^ 3) 1 70 1 200000004 2 2 witKernelC
      (10 ^ 8) (10 ^ 8) 4 4 12
    ((10 ^ 8 : ℝ) * (10 ^ 8 : ℝ)) * (5 * 4) + E_out < ((2 ^ 70 : ℕ) : ℝ) / 2 ∧
    E_out / ((10 ^ 8 : ℝ) * (10 ^ 8 : ℝ)) < 1 / 100 ∧
    (((2 ^ 60 : ℕ) : ℝ) / ((2 ^ 70 : ℕ) : ℝ)) * ((10 ^ 8 : ℝ) * (10 ^ 8 : ℝ)) * (5 * 4) +
      ((((2 ^ 60 : ℕ) : ℝ) / ((2 ^ 70 : ℕ) : ℝ)) * E_out + ((2 ^ 3 : ℕ) : ℝ) * ((1 + 2) / 2)) <
      ((2 ^ 60 : ℕ) : ℝ) / 2 ∧
    ((((2 ^ 60 : ℕ) : ℝ) / ((2 ^ 70 : ℕ) : ℝ)) * E_out + ((2 ^ 3 : ℕ) : ℝ) * ((1 + 2) / 2)) /
      ((((2 ^ 60 : ℕ) : ℝ) / ((2 ^ 70 : ℕ) : ℝ)) * ((10 ^ 8 : ℝ) * (10 ^ 8 : ℝ))) < 1 / 100 := by
  have hK : (∑ dr : Fin 2, ∑ dc : Fin 2,
      if dr.val < 2 ∧ dc.val < 2 then ‖witKernelC dr dc‖ else 0) = 5 := by
    norm_num [Fin.sum_univ_two, witKernelC]
  have hE : ckksConv2DApproxErrBound (2 ^ 3) 1 70 1 200000004 2 2 witKernelC
      (10 ^ 8) (10 ^ 8) 4 4 12 < 5 * 10 ^ 13 := by
    unfold ckksConv2DApproxErrBound
    rw [hK]
    norm_num [slotConv2DActiveCount, slotConv2DNoise]
  norm_num at hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

-- W1: Non-degenerate `m = 3, d = 8, H = 2, W = 2` (`H * W = 4 = 2 ^ 3 / 2`) CKKS `2 × 2`
-- zero-padded 2D convolution with CKKS-encoded masks (`encode (10 ^ 8)`), nonzero input error `1`,
-- nonzero rotation-key error `1`, non-constant secret `![1, 1, 0, ...]`, and rescaling
-- `2 ^ 70 → 2 ^ 60`, proving `< 1 / 100` slotwise error for both unrescaled and rescaled decrypt
-- across all 4 distinct output slots (`[[6, -2], [11, 4]]`).
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let Δ_m : ℝ := 10 ^ 8
    let Δ_x : ℝ := 10 ^ 8
    let q : ℕ := 2 ^ 70
    let q' : ℕ := 2 ^ 60
    let s_int : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0]
    let s : Negacyclic (ZMod q) (2 ^ 3) := castPoly s_int
    let a : Negacyclic (ZMod q) (2 ^ 3) := Negacyclic.ofCoeffs ![3, 5, 7, 11, 2, 1, 4, 6]
    let m_in := encode (m := 3) (by decide) Δ_x (pack2D hHW (fun _ => witImgC) 0)
    let mask := fun dr dc =>
      encode (m := 3) (by decide) Δ_m (conv2DMaskSlots hHW (fun _ => witKernelC) dr dc 0)
    let rotKeys := fun dr dc =>
      kskEncrypt (d := 2 ^ 3) (q := q) (ℓ := 70) 1 s
        (galoisAutomorph (5 ^ (dr.val * 2 + dc.val)) (Odd.pow odd_five) s)
        (fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4, 5, 6, 7, 8]) (fun _ => 1)
    let ctOut := slotConv2D 1 70 2 2 rotKeys mask (encrypt s a m_in 1)
    let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
    (∀ r c, ‖decrypt (pow_ne_zero 3 two_ne_zero) (Δ_m * Δ_x) s ctOut
        (Fin.cast hHW (finProdFinEquiv (r, c))) - witExpC r c‖ < 1 / 100) ∧
    (∀ r c, ‖decrypt (pow_ne_zero 3 two_ne_zero) Δ' (castPoly (q := q') s_int)
        (rescale q q' ctOut) (Fin.cast hHW (finProdFinEquiv (r, c))) - witExpC r c‖ < 1 / 100) := by
  intro hHW Δ_m Δ_x q q' s_int s a m_in mask rotKeys ctOut Δ'
  obtain ⟨hd1, hl1, hd2, hl2⟩ := witConv2D_bounds
  have hK : (∑ dr : Fin 2, ∑ dc : Fin 2,
      if dr.val < 2 ∧ dc.val < 2 then ‖witKernelC dr dc‖ else 0) = 5 := by
    norm_num [Fin.sum_univ_two, witKernelC]
  have himg : ∀ r c, ‖witImgC r c‖ ≤ (4 : ℝ) := fun r c => by
    fin_cases r <;> fin_cases c <;> norm_num [witImgC]
  have hma : ∀ dr dc, dr.val < 2 ∧ dc.val < 2 → ∀ j,
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => witKernelC) dr dc 0 j‖ ≤ (4 : ℝ) :=
    fun dr dc _ j => (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ_m _ j).trans (by norm_num)
  have hmb : ∀ dr dc, dr.val < 2 ∧ dc.val < 2 → dr.val * 2 + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ (200000004 : ℕ) := fun dr dc _ _ l => by
    have hM j : ‖conv2DMaskSlots hHW (fun _ => witKernelC) dr dc 0 j‖ ≤ 2 := by
      rw [slot_eq_finProd hHW j, conv2DMaskSlots_apply]
      split_ifs
      · fin_cases dr <;> fin_cases dc <;> norm_num [witKernelC]
      · norm_num
    exact_mod_cast (abs_coeffs_int_le_of_approx (m := 3) (by decide) (Δ := Δ_m) (M := 2) (E := 4)
      (by norm_num [Δ_m]) (mask dr dc) _ hM (hma dr dc ⟨dr.isLt, dc.isLt⟩) l).trans
      (by norm_num [Δ_m] : Δ_m * 2 + 4 ≤ ((200000004 : ℕ) : ℝ))
  have hvin j : ‖embedInt (pow_ne_zero 3 two_ne_zero) (m_in + 1) j -
      (Δ_x : ℂ) * pack2D hHW (fun _ => witImgC) 0 j‖ ≤ 12 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) Δ_x _ 1 (B := 1)
      (fun i => by exact_mod_cast Negacyclic.abs_one_coeffs_le i) j).trans (by norm_num)
  have hexp r c : conv2DZeroPad (fun _ => witKernelC) (fun _ => witImgC) 0 r c = witExpC r c := by
    fin_cases r <;> fin_cases c <;>
      norm_num [conv2DZeroPad, Fin.sum_univ_two, witKernelC, witImgC, witExpC]
  have hs_sum : ∑ l : Fin (2 ^ 3), |(s_int.coeffs l : ℝ)| = 2 := by
    exact_mod_cast (by decide : ∑ l : Fin (2 ^ 3), |s_int.coeffs l| = 2)
  refine ⟨fun r c => ?_, fun r c => ?_⟩
  · have h := decrypt_slotConv2D_ckks_error_le (m := 3) (q := q) (b := 1) (ℓ := 70)
      (B_ksk := 1) (B_mask := 200000004) (H := 2) (W := 2) (kH := 2) (kW := 2)
      hHW (fun _ => by norm_num [q]) s rotKeys (fun _ _ _ => 1)
      (fun _ _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ _ i => Negacyclic.abs_one_coeffs_le i) mask hmb witKernelC witImgC
      (fun _ => by norm_num [Δ_m]) (fun _ => by norm_num [Δ_x])
      hma (encrypt s a m_in 1) (m_in + 1) (fun _ => phase_encrypt s a m_in 1)
      (fun _ => hvin) (fun _ => himg) (fun _ => by simpa only [hK] using hd1)
      (Fin.cast hHW (finProdFinEquiv (r, c)))
    rw [pack2D_apply, hexp r c] at h
    exact h.trans_lt hl1
  · have h := decrypt_rescale_slotConv2D_ckks_error_le (m := 3) (q := q) (q' := q')
      (b := 1) (ℓ := 70) (B_ksk := 1) (B_mask := 200000004) (H := 2) (W := 2) (kH := 2) (kW := 2)
      hHW (fun _ => by norm_num [q]) (fun _ => by norm_num [q]) s_int rotKeys
      (fun _ _ _ => 1) (fun _ _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ _ i => Negacyclic.abs_one_coeffs_le i) mask hmb witKernelC witImgC
      (by norm_num [Δ_m]) (by norm_num [Δ_x])
      hma (encrypt s a m_in 1) (m_in + 1) (fun _ => phase_encrypt s a m_in 1)
      (fun _ => hvin) (fun _ => himg) (fun _ => by simpa only [hK, hs_sum] using hd2)
      (Fin.cast hHW (finProdFinEquiv (r, c)))
    rw [pack2D_apply, hexp r c] at h
    exact h.trans_lt (by rwa [hs_sum])

-- W2: Sharpness boundary witnesses — `1 × 1` kernel (zero key-switching, universal `rotK1`,
-- exact zero error on integer scalar mask) and `kH = 0, q = 0, q' = 0` empty kernel (universal
-- `rotK0, ct0, s0, mask0, kernel0, img`).
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    ∀ (rotK1 : Fin 1 → Fin 1 → KeySwitchKey (2 ^ 3) 4099 0)
      (rotK0 : Fin 0 → Fin 2 → KeySwitchKey (2 ^ 3) 0 0)
      (ct0 : Ciphertext (2 ^ 3) 0) (s0 : Negacyclic ℤ (2 ^ 3))
      (mask0 : Fin 0 → Fin 2 → Negacyclic ℤ (2 ^ 3))
      (kernel0 : Fin 0 → Fin 2 → ℂ) (img : Fin 2 → Fin 2 → ℂ)
      (s : Negacyclic (ZMod 4099) (2 ^ 3)) (a : Negacyclic (ZMod 4099) (2 ^ 3)),
      let m_in := (3 : ℤ) • (1 : Negacyclic ℤ (2 ^ 3))
      let mask1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 3) := fun _ _ => (2 : ℤ) • 1
      let img1 : Fin 2 → Fin 2 → ℂ := fun _ _ => 3
      let ker1 : Fin 1 → Fin 1 → ℂ := fun _ _ => 2
      (∀ r c, decrypt (pow_ne_zero 3 two_ne_zero) (1 * 1) s
        (slotConv2D 0 0 2 2 rotK1 mask1 (encrypt s a m_in 0))
        (Fin.cast hHW (finProdFinEquiv (r, c))) =
        conv2DZeroPad (fun _ => ker1) (fun _ => img1) 0 r c) ∧
      (∀ r c, decrypt (pow_ne_zero 3 two_ne_zero) (((0 : ℕ) : ℝ) / ((0 : ℕ) : ℝ) * (1 * 1))
        (castPoly (q := 0) s0) (rescale 0 0 (slotConv2D 0 0 2 2 rotK0 mask0 ct0))
        (Fin.cast hHW (finProdFinEquiv (r, c))) =
        conv2DZeroPad (fun _ => kernel0) (fun _ => img) 0 r c) := by
  intro hHW rotK1 rotK0 ct0 s0 mask0 kernel0 img s a m_in mask1 img1 ker1
  refine ⟨fun r c => ?_, fun r c => ?_⟩
  · have h := decrypt_slotConv2D_ckks_error_le (m := 3) (q := 4099) (b := 0) (ℓ := 0)
      (B_ksk := 0) (B_mask := 0) (H := 2) (W := 2) (kH := 1) (kW := 1)
      hHW (fun h => by simp [slotConv2DActiveCount] at h) s rotK1
      (fun _ _ => Fin.elim0) (fun dr dc _ hnz => by omega) (fun dr dc _ hnz => by omega)
      mask1 (fun dr dc _ hnz => by omega) ker1 img1 (Δ_m := 1) (Δ_x := 1) (B_x := 3)
      (E_m := 0) (E_in := 0) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun dr dc _ j => by
        fin_cases dr
        fin_cases dc
        rw [slot_eq_finProd hHW j, conv2DMaskSlots_apply]
        let rc := (finProdFinEquiv (m := 2) (n := 2)).symm j
        have h1 : rc.1.val < 2 := rc.1.isLt
        have h2 : rc.2.val < 2 := rc.2.isLt
        have hm2 : embedInt (pow_ne_zero 3 two_ne_zero) (2 : Negacyclic ℤ (2 ^ 3)) j = 2 := by
          rw [show (2 : Negacyclic ℤ (2 ^ 3)) = ((2 : ℕ) : Negacyclic ℤ (2 ^ 3)) by norm_num,
            map_natCast]
          rfl
        simp [mask1, ker1, rc, h1, h2, hm2])
      (encrypt s a m_in 0) (m_in + 0) (fun _ => phase_encrypt s a m_in 0)
      (fun _ j => by
        have hm3 : embedInt (pow_ne_zero 3 two_ne_zero) (3 : Negacyclic ℤ (2 ^ 3)) j = 3 := by
          rw [show (3 : Negacyclic ℤ (2 ^ 3)) = ((3 : ℕ) : Negacyclic ℤ (2 ^ 3)) by norm_num,
            map_natCast]
          rfl
        simp [m_in, pack2D, img1, hm3])
      (fun _ _ _ => by norm_num [img1])
      (fun _ => by
        norm_num [ckksConv2DApproxErrBound, slotConv2DActiveCount, slotConv2DNoise, ker1])
      (Fin.cast hHW (finProdFinEquiv (r, c)))
    rw [pack2D_apply] at h
    have h0 : ckksConv2DApproxErrBound (2 ^ 3) 0 0 0 0 2 2 ker1 1 1 3 0 0 / (1 * 1) = 0 := by
      norm_num [ckksConv2DApproxErrBound, slotConv2DActiveCount, slotConv2DNoise, ker1]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (h.trans_eq h0))
  · have h := decrypt_rescale_slotConv2D_ckks_error_le (m := 3) (q := 0) (q' := 0)
      (b := 0) (ℓ := 0) (B_ksk := 0) (B_mask := 0) (H := 2) (W := 2) (kH := 0) (kW := 2)
      hHW (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => by simp [slotConv2DActiveCount] at h) s0 rotK0
      (fun dr => dr.elim0) (fun dr => dr.elim0) (fun dr => dr.elim0)
      mask0 (fun dr => dr.elim0) kernel0 img (Δ_m := 1) (Δ_x := 1) (B_x := 0)
      (E_m := 0) (E_in := 0) (by norm_num) (by norm_num)
      (fun dr => dr.elim0) ct0 0 (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (Fin.cast hHW (finProdFinEquiv (r, c)))
    rw [pack2D_apply] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (h.trans_eq (by simp)))

end Cslib.Crypto.RLWE.CKKS
