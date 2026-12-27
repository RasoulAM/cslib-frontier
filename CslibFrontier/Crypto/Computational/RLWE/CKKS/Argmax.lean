/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSort
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed-Slot Rotation-Tree Maximum, Shifted Argmax, and Top-1 Selection in CKKS

Builds single-ciphertext packed-slot global maximum, shifted one-hot argmax, and homomorphic top-1
value selection in leveled CKKS on top of
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean` (background: [CheonKimKimSong2017],
[LeeLeeLeeKimNo2021]):

1. **Analytic rotation-tree maximum** (`windowMax`, `rotMaxApprox`): iterates `s`
   doubling rounds `y ↦ fun j => maxApprox k (y j) (y (SlotBatching.rotCol (2 ^ r) j))` across
   the `2 ^ m / 2` complex slots. Reusing `maxApprox_minApprox_mem_Icc` and
   `abs_maxApprox_sub_max_le`, proves domain invariance in `[-1 / 2, 1 / 2]`, upper domination
   `rotMaxApprox m k s x j ≤ windowMax m s x j ≤ Finset.univ.sup' _ x`, additive uniform error
   bounded by `s * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)))`, and exact convergence
   `windowMax m (m - 1) x j = Finset.univ.sup' _ x` in every slot for `1 ≤ m`.
2. **Homomorphic packed-slot maximum** (`ckksMax`, `ValidSlotRotKeys`, `ckksSlotMaxSteps`,
   `ckksSlotMax`): defines a single-`ckksRelu` maximum consuming `1 + 3 * (k + 1)` levels and
   iterates `m - 1` doubling rounds rotating by `Nat.powMod 5 (2 ^ r) (2 * 2 ^ m)` via
   `automorphKeySwitch`, using `m - 1` rotation keys total and materializing shared ciphertexts
   via `RLWE.materializeCiphertext`.
3. **Shifted one-hot argmax** (`ckksSlotArgmax`): for a unique winner `i*` separated by margin
   `γ` (`∀ j ≠ i*, x j + γ ≤ x i*`), level-aligns `ct_x`, adds `ckksScalar (γ / 2)`, and feeds
   the shifted difference directly into `ckksCompare` with zero extra rescaling level. Upper
   domination `rotMaxApprox ≤ M` keeps every slot difference in `[-1, 1]` and gives strict
   separation `δ_ind = γ / 2 - ε_max > 0` around zero.
4. **Homomorphic top-1 value selection** (`ckksSlotArgmaxSelect`): multiplies the approximate
   one-hot indicator ciphertext by an encrypted value vector `ct_v` (`mulRescale`, 1 level) and
   sums across all `2 ^ m / 2` slots via `totalSumsCt` so every slot recovers `v i*`.

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real slot vectors
  with `∀ j, |x j| ≤ 1 / 2`. No asymptotic runtime or complexity claim is proved.
* Homomorphic operations (`ckksMax`, `ckksSlotMaxSteps`, `ckksSlotMax`, `ckksSlotArgmax`,
  `ckksSlotArgmaxSelect`) are kept unexposed (matching `ckksRelu` and `ckksTournamentMax`), while
  real approximations, `ValidSlotRotKeys`, and `*Err` bounds are `@[expose]` so ordinary `module`
  clients can unfold concrete budgets.
* `ckksSlotMaxSteps` runs `t` doubling rounds forward (`0 ≤ t ≤ s`) with `s` rotation keys indexed
  at their exact execution levels `ℓ + (s - r.val) * (1 + 3 * (k + 1))`. `ckksSlotMax` specializes
  to `s = t = m - 1` and guards `hrlk` (and `hk₁` on decryption) by `1 < m →`, while `hx` is
  guarded by `1 < m →` in `ckksSlotMax_phase_and_error_le` and unguarded in
  `decrypt_ckksSlotMax_error_le` (needed for `hnowrap` at `m = 1`; at `m ≤ 1`, zero rotations run).
  `ckksSlotArgmax` derives `1 ≤ m` from `i*`, `0 < γ` and `ε_max < γ / 2`
  from `hk_ind1`, and `γ ≤ 1` for `1 < m` from `hsep` (requiring `hγ_one : m = 1 → γ ≤ 2`).
* `ckksSlotArgmaxSelect` takes an arbitrary output level `ℓ` and `m - 1` level-`ℓ` rotation keys
  (`sumKeys`) for `totalSumsCt`, distinct from the `m - 1` max-tree rotation keys (`rotk`).
* Witness W1 instantiates `decrypt_ckksSlotMax_error_le`, `decrypt_ckksSlotArgmax_error_le`
  (strictly `< 1 / 4` per slot), and `decrypt_ckksSlotArgmaxSelect_error_le` on a concrete `m = 3`
  (`4`-slot, 2-rotation-step, `i* = 1`) leveled `private` fixture `argmaxWitParams` defined locally
  in this standalone one-file leaf (since `CslibFrontierTests.Crypto.CKKS` hosts only `m = 1` and
  `m = 2` fixtures). Witness W2 demonstrates tie failure, exact-max unshifted failure, and an
  undershoot false positive at `m = 3, k = 0` when `ε_max > γ / 2`.
* Non-unique argmax tie-breaking, bootstrapping between rounds, minimax sign polynomials, and
  probabilistic noise bounds are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.windowMax`, `Cslib.Crypto.RLWE.CKKS.rotMaxApprox`: exact window maximum
  and iterative approximate rotation-tree maximum (reusing `SlotBatching.rotCol`).
* `Cslib.Crypto.RLWE.CKKS.ValidSlotRotKeys`: exact-level Galois rotation-key validity predicate
  for `s` doubling rounds.
* `Cslib.Crypto.RLWE.CKKS.ckksMax`, `Cslib.Crypto.RLWE.CKKS.ckksMaxErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxSteps`, `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxStepsErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotMax`, `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxErr`: single-ReLU
  maximum, rotation-tree prefix, and full packed-slot maximum with tracked error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmax`, `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmaxErr`: shifted
  homomorphic one-hot argmax and its error bound.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmaxSelect`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmaxSelectErr`: homomorphic top-1 value selection and its
  error bound.

## Main results

* `Cslib.Crypto.RLWE.CKKS.windowMax_le_sup'`, `Cslib.Crypto.RLWE.CKKS.windowMax_eq_sup'`,
  `Cslib.Crypto.RLWE.CKKS.abs_rotMaxApprox_le_half`,
  `Cslib.Crypto.RLWE.CKKS.rotMaxApprox_le_windowMax`,
  `Cslib.Crypto.RLWE.CKKS.abs_rotMaxApprox_sub_windowMax_le`: domain invariance, upper domination,
  uniform error, and exact window convergence.
* `Cslib.Crypto.RLWE.CKKS.ckksMax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxSteps_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotMax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSlotMax_error_le`: phase and decryption error bounds for
  packed-slot maximum.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSlotArgmax_error_le`: phase and one-hot decryption bounds
  for shifted argmax.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotArgmaxSelect_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSlotArgmaxSelect_error_le`: phase and all-slot top-1 value
  decryption bounds.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, pp. 618–647, Springer,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib Cslib.ForMathlib.Polynomial.Chebyshev

/-! ### 1. Analytic Rotation-Tree Maximum -/

/-- Exact maximum over the cyclic window of `2 ^ s` slots starting at `j`. -/
@[expose] def windowMax (m : ℕ) : ℕ → (Fin (2 ^ m / 2) → ℝ) → Fin (2 ^ m / 2) → ℝ
  | 0, x, j => x j
  | s + 1, x, j => max (windowMax m s x j) (windowMax m s x (SlotBatching.rotCol (2 ^ s) j))

/-- Approximate maximum over the cyclic window of `2 ^ s` slots via `s` doubling rounds of
`maxApprox k`. -/
@[expose] noncomputable def rotMaxApprox (m k : ℕ) :
    ℕ → (Fin (2 ^ m / 2) → ℝ) → Fin (2 ^ m / 2) → ℝ
  | 0, x, j => x j
  | s + 1, x, j =>
      let y := rotMaxApprox m k s x
      maxApprox k (y j) (y (SlotBatching.rotCol (2 ^ s) j))

/-- Every prefix window maximum is bounded above by the global slot maximum. -/
theorem windowMax_le_sup' {m : ℕ} (s : ℕ) (x : Fin (2 ^ m / 2) → ℝ) (j : Fin (2 ^ m / 2)) :
    windowMax m s x j ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨j⟩) x := by
  induction s generalizing j with
  | zero => exact Finset.le_sup' x (Finset.mem_univ j)
  | succ s ih => exact max_le (ih j) (ih (SlotBatching.rotCol (2 ^ s) j))

private theorem le_windowMax_of_lt {m : ℕ} (s : ℕ) (x : Fin (2 ^ m / 2) → ℝ)
    (j : Fin (2 ^ m / 2)) {r : ℕ} (hr : r < 2 ^ s) :
    x (SlotBatching.rotCol r j) ≤ windowMax m s x j := by
  induction s generalizing j r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [SlotBatching.rotCol_zero, windowMax, le_rfl]
  | succ s ih =>
    rw [pow_succ'] at hr
    by_cases hlt : r < 2 ^ s
    · exact (ih j hlt).trans (le_max_left _ _)
    · have hsub : r - 2 ^ s < 2 ^ s := by omega
      have hidx : SlotBatching.rotCol (r - 2 ^ s) (SlotBatching.rotCol (2 ^ s) j) =
          SlotBatching.rotCol r j := by
        rw [SlotBatching.rotCol_add, show 2 ^ s + (r - 2 ^ s) = r by omega]
      exact (hidx ▸ ih (SlotBatching.rotCol (2 ^ s) j) hsub).trans (le_max_right _ _)

/-- After `m - 1` doubling rounds (`1 ≤ m`), every slot holds the exact global slot maximum. -/
theorem windowMax_eq_sup' {m : ℕ} (x : Fin (2 ^ m / 2) → ℝ) (j : Fin (2 ^ m / 2)) :
    windowMax m (m - 1) x j = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨j⟩) x := by
  refine le_antisymm (windowMax_le_sup' (m - 1) x j) (Finset.sup'_le _ _ fun i _ => ?_)
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hhalf : 2 ^ (m - 1) = 2 ^ m / 2 := by
    rw [show 2 ^ m = 2 * 2 ^ (m - 1) from by rw [← pow_succ']; congr 1; omega,
      Nat.mul_div_cancel_left _ (by decide)]
  let r := (i.val + 2 ^ m / 2 - j.val) % (2 ^ m / 2)
  have hr : r < 2 ^ (m - 1) := by
    rw [hhalf]
    exact Nat.mod_lt _ (halfDim_pos hm)
  have hidx : SlotBatching.rotCol r j = i := by
    ext
    simp only [SlotBatching.rotCol_val, r, Nat.add_mod_mod]
    have hsum : j.val + (i.val + 2 ^ m / 2 - j.val) = i.val + 2 ^ m / 2 := by
      have := j.isLt
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  exact hidx ▸ le_windowMax_of_lt (m - 1) x j hr

/-- Domain invariance: inputs in `[-1 / 2, 1 / 2]` stay in `[-1 / 2, 1 / 2]` after any number of
`rotMaxApprox` rounds. -/
theorem abs_rotMaxApprox_le_half {m : ℕ} (k s : ℕ) {x : Fin (2 ^ m / 2) → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / 2) (j : Fin (2 ^ m / 2)) :
    |rotMaxApprox m k s x j| ≤ 1 / 2 := by
  induction s generalizing j with
  | zero => exact hx j
  | succ s ih =>
    have ha := abs_le.mp (ih j)
    have hb := abs_le.mp (ih (SlotBatching.rotCol (2 ^ s) j))
    have hab : |rotMaxApprox m k s x j -
        rotMaxApprox m k s x (SlotBatching.rotCol (2 ^ s) j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨⟨h1, h2⟩, _⟩ := maxApprox_minApprox_mem_Icc k hab
    rw [rotMaxApprox, abs_le]
    exact ⟨(le_min ha.1 hb.1).trans h1, h2.trans (max_le ha.2 hb.2)⟩

/-- Upper domination: `rotMaxApprox` never overshoots the exact window maximum `windowMax`. -/
theorem rotMaxApprox_le_windowMax {m : ℕ} (k s : ℕ) {x : Fin (2 ^ m / 2) → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / 2) (j : Fin (2 ^ m / 2)) :
    rotMaxApprox m k s x j ≤ windowMax m s x j := by
  induction s generalizing j with
  | zero => exact le_rfl
  | succ s ih =>
    have ha := abs_le.mp (abs_rotMaxApprox_le_half k s hx j)
    have hb := abs_le.mp (abs_rotMaxApprox_le_half k s hx (SlotBatching.rotCol (2 ^ s) j))
    have hab : |rotMaxApprox m k s x j -
        rotMaxApprox m k s x (SlotBatching.rotCol (2 ^ s) j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact (maxApprox_minApprox_mem_Icc k hab).1.2.trans
      (max_le_max (ih j) (ih (SlotBatching.rotCol (2 ^ s) j)))

/-- Uniform additive error bound for `rotMaxApprox` after `s` doubling rounds on inputs in
`[-1 / 2, 1 / 2]` (no separation gap hypothesis). `hk₁` is guarded on `s ≠ 0 →`. -/
theorem abs_rotMaxApprox_sub_windowMax_le {m : ℕ} {k₁ k₂ : ℕ} {δ : ℝ} (s : ℕ)
    (hk₁ : s ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) {x : Fin (2 ^ m / 2) → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / 2) (j : Fin (2 ^ m / 2)) :
    |rotMaxApprox m (k₁ + k₂) s x j - windowMax m s x j| ≤
      (s : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))) := by
  induction s generalizing j with
  | zero => simp [rotMaxApprox, windowMax]
  | succ s ih =>
    have hk := hk₁ s.succ_ne_zero
    have ha := abs_le.mp (abs_rotMaxApprox_le_half (k₁ + k₂) s hx j)
    have hb := abs_le.mp (abs_rotMaxApprox_le_half (k₁ + k₂) s hx (SlotBatching.rotCol (2 ^ s) j))
    have hab : |rotMaxApprox m (k₁ + k₂) s x j -
        rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hstep := abs_maxApprox_sub_max_le (k₂ := k₂) hk hab
    have hmx := (abs_max_sub_max_le_max
      (rotMaxApprox m (k₁ + k₂) s x j)
      (rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j))
      (windowMax m s x j) (windowMax m s x (SlotBatching.rotCol (2 ^ s) j))).trans
      (max_le (ih (fun _ => hk) j) (ih (fun _ => hk) (SlotBatching.rotCol (2 ^ s) j)))
    refine (abs_sub_le (rotMaxApprox m (k₁ + k₂) (s + 1) x j)
      (max (rotMaxApprox m (k₁ + k₂) s x j)
        (rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j)))
      (windowMax m (s + 1) x j)).trans ?_
    exact (add_le_add hstep hmx).trans_eq (by
      push_cast
      ring)

/-! ### 2. Homomorphic Packed-Slot Maximum -/

/-- Single-`ckksRelu` homomorphic maximum `ckksDropLevels ct_b + ckksRelu (ct_a - ct_b)`,
consuming `1 + 3 * (k + 1)` levels. -/
noncomputable def ckksMax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + (1 + 3 * (k + 1))))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_diff := congrArg P.q (add_assoc ℓ 1 (3 * (k + 1))).symm ▸
    materializeCiphertext (ct_a - ct_b)
  materializeCiphertext (ckksDropLevels P (1 + 3 * (k + 1)) ℓ ct_b + ckksRelu P rlk k ℓ ct_diff)

/-- Canonical-embedding error bound tracked along `ckksMax` from input errors `E_a, E_b`. -/
@[expose] noncomputable def ckksMaxErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ)
    (E_a E_b : ℝ) : ℝ :=
  dropLevelsErr P (1 / 2) (1 + 3 * (k + 1)) ℓ E_b + ckksReluErr P k ℓ (E_a + E_b)

/-- Phase and canonical-embedding error bound for `ckksMax` on inputs in `[-1 / 2, 1 / 2]`. -/
theorem ckksMax_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + (1 + 3 * (k + 1)))))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) v_b)
    (ha : ∀ j, |a j| ≤ 1 / 2) (hb : ∀ j, |b j| ≤ 1 / 2)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + (1 + 3 * (k + 1))) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + (1 + 3 * (k + 1))) : ℂ) * (b j : ℂ)‖ ≤ E_b) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksMax P rlk k ℓ ct_a ct_b).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (maxApprox (k + 1) (a j) (b j) : ℂ)‖ ≤ ckksMaxErr P k ℓ E_a E_b := by
  have hsub : (materializeCiphertext (ct_a - ct_b)).phase
      (castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) (v_a - v_b) := by
    rw [materializeCiphertext_eq, Ciphertext.phase_sub, hph_a, hph_b, map_sub]
  have hEd (j : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) (v_a - v_b) j -
        (P.Δ (ℓ + (1 + 3 * (k + 1))) : ℂ) * ((a j - b j : ℝ) : ℂ)‖ ≤ E_a + E_b := by
    rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hE_a j) (hE_b j))
  obtain ⟨hps, hes⟩ := phase_cast_level P (add_assoc ℓ 1 (3 * (k + 1))).symm hsub hEd
  have hab (j : Fin (2 ^ m / 2)) : |a j - b j| ≤ 1 := by
    have ha' := abs_le.mp (ha j)
    have hb' := abs_le.mp (hb j)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨v_d, hpd, hed⟩ := ckksRelu_phase_and_error_le P s_key rlk k ℓ hrlk _ (v_a - v_b)
    (fun j => a j - b j) hps hab hes
  obtain ⟨vb', hpb', heb'⟩ := ckksDropLevels_phase_and_error_le P (1 + 3 * (k + 1)) ℓ
    (fun _ => hrlk.secret_le) ct_b v_b b (fun _ => hb) hph_b hE_b
  refine ⟨vb' + v_d, ?_, fun j => ?_⟩
  · rw [ckksMax, materializeCiphertext_eq, Ciphertext.phase_add, hpb', hpd, map_add]
  · rw [map_add, Pi.add_apply, maxApprox, Complex.ofReal_add, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (heb' j) (hed j))

/-- Validity of `s` Galois rotation keys (`τ_{5^(2^r)}`) at their exact execution levels
`ℓ + (s - r.val) * (1 + 3 * (k + 1))` for a rotation-tree maximum with output level `ℓ`. -/
@[expose] def ValidSlotRotKeys {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (k ℓ s : ℕ)
    (rotk : (r : Fin s) → KeySwitchKey (2 ^ m) (P.q (ℓ + (s - r.val) * (1 + 3 * (k + 1))))
      (P.ksLen (ℓ + (s - r.val) * (1 + 3 * (k + 1))))) : Prop :=
  ∀ r : Fin s,
    let lv := ℓ + (s - r.val) * (1 + 3 * (k + 1))
    ∃ e_rot : Fin (P.ksLen lv) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q lv) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q lv) s_key))
        (rotk r) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound

/-- First `t` doubling rounds (`0 ≤ t ≤ s`) of the homomorphic packed-slot rotation-tree maximum,
moving from level `ℓ + s * (1 + 3 * (k + 1))` to level `ℓ + (s - t) * (1 + 3 * (k + 1))`. -/
noncomputable def ckksSlotMaxSteps {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ s : ℕ)
    (rotk : (r : Fin s) → KeySwitchKey (2 ^ m) (P.q (ℓ + (s - r.val) * (1 + 3 * (k + 1))))
      (P.ksLen (ℓ + (s - r.val) * (1 + 3 * (k + 1)))))
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + s * (1 + 3 * (k + 1))))) :
    (t : ℕ) → t ≤ s → Ciphertext (2 ^ m) (P.q (ℓ + (s - t) * (1 + 3 * (k + 1))))
  | 0, _ => congrArg P.q (show ℓ + s * (1 + 3 * (k + 1)) =
      ℓ + (s - 0) * (1 + 3 * (k + 1)) by rw [Nat.sub_zero]) ▸ ct_x
  | t + 1, ht =>
    let step := 1 + 3 * (k + 1)
    let lv := ℓ + (s - t) * step
    let ct_prev := materializeCiphertext
      (ckksSlotMaxSteps P rlk k ℓ s rotk ct_x t (Nat.le_of_succ_le ht))
    let ct_rot := materializeCiphertext
      (automorphKeySwitch P.b (P.ksLen lv) (Nat.powMod 5 (2 ^ t) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ t)) (rotk ⟨t, ht⟩) ct_prev)
    let hlv : ℓ + (s - t) * step = (ℓ + (s - (t + 1)) * step) + step := by
      have hsub : s - t = s - (t + 1) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    materializeCiphertext (ckksMax P rlk k (ℓ + (s - (t + 1)) * step)
      (congrArg P.q hlv ▸ ct_prev) (congrArg P.q hlv ▸ ct_rot))

/-- Canonical-embedding error bound tracked along `ckksSlotMaxSteps` from input error `E_x`. -/
@[expose] noncomputable def ckksSlotMaxStepsErr {m : ℕ} (P : LeveledParams m) (k ℓ s : ℕ)
    (E_x : ℝ) : ℕ → ℝ
  | 0 => E_x
  | t + 1 =>
    let step := 1 + 3 * (k + 1)
    let dR : ℝ := (2 ^ m : ℕ)
    let E_prev := ckksSlotMaxStepsErr P k ℓ s E_x t
    let lv := ℓ + (s - t) * step
    let E_rot := E_prev +
      dR * (P.ksLen lv : ℝ) * dR * ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ)
    ckksMaxErr P k (ℓ + (s - (t + 1)) * step) E_prev E_rot

/-- Phase and canonical-embedding error bound for `ckksSlotMaxSteps`: after `t ≤ s` doubling
rounds, the output approximates `rotMaxApprox m (k + 1) t x` within
`ckksSlotMaxStepsErr P k ℓ s E_x t`. `hm`, `hrlk`, and `hx` are guarded on `t ≠ 0 →`. -/
theorem ckksSlotMaxSteps_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ s t : ℕ) (ht : t ≤ s)
    (rotk : (r : Fin s) → KeySwitchKey (2 ^ m) (P.q (ℓ + (s - r.val) * (1 + 3 * (k + 1))))
      (P.ksLen (ℓ + (s - r.val) * (1 + 3 * (k + 1)))))
    (hm : t ≠ 0 → 1 ≤ m) (hrlk : t ≠ 0 → P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key k ℓ s rotk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + s * (1 + 3 * (k + 1)))))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {E_x : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + s * (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + s * (1 + 3 * (k + 1)))) v_x)
    (hx : t ≠ 0 → ∀ j, |x j| ≤ 1 / 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + s * (1 + 3 * (k + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksSlotMaxSteps P rlk k ℓ s rotk ct_x t ht).phase
          (castPoly (q := P.q (ℓ + (s - t) * (1 + 3 * (k + 1)))) s_key) =
        castPoly (q := P.q (ℓ + (s - t) * (1 + 3 * (k + 1)))) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ (ℓ + (s - t) * (1 + 3 * (k + 1))) : ℂ) * (rotMaxApprox m (k + 1) t x j : ℂ)‖ ≤
          ckksSlotMaxStepsErr P k ℓ s E_x t := by
  induction t with
  | zero =>
    obtain ⟨hp0, he0⟩ := phase_cast_level P
      (show ℓ + s * (1 + 3 * (k + 1)) = ℓ + (s - 0) * (1 + 3 * (k + 1)) by rw [Nat.sub_zero])
      hph hE
    exact ⟨v_x, hp0, he0⟩
  | succ t ih =>
    obtain ⟨v_p, hpp, hep⟩ := ih (Nat.le_of_succ_le ht) (fun _ => hm t.succ_ne_zero)
      (fun _ => hrlk t.succ_ne_zero) (fun _ => hx t.succ_ne_zero)
    let step := 1 + 3 * (k + 1)
    let lv := ℓ + (s - t) * step
    have : NeZero (P.q lv) := ⟨(P.q_pos lv).ne'⟩
    obtain ⟨e_rot, hksk, hbd⟩ := hrotk ⟨t, ht⟩
    let g := Nat.powMod 5 (2 ^ t) (2 * 2 ^ m)
    let ct_prev := materializeCiphertext
      (ckksSlotMaxSteps P rlk k ℓ s rotk ct_x t (Nat.le_of_succ_le ht))
    obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le P.b (P.ksLen lv) P.kskBound
      (P.q_le_gadget lv) g (odd_powMod_five m (2 ^ t)) (castPoly s_key) (rotk ⟨t, ht⟩) e_rot hksk
      hbd ct_prev
    let e_ks := polyDecomp P.b (P.ksLen lv)
      (galoisAutomorph g (odd_powMod_five m (2 ^ t)) ct_prev.mask) ⬝ᵥ e_rot
    have hpp' : ct_prev.phase (castPoly (q := P.q lv) s_key) = castPoly (q := P.q lv) v_p := by
      dsimp only [ct_prev, lv, step]
      rwa [materializeCiphertext_eq]
    have hp_rot : (materializeCiphertext (automorphKeySwitch P.b (P.ksLen lv) g
        (odd_powMod_five m (2 ^ t)) (rotk ⟨t, ht⟩) ct_prev)).phase
        (castPoly (q := P.q lv) s_key) =
        castPoly (q := P.q lv) (galoisAutomorph (5 ^ 2 ^ t) (Odd.pow odd_five) v_p - e_ks) := by
      rw [materializeCiphertext_eq, hks_ph, hpp', ← mapPoly_galoisAutomorph,
        galoisAutomorph_powMod_five, ← map_sub]
    have he_rot (j : Fin (2 ^ m / 2)) : ‖embedInt (pow_ne_zero m two_ne_zero)
          (galoisAutomorph (5 ^ 2 ^ t) (Odd.pow odd_five) v_p - e_ks) j -
        (P.Δ lv : ℂ) * (rotMaxApprox m (k + 1) t x (SlotBatching.rotCol (2 ^ t) j) : ℂ)‖ ≤
        ckksSlotMaxStepsErr P k ℓ s E_x t + ((2 ^ m : ℕ) : ℝ) * (P.ksLen lv : ℝ) *
          ((2 ^ m : ℕ) : ℝ) * ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ) := by
      have hact : embedInt (pow_ne_zero m two_ne_zero)
          (galoisAutomorph (5 ^ 2 ^ t) (Odd.pow odd_five) v_p) j =
          embedInt (pow_ne_zero m two_ne_zero) v_p (SlotBatching.rotCol (2 ^ t) j) := by
        simp only [embedInt_apply, mapPoly_galoisAutomorph,
          canonicalEmbed_automorph_five_pow (hm t.succ_ne_zero)]
        exact congrArg _ (Fin.ext (SlotBatching.rotCol_val (2 ^ t) j).symm)
      rw [map_sub, Pi.sub_apply, hact, sub_right_comm]
      exact (norm_sub_le _ _).trans (add_le_add (hep _) (norm_embedInt_ks_le _ _ hks_bd j))
    have hlv : lv = (ℓ + (s - (t + 1)) * step) + step := by
      dsimp only [lv]
      rw [show s - t = s - (t + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨hpa', hea'⟩ := phase_cast_level P hlv hpp' hep
    obtain ⟨hpb', heb'⟩ := phase_cast_level P hlv hp_rot he_rot
    obtain ⟨v_out, hp_out, he_out⟩ := ckksMax_phase_and_error_le P s_key rlk k
      (ℓ + (s - (t + 1)) * step) (hrlk t.succ_ne_zero) _ _ _ _
      (rotMaxApprox m (k + 1) t x)
      (fun j => rotMaxApprox m (k + 1) t x (SlotBatching.rotCol (2 ^ t) j))
      hpa' hpb' (abs_rotMaxApprox_le_half (k + 1) t (hx t.succ_ne_zero))
      (fun j => abs_rotMaxApprox_le_half (k + 1) t (hx t.succ_ne_zero)
        (SlotBatching.rotCol (2 ^ t) j))
      hea' heb'
    exact ⟨v_out, by rwa [ckksSlotMaxSteps, materializeCiphertext_eq], he_out⟩

/-- Full homomorphic packed-slot global maximum using `m - 1` doubling rounds and `m - 1` rotation
keys total, from level `ℓ + (m - 1) * (1 + 3 * (k + 1))` to level `ℓ`. -/
noncomputable def ckksSlotMax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + (m - 1 - r.val) * (1 + 3 * (k + 1))))
        (P.ksLen (ℓ + (m - 1 - r.val) * (1 + 3 * (k + 1)))))
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (m - 1) * (1 + 3 * (k + 1))))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  congrArg P.q (show ℓ + (m - 1 - (m - 1)) * (1 + 3 * (k + 1)) = ℓ by simp) ▸
    ckksSlotMaxSteps P rlk k ℓ (m - 1) rotk ct_x (m - 1) le_rfl

/-- Canonical-embedding error bound tracked along `ckksSlotMax` from input error `E_x`. -/
@[expose] noncomputable def ckksSlotMaxErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ)
    (E_x : ℝ) : ℝ :=
  ckksSlotMaxStepsErr P k ℓ (m - 1) E_x (m - 1)

/-- Phase and canonical-embedding error bound for `ckksSlotMax`: approximates
`rotMaxApprox m (k + 1) (m - 1) x` within `ckksSlotMaxErr P k ℓ E_x`. `hrlk` and `hx` are guarded
on `1 < m →` (at `m ≤ 1`, zero rotations or comparisons run). -/
theorem ckksSlotMax_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + (m - 1 - r.val) * (1 + 3 * (k + 1))))
        (P.ksLen (ℓ + (m - 1 - r.val) * (1 + 3 * (k + 1)))))
    (hrlk : 1 < m → P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key k ℓ (m - 1) rotk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (m - 1) * (1 + 3 * (k + 1)))))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {E_x : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + (m - 1) * (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (m - 1) * (1 + 3 * (k + 1)))) v_x)
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + (m - 1) * (1 + 3 * (k + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksSlotMax P rlk k ℓ rotk ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (rotMaxApprox m (k + 1) (m - 1) x j : ℂ)‖ ≤
          ckksSlotMaxErr P k ℓ E_x := by
  obtain ⟨v_out, hp, he⟩ := ckksSlotMaxSteps_phase_and_error_le P s_key rlk k ℓ (m - 1) (m - 1)
    le_rfl rotk (fun h => by omega) (fun h => hrlk (by omega)) hrotk ct_x v_x x hph
    (fun h => hx (by omega)) hE
  obtain ⟨hp', he'⟩ := phase_cast_level P
    (show ℓ + (m - 1 - (m - 1)) * (1 + 3 * (k + 1)) = ℓ by simp) hp he
  exact ⟨v_out, hp', he'⟩

/-- Decrypted packed-slot global maximum on inputs in `[-1 / 2, 1 / 2]` (no separation gap
hypothesis): every slot approximates `Finset.univ.sup' _ x` within
`ckksSlotMaxErr / P.Δ ℓ + (m - 1) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))))`. -/
theorem decrypt_ckksSlotMax_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + (m - 1 - r.val) * (1 + 3 * (k₁ + k₂ + 1))))
        (P.ksLen (ℓ + (m - 1 - r.val) * (1 + 3 * (k₁ + k₂ + 1)))))
    (hrlk : 1 < m → P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key (k₁ + k₂) ℓ (m - 1) rotk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (m - 1) * (1 + 3 * (k₁ + k₂ + 1)))))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {E_x δ : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + (m - 1) * (1 + 3 * (k₁ + k₂ + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (m - 1) * (1 + 3 * (k₁ + k₂ + 1)))) v_x)
    (hx : ∀ j, |x j| ≤ 1 / 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + (m - 1) * (1 + 3 * (k₁ + k₂ + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x)
    (hnowrap : P.Δ ℓ * (1 / 2) + ckksSlotMaxErr P (k₁ + k₂) ℓ E_x < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSlotMax P rlk (k₁ + k₂) ℓ rotk ct_x) j -
        ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨j⟩) x : ℝ) : ℂ)‖ ≤
      ckksSlotMaxErr P (k₁ + k₂) ℓ E_x / P.Δ ℓ +
        ((m - 1 : ℕ) : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) := by
  have h := ckksSlotMax_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ rotk hrlk hrotk ct_x v_x x
    hph (fun _ => hx) hE
  have hana := abs_rotMaxApprox_sub_windowMax_le (k₂ := k₂ + 1) (m - 1)
    (fun hne => hk₁ (by omega)) hx j
  rw [← add_assoc, windowMax_eq_sup' x j] at hana
  exact decrypt_real_approx_le P h
    (fun j' => abs_rotMaxApprox_le_half (k₁ + k₂ + 1) (m - 1) hx j') hnowrap j
    (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])

/-! ### 3. Shifted One-Hot Homomorphic Argmax -/

/-- Homomorphic shifted one-hot argmax: computes the packed-slot maximum `ct_max`, level-aligns
`ct_x`, adds `ckksScalar (γ / 2)`, and feeds `(ct_aligned + ckksScalar (γ / 2), ct_max)` directly
into `ckksCompare` with zero extra rescaling level. -/
noncomputable def ckksSlotArgmax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max k_ind ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m) (P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1))))
        (P.ksLen ((ℓ + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1)))))
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1))))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ℓ_mid := ℓ + 3 * (k_ind + 1)
  let ct_max := materializeCiphertext (ckksSlotMax P rlk k_max ℓ_mid rotk ct_x)
  let ct_al := ckksDropLevels P ((m - 1) * (1 + 3 * (k_max + 1))) ℓ_mid ct_x
  let ct_shift := materializeCiphertext (ct_al + ckksScalar P ℓ_mid (γ / 2))
  ckksCompare P rlk k_ind ℓ ct_shift ct_max

/-- Canonical-embedding error bound tracked along `ckksSlotArgmax` from input error `E_x`. -/
@[expose] noncomputable def ckksSlotArgmaxErr {m : ℕ} (P : LeveledParams m)
    (k_max k_ind ℓ : ℕ) (E_x : ℝ) : ℝ :=
  let L_max := (m - 1) * (1 + 3 * (k_max + 1))
  let ℓ_mid := ℓ + 3 * (k_ind + 1)
  ckksCompareErr P k_ind ℓ
    ((dropLevelsErr P (1 / 2) L_max ℓ_mid E_x + 1 / 2) + ckksSlotMaxErr P k_max ℓ_mid E_x)

/-- Phase and canonical-embedding error bound for `ckksSlotArgmax`: approximates
`(1 + cubicSignStep^[k_ind + 1] (x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j)) / 2`
within `ckksSlotArgmaxErr P k_max k_ind ℓ E_x`. -/
theorem ckksSlotArgmax_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max k_ind ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m) (P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1))))
        (P.ksLen ((ℓ + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1)))))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key k_max (ℓ + 3 * (k_ind + 1)) (m - 1) rotk)
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1)))))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {E_x : ℝ}
    (hph : ct_x.phase
        (castPoly (q := P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1)))) s_key) =
      castPoly (q := P.q ((ℓ + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1)))) v_x)
    (hx : ∀ j, |x j| ≤ 1 / 2) (hγ0 : 0 ≤ γ)
    (hupper : ∀ j, x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ ((ℓ + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksSlotArgmax P rlk k_max k_ind ℓ γ rotk ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (((1 + cubicSignStep^[k_ind + 1]
          (x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j)) / 2 : ℝ) : ℂ)‖ ≤
          ckksSlotArgmaxErr P k_max k_ind ℓ E_x := by
  let ℓ_mid := ℓ + 3 * (k_ind + 1)
  obtain ⟨v_max, hp_max, he_max⟩ := ckksSlotMax_phase_and_error_le P s_key rlk k_max ℓ_mid rotk
    (fun _ => hrlk) hrotk ct_x v_x x hph (fun _ => hx) hE
  obtain ⟨v_al, hp_al, he_al⟩ := ckksDropLevels_phase_and_error_le P
    ((m - 1) * (1 + 3 * (k_max + 1))) ℓ_mid (fun _ => hrlk.secret_le) ct_x v_x x (fun _ => hx)
    hph hE
  obtain ⟨v_sc, hp_sc, he_sc⟩ := ckksScalar_phase_and_error_le P s_key (γ / 2) (ℓ := ℓ_mid)
  have hph_sh : (materializeCiphertext (ckksDropLevels P ((m - 1) * (1 + 3 * (k_max + 1))) ℓ_mid
      ct_x + ckksScalar P ℓ_mid (γ / 2))).phase (castPoly (q := P.q ℓ_mid) s_key) =
      castPoly (q := P.q ℓ_mid) (v_al + v_sc) := by
    rw [materializeCiphertext_eq, Ciphertext.phase_add, hp_al, hp_sc, map_add]
  have he_sh (j : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) (v_al + v_sc) j -
        (P.Δ ℓ_mid : ℂ) * ((x j + γ / 2 : ℝ) : ℂ)‖ ≤
        dropLevelsErr P (1 / 2) ((m - 1) * (1 + 3 * (k_max + 1))) ℓ_mid E_x + 1 / 2 := by
    rw [map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (he_al j) (he_sc j))
  have hab (j : Fin (2 ^ m / 2)) :
      |(x j + γ / 2) - rotMaxApprox m (k_max + 1) (m - 1) x j| ≤ 1 := by
    have hxj := abs_le.mp (hx j)
    have hrm := abs_le.mp (abs_rotMaxApprox_le_half (k_max + 1) (m - 1) hx j)
    exact abs_le.mpr ⟨by linarith, hupper j⟩
  exact ckksCompare_phase_and_error_le P s_key rlk k_ind ℓ hrlk _ _ (v_al + v_sc) v_max
    (fun j => x j + γ / 2) (rotMaxApprox m (k_max + 1) (m - 1) x) hph_sh
    (by rwa [materializeCiphertext_eq]) hab he_sh he_max

private theorem argmax_gamma_bounds {m : ℕ} {γ : ℝ} {x : Fin (2 ^ m / 2) → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2) :
    γ ≤ 2 ∧ (1 < m → γ ≤ 1) := by
  by_cases h1 : m = 1
  · exact ⟨hγ_one h1, fun h => by omega⟩
  · have hm : 1 ≤ m := one_le_of_fin_half iStar
    have hpow : 2 ^ m / 2 = 2 ^ (m - 1) := by
      rw [show 2 ^ m = 2 * 2 ^ (m - 1) from by rw [← pow_succ']; congr 1; omega,
        Nat.mul_div_cancel_left _ (by decide)]
    have hm2 : 2 ≤ 2 ^ m / 2 :=
      hpow ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m - 1 by omega)
    let j' : Fin (2 ^ m / 2) := ⟨(iStar.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (by omega)⟩
    have hne : j' ≠ iStar := fun heq => by
      have hv : (iStar.val + 1) % (2 ^ m / 2) = iStar.val := congrArg Fin.val heq
      have := iStar.isLt
      by_cases hlt : iStar.val + 1 < 2 ^ m / 2
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · rw [show iStar.val + 1 = 2 ^ m / 2 by omega, Nat.mod_self] at hv
        omega
    have hb : γ ≤ 1 := by linarith [hsep j' hne, (abs_le.mp (hx iStar)).2, (abs_le.mp (hx j')).1]
    exact ⟨by linarith, fun _ => hb⟩

private theorem argmax_slot_sep {m : ℕ} {k_max1 k_max2 : ℕ} {δ_max γ : ℝ}
    {x : Fin (2 ^ m / 2) → ℝ} (hx : ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hδ_ind : 0 < γ / 2 - ((m - 1 : ℕ) : ℝ) *
      ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1))))) :
    0 ≤ γ ∧
      (∀ j, x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j ≤ 1) ∧
      ∀ j, γ / 2 - ((m - 1 : ℕ) : ℝ) *
          ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1)))) ≤
        |x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j| ∧
        (rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j < x j + γ / 2 ↔ j = iStar) := by
  set ε_max : ℝ := ((m - 1 : ℕ) : ℝ) *
    ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1))))
  have hε_nn : 0 ≤ ε_max := by positivity
  have hle_max (j : Fin (2 ^ m / 2)) : x j ≤ x iStar :=
    if h : j = iStar then h ▸ le_rfl else by linarith [hsep j h]
  have hsup (j : Fin (2 ^ m / 2)) :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨j⟩) x = x iStar :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => hle_max i) (Finset.le_sup' x (Finset.mem_univ iStar))
  have hup_dom (j : Fin (2 ^ m / 2)) :
      rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j ≤ x iStar :=
    (rotMaxApprox_le_windowMax _ _ hx j).trans_eq ((windowMax_eq_sup' x j).trans (hsup j))
  have hlo_dom (j : Fin (2 ^ m / 2)) :
      x iStar - ε_max ≤ rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j := by
    have h := abs_rotMaxApprox_sub_windowMax_le (k₂ := k_max2 + 1) (m - 1)
      (fun hne => hk_max1 (by omega)) hx j
    rw [← add_assoc, windowMax_eq_sup' x j, hsup j, abs_le] at h
    dsimp only [ε_max]
    linarith [h.1]
  have hγ_bd := argmax_gamma_bounds hx iStar hsep hγ_one
  refine ⟨by linarith, fun j => ?_, fun j => ?_⟩
  · by_cases h1 : m = 1
    · linarith [show ε_max = 0 by simp [ε_max, h1], hlo_dom j, hγ_bd.1, hle_max j]
    · linarith [hlo_dom j, hγ_bd.2 (by have := one_le_of_fin_half iStar; omega), hle_max j]
  · by_cases hji : j = iStar
    · subst hji
      exact ⟨by rw [abs_of_nonneg (by linarith [hup_dom j])]; linarith [hup_dom j],
        ⟨fun _ => rfl, fun _ => by linarith [hup_dom j]⟩⟩
    · have hneg : x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j ≤
          -(γ / 2 - ε_max) := by linarith [hlo_dom j, hsep j hji]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith,
        ⟨fun hlt => by linarith, fun h => absurd h hji⟩⟩

private theorem argmax_ind_bounds {m : ℕ} {k_max1 k_max2 k_ind1 k_ind2 : ℕ} {δ_max γ : ℝ}
    {x : Fin (2 ^ m / 2) → ℝ} (hx : ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hk_ind1 : 1 / 2 ≤ (11 / 8 : ℝ) ^ k_ind1 *
      (γ / 2 - ((m - 1 : ℕ) : ℝ) *
        ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1)))))) :
    0 ≤ γ ∧
      (∀ j, x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j ≤ 1) ∧
      (∀ j, |(1 + cubicSignStep^[k_ind1 + k_ind2 + 1]
          (x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j)) / 2| ≤ 1) ∧
      ∀ j, |(1 + cubicSignStep^[k_ind1 + k_ind2 + 1]
          (x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j)) / 2 -
          (if j = iStar then 1 else 0)| ≤ (1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1)) := by
  have hδ_pos := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hk_ind1)
    (by positivity : (0 : ℝ) ≤ (11 / 8 : ℝ) ^ k_ind1)
  obtain ⟨hγ0, hupper, hsep_slot⟩ := argmax_slot_sep hx iStar hsep hγ_one hk_max1 hδ_pos
  have hab (j : Fin (2 ^ m / 2)) :
      |(x j + γ / 2) - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp (hx j)).1,
      (abs_le.mp (abs_rotMaxApprox_le_half (k_max1 + k_max2 + 1) (m - 1) hx j)).2], hupper j⟩
  refine ⟨hγ0, hupper, fun j => abs_le.mpr ?_, fun j => ?_⟩
  · have hs := abs_le.mp (abs_cubicSignStep_iter_le_one (k_ind1 + k_ind2 + 1) (hab j))
    exact ⟨by linarith, by linarith⟩
  · have hsig := abs_cubicSignStep_iter_sub_sign_le (k₂ := k_ind2 + 1) hk_ind1 (hsep_slot j).1
      (hab j)
    rw [← add_assoc] at hsig
    by_cases hji : j = iStar
    · rw [ite_eq_left (sub_pos.2 ((hsep_slot j).2.mpr hji))] at hsig
      rw [ite_eq_left hji, abs_le] at *
      exact ⟨by linarith [hsig.1], by linarith [hsig.2]⟩
    · rw [ite_eq_right (fun h => hji ((hsep_slot j).2.mp (sub_pos.1 h)))] at hsig
      rw [ite_eq_right hji, abs_le] at *
      exact ⟨by linarith [hsig.1], by linarith [hsig.2]⟩

/-- Decrypted shifted one-hot argmax: for unique winner `i*` with separation `γ` (`∀ j ≠ i*,
x j + γ ≤ x i*`), every slot `j` decodes within
`ckksSlotArgmaxErr / P.Δ ℓ + (1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1))` of
`if j = i* then 1 else 0`. Derives `1 ≤ m`, `0 < γ`, `ε_max < γ / 2`, and `1 < m → γ ≤ 1`
internally. -/
theorem decrypt_ckksSlotArgmax_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max1 k_max2 k_ind1 k_ind2 ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m)
        (P.q ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1 - r.val) * (1 + 3 * (k_max1 + k_max2 + 1))))
        (P.ksLen ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1 - r.val) * (1 + 3 * (k_max1 + k_max2 + 1)))))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key (k_max1 + k_max2) (ℓ + 3 * (k_ind1 + k_ind2 + 1)) (m - 1)
      rotk)
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) + (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) (iStar : Fin (2 ^ m / 2))
    {E_x δ_max : ℝ}
    (hph : ct_x.phase
        (castPoly (q := P.q ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))) s_key) =
      castPoly (q := P.q ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) +
        (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))) v_x)
    (hx : ∀ j, |x j| ≤ 1 / 2) (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar)
    (hγ_one : m = 1 → γ ≤ 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ ((ℓ + 3 * (k_ind1 + k_ind2 + 1)) + (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1))) : ℂ) *
        (x j : ℂ)‖ ≤ E_x)
    (hnowrap : P.Δ ℓ + ckksSlotArgmaxErr P (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ E_x <
      (P.q ℓ : ℝ) / 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hk_ind1 : 1 / 2 ≤ (11 / 8 : ℝ) ^ k_ind1 *
      (γ / 2 - ((m - 1 : ℕ) : ℝ) *
        ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1))))))
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSlotArgmax P rlk (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ γ rotk ct_x) j -
        ((if j = iStar then 1 else 0 : ℝ) : ℂ)‖ ≤
      ckksSlotArgmaxErr P (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ E_x / P.Δ ℓ +
        (1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1)) := by
  obtain ⟨hγ0, hupper, hbnd, hterm⟩ := argmax_ind_bounds (k_ind2 := k_ind2) hx iStar hsep hγ_one
    hk_max1 hk_ind1
  obtain ⟨v_out, hp, he⟩ := ckksSlotArgmax_phase_and_error_le P s_key rlk (k_max1 + k_max2)
    (k_ind1 + k_ind2) ℓ γ rotk hrlk hrotk ct_x v_x x hph hx hγ0 hupper hE
  exact decrypt_real_approx_le P ⟨v_out, hp, he⟩ hbnd (by rwa [mul_one]) j
    (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hterm j)

/-! ### 4. Homomorphic Top-1 Value Selection -/

/-- Homomorphic top-1 value selection: computes the shifted one-hot argmax `ct_ind`, multiplies
slotwise by `ct_v` via `mulRescale` (1 level), and sums across all `2 ^ m / 2` slots via
`totalSumsCt`. -/
noncomputable def ckksSlotArgmaxSelect {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max k_ind ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m)
        (P.q ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1))))
        (P.ksLen ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1)))))
    (sumKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1)))))
    (ct_v : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_ind := materializeCiphertext (ckksSlotArgmax P rlk k_max k_ind (ℓ + 1) γ rotk ct_x)
  let ct_prod := materializeCiphertext (mulRescale P rlk ℓ ct_ind ct_v)
  materializeCiphertext (totalSumsCt P.b (P.ksLen ℓ) sumKeys ct_prod)

/-- Canonical-embedding error bound tracked along `ckksSlotArgmaxSelect` from value bound `B_v`
and input errors `E_x, E_v`. -/
@[expose] noncomputable def ckksSlotArgmaxSelectErr {m : ℕ} (P : LeveledParams m)
    (k_max k_ind ℓ : ℕ) (B_v E_x E_v : ℝ) : ℝ :=
  ckksTotalSumsErr m (m - 1) P.b (P.ksLen ℓ) P.kskBound
    (mulRescaleErr P ℓ 1 B_v (ckksSlotArgmaxErr P k_max k_ind (ℓ + 1) E_x) E_v)

/-- Phase and canonical-embedding error bound for `ckksSlotArgmaxSelect`: every slot approximates
`∑ r, ((1 + cubicSignStep^[k_ind + 1] (x r + γ / 2 - rotMaxApprox ... r)) / 2) * v r` within
`ckksSlotArgmaxSelectErr P k_max k_ind ℓ B_v E_x E_v`. -/
theorem ckksSlotArgmaxSelect_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max k_ind ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m)
        (P.q ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1))))
        (P.ksLen ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1 - r.val) * (1 + 3 * (k_max + 1)))))
    (sumKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (e_sum : Fin (m - 1) → Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key k_max (ℓ + 1 + 3 * (k_ind + 1)) (m - 1) rotk)
    (hsum : ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q ℓ) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q ℓ) s_key))
        (sumKeys r) (e_sum r))
    (he_sum : ∀ r j i, |(e_sum r j).coeffs i| ≤ P.kskBound)
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1)))))
    (ct_v : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (v_x v_v : Negacyclic ℤ (2 ^ m)) (x v : Fin (2 ^ m / 2) → ℝ) {B_v E_x E_v : ℝ}
    (hph_x : ct_x.phase
        (castPoly (q := P.q ((ℓ + 1 + 3 * (k_ind + 1)) +
          (m - 1) * (1 + 3 * (k_max + 1)))) s_key) =
      castPoly (q := P.q ((ℓ + 1 + 3 * (k_ind + 1)) +
        (m - 1) * (1 + 3 * (k_max + 1)))) v_x)
    (hph_v : ct_v.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v_v)
    (hx : ∀ j, |x j| ≤ 1 / 2) (hv : ∀ j, |v j| ≤ B_v) (hγ0 : 0 ≤ γ)
    (hupper : ∀ j, x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j ≤ 1)
    (hE_x : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ ((ℓ + 1 + 3 * (k_ind + 1)) + (m - 1) * (1 + 3 * (k_max + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x)
    (hE_v : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_v j -
      (P.Δ (ℓ + 1) : ℂ) * (v j : ℂ)‖ ≤ E_v) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksSlotArgmaxSelect P rlk k_max k_ind ℓ γ rotk sumKeys ct_x ct_v).phase
          (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * ((∑ r : Fin (2 ^ m / 2),
          ((1 + cubicSignStep^[k_ind + 1]
            (x r + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x r)) / 2) * v r : ℝ) : ℂ)‖ ≤
          ckksSlotArgmaxSelectErr P k_max k_ind ℓ B_v E_x E_v := by
  let ind (r : Fin (2 ^ m / 2)) : ℝ :=
    (1 + cubicSignStep^[k_ind + 1] (x r + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x r)) / 2
  obtain ⟨v_i, hp_i, he_i⟩ := ckksSlotArgmax_phase_and_error_le P s_key rlk k_max k_ind (ℓ + 1) γ
    rotk hrlk hrotk ct_x v_x x hph_x hx hγ0 hupper hE_x
  have hind (r : Fin (2 ^ m / 2)) : |ind r| ≤ 1 := by
    have hxr := abs_le.mp (hx r)
    have hrm := abs_le.mp (abs_rotMaxApprox_le_half (k_max + 1) (m - 1) hx r)
    have hs := abs_le.mp (abs_cubicSignStep_iter_le_one (k_ind + 1)
      (abs_le.mpr ⟨by linarith, hupper r⟩))
    dsimp only [ind]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨v_p, hp_p, he_p⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
    (materializeCiphertext (ckksSlotArgmax P rlk k_max k_ind (ℓ + 1) γ rotk ct_x)) ct_v v_i v_v
    (fun r => (ind r : ℂ)) (fun r => (v r : ℂ))
    (fun r => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hind r)
    (fun r => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv r)
    (by rwa [materializeCiphertext_eq]) hph_v he_i hE_v
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨v_p, ?_, fun j => Fin.elim0 j⟩
    rw [ckksSlotArgmaxSelect, materializeCiphertext_eq, totalSumsCt_zero, materializeCiphertext_eq]
    exact hp_p
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨v_s, hp_s, he_s⟩ := ckksTotalSums_phase_and_error_le hm P.b (P.ksLen ℓ) P.kskBound
      (fun _ => P.q_pos ℓ) (fun _ => P.q_le_gadget ℓ) (castPoly s_key) sumKeys e_sum hsum he_sum
      (materializeCiphertext (mulRescale P rlk ℓ
        (materializeCiphertext (ckksSlotArgmax P rlk k_max k_ind (ℓ + 1) γ rotk ct_x)) ct_v))
      v_p (fun r => ((ind r * v r : ℝ) : ℂ)) (by rwa [materializeCiphertext_eq])
      (fun r => by simpa only [Complex.ofReal_mul] using he_p r)
    refine ⟨v_s, by rwa [ckksSlotArgmaxSelect, materializeCiphertext_eq], fun j => ?_⟩
    have hsr := sum_rot_eq_sum hm (fun r => ((ind r * v r : ℝ) : ℂ)) j
    dsimp only [ckksSlotArgmaxSelectErr]
    simpa only [hsr, ← Complex.ofReal_sum, ind] using he_s j

/-- Decrypted homomorphic top-1 value selection: under the no-wrap budget, every slot recovers
`v i*` within `ckksSlotArgmaxSelectErr / P.Δ ℓ + (2 ^ m / 2) * B_v * ((1 / 3) * (3 / 4) ^
(2 ^ (k_ind2 + 1)))`. Derives `1 ≤ m`, `0 < γ`, `ε_max < γ / 2`, and `1 < m → γ ≤ 1` internally. -/
theorem decrypt_ckksSlotArgmaxSelect_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k_max1 k_max2 k_ind1 k_ind2 ℓ : ℕ) (γ : ℝ)
    (rotk : (r : Fin (m - 1)) →
      KeySwitchKey (2 ^ m)
        (P.q ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1 - r.val) * (1 + 3 * (k_max1 + k_max2 + 1))))
        (P.ksLen ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1 - r.val) * (1 + 3 * (k_max1 + k_max2 + 1)))))
    (sumKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (e_sum : Fin (m - 1) → Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (hrotk : ValidSlotRotKeys P s_key (k_max1 + k_max2) (ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1))
      (m - 1) rotk)
    (hsum : ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q ℓ) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q ℓ) s_key))
        (sumKeys r) (e_sum r))
    (he_sum : ∀ r j i, |(e_sum r j).coeffs i| ≤ P.kskBound)
    (ct_x : Ciphertext (2 ^ m)
      (P.q ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) + (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))))
    (ct_v : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (v_x v_v : Negacyclic ℤ (2 ^ m)) (x v : Fin (2 ^ m / 2) → ℝ) (iStar : Fin (2 ^ m / 2))
    {B_v E_x E_v δ_max : ℝ}
    (hph_x : ct_x.phase
        (castPoly (q := P.q ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) +
          (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))) s_key) =
      castPoly (q := P.q ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) +
        (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1)))) v_x)
    (hph_v : ct_v.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v_v)
    (hx : ∀ j, |x j| ≤ 1 / 2) (hv : ∀ j, |v j| ≤ B_v)
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2)
    (hE_x : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ ((ℓ + 1 + 3 * (k_ind1 + k_ind2 + 1)) +
        (m - 1) * (1 + 3 * (k_max1 + k_max2 + 1))) : ℂ) * (x j : ℂ)‖ ≤ E_x)
    (hE_v : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_v j -
      (P.Δ (ℓ + 1) : ℂ) * (v j : ℂ)‖ ≤ E_v)
    (hnowrap : P.Δ ℓ * (((2 ^ m / 2 : ℕ) : ℝ) * B_v) +
      ckksSlotArgmaxSelectErr P (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ B_v E_x E_v <
      (P.q ℓ : ℝ) / 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hk_ind1 : 1 / 2 ≤ (11 / 8 : ℝ) ^ k_ind1 *
      (γ / 2 - ((m - 1 : ℕ) : ℝ) *
        ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1))))))
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSlotArgmaxSelect P rlk (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ γ rotk sumKeys
            ct_x ct_v) j - (v iStar : ℂ)‖ ≤
      ckksSlotArgmaxSelectErr P (k_max1 + k_max2) (k_ind1 + k_ind2) ℓ B_v E_x E_v / P.Δ ℓ +
        ((2 ^ m / 2 : ℕ) : ℝ) * B_v * ((1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1))) := by
  obtain ⟨hγ0, hupper, hind, hterm⟩ := argmax_ind_bounds (k_ind2 := k_ind2) hx iStar hsep hγ_one
    hk_max1 hk_ind1
  have hsel := ckksSlotArgmaxSelect_phase_and_error_le P s_key rlk (k_max1 + k_max2)
    (k_ind1 + k_ind2) ℓ γ rotk sumKeys e_sum hrlk hrotk hsum he_sum ct_x ct_v v_x v_v x v
    hph_x hph_v hx hv hγ0 hupper hE_x hE_v
  let ind (r : Fin (2 ^ m / 2)) : ℝ :=
    (1 + cubicSignStep^[k_ind1 + k_ind2 + 1]
      (x r + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x r)) / 2
  have hM : ∀ _j' : Fin (2 ^ m / 2), |∑ r : Fin (2 ^ m / 2), ind r * v r| ≤
      ((2 ^ m / 2 : ℕ) : ℝ) * B_v := fun _ => by
    calc |∑ r : Fin (2 ^ m / 2), ind r * v r|
        ≤ ∑ r : Fin (2 ^ m / 2), |ind r * v r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (2 ^ m / 2), B_v := Finset.sum_le_sum fun r _ => by
          rw [abs_mul]
          nlinarith [hind r, abs_nonneg (ind r), abs_nonneg (v r), hv r]
      _ = ((2 ^ m / 2 : ℕ) : ℝ) * B_v := by simp
  have hana : |∑ r : Fin (2 ^ m / 2), ind r * v r - v iStar| ≤
      ((2 ^ m / 2 : ℕ) : ℝ) * B_v * ((1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1))) := by
    have heq : ∑ r : Fin (2 ^ m / 2), ind r * v r - v iStar =
        ∑ r : Fin (2 ^ m / 2), (ind r - (if r = iStar then 1 else 0)) * v r := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [heq]
    calc |∑ r : Fin (2 ^ m / 2), (ind r - (if r = iStar then 1 else 0)) * v r|
        ≤ ∑ r : Fin (2 ^ m / 2), |(ind r - (if r = iStar then 1 else 0)) * v r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (2 ^ m / 2), B_v * ((1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1))) :=
          Finset.sum_le_sum fun r _ => by
            rw [abs_mul, mul_comm B_v]
            exact mul_le_mul (hterm r) (hv r) (abs_nonneg _) (by positivity)
      _ = ((2 ^ m / 2 : ℕ) : ℝ) * B_v * ((1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact decrypt_real_approx_le P hsel hM hnowrap j
    (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])

/-! ### 5. Witnesses -/

private noncomputable def argmaxWitParams : LeveledParams 3 where
  q k := 2 ^ (180 + 160 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 160
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 180 + 160 * (k + 1) = (180 + 160 * k) + 160 by ring,
      pow_add (2 : ℝ) (180 + 160 * k) 160,
      div_mul_cancel_left₀ (by positivity),
      show ((2 : ℝ) ^ 160) ^ 2 = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 160 by ring,
      inv_mul_cancel_left₀ (by positivity)]
  b := 1
  ksLen k := 180 + 160 * k
  q_le_gadget k := le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
  kskBound := 1
  secretBound := 1
  freshBound := 12

private def argmaxWitKey : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, -1, 1, 0]

private def argmaxWitNoise : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![0, 1, 0, -1, 1, 0, -1, 0]

private def argmaxWitNoise₂ : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![-1, 0, 1, 0, 0, 1, 0, -1]

private noncomputable def argmaxWitMask (k : ℕ) :
    Negacyclic (ZMod (argmaxWitParams.q k)) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![2, 9, 4, 13, 7, 3, 11, 5]

private noncomputable def argmaxWitMask₂ (k : ℕ) :
    Negacyclic (ZMod (argmaxWitParams.q k)) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![5, 1, 8, 3, 12, 6, 2, 9]

private noncomputable def argmaxWitX : Fin (2 ^ 3 / 2) → ℝ := fun j =>
  match j.val with
  | 0 => -(1 / 4)
  | 1 => 3 / 8
  | 2 => 0
  | _ => -(1 / 8)

private noncomputable def argmaxWitV : Fin (2 ^ 3 / 2) → ℝ := fun j =>
  match j.val with
  | 0 => 1 / 8
  | 1 => 1 / 2
  | 2 => -(1 / 4)
  | _ => 0

private theorem wit_rat (ℓ : ℕ) :
    (argmaxWitParams.q ℓ : ℝ) / (argmaxWitParams.q (ℓ + 1) : ℝ) = (2 : ℝ) ^ (-160 : ℤ) := by
  simp only [argmaxWitParams, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 180 + 160 * (ℓ + 1) = (180 + 160 * ℓ) + 160 by ring,
    pow_add (2 : ℝ) (180 + 160 * ℓ) 160, div_mul_cancel_left₀ (by positivity)]
  norm_num

private theorem wit_rn : rescaleNoise argmaxWitParams = 36 := by
  norm_num [rescaleNoise, rescaleNoiseOfBound, argmaxWitParams]

private theorem wit_ks_le {ℓ : ℕ} (hℓ : ℓ ≤ 90) :
    ((2 ^ 3 : ℕ) : ℝ) * (argmaxWitParams.ksLen ℓ : ℝ) * ((2 ^ 3 : ℕ) : ℝ) *
      ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ) ≤ (2 : ℝ) ^ 20 := by
  have hl : (argmaxWitParams.ksLen ℓ : ℝ) ≤ 14800 := by
    exact_mod_cast (by omega : 180 + 160 * ℓ ≤ 14800)
  norm_num [argmaxWitParams] at hl ⊢
  linarith

private theorem wit_drop_le {ℓ : ℕ} {M E B : ℝ} (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hB : B ≤ (2 : ℝ) ^ 155) (hM0 : 0 ≤ M) (hM1 : M ≤ 5 / 4) :
    0 ≤ dropErr argmaxWitParams ℓ M E ∧ dropErr argmaxWitParams ℓ M E ≤ B + 40 := by
  rw [show dropErr argmaxWitParams ℓ M E =
      (1 + (2 : ℝ) ^ (-161 : ℤ)) * E + M / 2 + 36 by
    unfold dropErr
    rw [wit_rat, wit_rn, show argmaxWitParams.Δ (ℓ + 1) = (2 : ℝ) ^ 160 from rfl]
    ring_nf]
  exact ⟨by positivity, by
    linarith [mul_le_mul_of_nonneg_left hEB (by norm_num : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-161 : ℤ)),
      mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-161 : ℤ)),
      show (2 : ℝ) ^ (-161 : ℤ) * (2 : ℝ) ^ 155 ≤ 1 by norm_num]⟩

private theorem wit_dropLevels_le {r ℓ : ℕ} {M E B : ℝ} (hr : r ≤ 60) (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hB : B + 40 * (r : ℝ) ≤ (2 : ℝ) ^ 145) (hM0 : 0 ≤ M) (hM1 : M ≤ 5 / 4) :
    0 ≤ dropLevelsErr argmaxWitParams M r ℓ E ∧
      dropLevelsErr argmaxWitParams M r ℓ E ≤ B + 40 * (r : ℝ) := by
  induction r generalizing E B with
  | zero => exact ⟨hE0, by simpa only [dropLevelsErr, Nat.cast_zero, mul_zero, add_zero]⟩
  | succ r ih =>
    have hstep := wit_drop_le (ℓ := ℓ + r) hE0 hEB (by linarith [Nat.cast_nonneg (α := ℝ) r])
      hM0 hM1
    obtain ⟨hlo, hhi⟩ := ih (by omega) hstep.1 hstep.2 (by linarith [Nat.cast_succ (R := ℝ) r])
    exact ⟨hlo, hhi.trans_eq (by rw [Nat.cast_succ]; ring)⟩

private theorem wit_mul_le {ℓ : ℕ} {M₁ M₂ E₁ E₂ B₁ B₂ : ℝ} (hℓ : ℓ ≤ 89)
    (hE₁0 : 0 ≤ E₁) (hE₁ : E₁ ≤ B₁) (hE₂0 : 0 ≤ E₂) (hE₂ : E₂ ≤ B₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ mulRescaleErr argmaxWitParams ℓ M₁ M₂ E₁ E₂ ∧
      mulRescaleErr argmaxWitParams ℓ M₁ M₂ E₁ E₂ ≤
        M₁ * B₂ + M₂ * B₁ + B₁ * B₂ * (2 : ℝ) ^ (-160 : ℤ) + 37 := by
  have hm : mulRescaleErr argmaxWitParams ℓ M₁ M₂ E₁ E₂ =
      M₁ * E₂ + M₂ * E₁ + E₁ * E₂ * (2 : ℝ) ^ (-160 : ℤ) + (2 : ℝ) ^ (-160 : ℤ) *
        (((2 ^ 3 : ℕ) : ℝ) * (argmaxWitParams.ksLen (ℓ + 1) : ℝ) * ((2 ^ 3 : ℕ) : ℝ) *
          ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ)) + 36 := by
    unfold mulRescaleErr
    rw [wit_rat, wit_rn, show argmaxWitParams.Δ (ℓ + 1) = (2 : ℝ) ^ 160 from rfl]
    ring_nf
  rw [hm]
  have hks := mul_le_mul_of_nonneg_left (wit_ks_le (ℓ := ℓ + 1) (by omega))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-160 : ℤ))
  refine ⟨by simp only [argmaxWitParams]; positivity, ?_⟩
  have h3 : (2 : ℝ) ^ (-160 : ℤ) * (E₁ * E₂) ≤ B₁ * B₂ * (2 : ℝ) ^ (-160 : ℤ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hE₁ hE₂ hE₂0 (hE₁0.trans hE₁)) (by positivity)).trans_eq
      (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hE₂ hM₁, mul_le_mul_of_nonneg_left hE₁ hM₂,
    show (2 : ℝ) ^ (-160 : ℤ) * (2 : ℝ) ^ 20 ≤ 1 by norm_num]

private theorem wit_lc_le {ℓ : ℕ} {E B : ℝ} (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hBhi : B ≤ 6 * (2 : ℝ) ^ 145) (d : Fin (2 ^ 1) → ℝ) {s : ℝ}
    (hs : ∑ i : Fin (2 ^ 1), |d i| ≤ s) :
    0 ≤ linCombErr argmaxWitParams ℓ d 1 E ∧ linCombErr argmaxWitParams ℓ d 1 E ≤ s * B + 40 := by
  have hl : linCombErr argmaxWitParams ℓ d 1 E =
      (∑ i : Fin (2 ^ 1), |d i|) * E + (2 : ℝ) ^ (-160 : ℤ) * E + 37 := by
    unfold linCombErr
    rw [wit_rat, wit_rn, show argmaxWitParams.Δ (ℓ + 1) = (2 : ℝ) ^ 160 from rfl]
    simp only [Nat.reducePow, Fin.sum_univ_two]
    ring_nf
  rw [hl]
  have hsn : 0 ≤ ∑ i : Fin (2 ^ 1), |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  exact ⟨by positivity, by
    nlinarith [mul_le_mul_of_nonneg_left hBhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-160 : ℤ)),
      show (2 : ℝ) ^ (-160 : ℤ) * (6 * (2 : ℝ) ^ 145) ≤ 1 by norm_num]⟩

private theorem wit_cheb_le {ℓ : ℕ} {E B : ℝ} (hℓ : ℓ ≤ 87) (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hBlo : (2 : ℝ) ^ 24 ≤ B) (hBhi : B ≤ (2 : ℝ) ^ 145) (c : Fin (2 ^ (1 + 1)) → ℝ)
    (hcq : ∑ i : Fin (2 ^ 1), |chebQuot (2 ^ 1) c i| ≤ 1 / 4)
    (hcr : ∑ i : Fin (2 ^ 1), |chebRem (2 ^ 1) c i| ≤ 5 / 4) :
    0 ≤ ckksChebBSGSErr argmaxWitParams 1 1 ℓ E c ∧
      ckksChebBSGSErr argmaxWitParams 1 1 ℓ E c ≤ 16 * B := by
  have hB0 : 0 ≤ B := by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity]
  have hmx : 0 ≤ max (1 / 2 : ℝ) E ∧ max (1 / 2 : ℝ) E ≤ B :=
    ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by linarith) hEB⟩
  have hd0 := wit_drop_le (ℓ := ℓ + 2) hmx.1 hmx.2 (hBhi.trans (by norm_num))
    (M := 1) (by norm_num) (by norm_num)
  have hm0 := wit_mul_le (ℓ := ℓ + 2) (by omega) hmx.1 hmx.2 hmx.1 hmx.2
    (M₁ := 1) (M₂ := 1) (by norm_num) (by norm_num)
  have hBsq : B * B * (2 : ℝ) ^ (-160 : ℤ) ≤ B * (2 : ℝ) ^ (-15 : ℤ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBhi hB0) (by positivity)).trans_eq
      (by rw [mul_assoc, show (2 : ℝ) ^ 145 * (2 : ℝ) ^ (-160 : ℤ) = (2 : ℝ) ^ (-15 : ℤ) by
        norm_num])
  have hEb : 0 ≤ babyTableErr argmaxWitParams E 1 (ℓ + 2) ∧
      babyTableErr argmaxWitParams E 1 (ℓ + 2) ≤ 6 * B := by
    simp only [babyTableErr]
    exact ⟨add_nonneg (le_trans (by norm_num) (le_max_left _ _)) (by linarith [hm0.1]),
      by linarith [max_le (by linarith : (1 / 2 : ℝ) ≤ B + 40) hd0.2, hm0.2,
        hBsq.trans (mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ^ (-15 : ℤ) ≤ 1 / 8) hB0)]⟩
  have hEg := wit_drop_le (ℓ := ℓ + 1) hEb.1 hEb.2
    (by linarith [show (6 : ℝ) * 2 ^ 145 ≤ 2 ^ 155 by norm_num]) (M := 1) (by norm_num)
    (by norm_num)
  have hEq := wit_lc_le (ℓ := ℓ + 1) hEb.1 hEb.2 (by linarith) (chebQuot (2 ^ 1) c) hcq
  have hEr := wit_lc_le (ℓ := ℓ + 1) hEb.1 hEb.2 (by linarith) (chebRem (2 ^ 1) c) hcr
  have hM := wit_mul_le (ℓ := ℓ) (by omega) hEg.1 hEg.2 hEq.1 hEq.2 (M₁ := 1)
    (M₂ := ∑ i : Fin (2 ^ 1), |chebQuot (2 ^ 1) c i|) (by norm_num)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hD := wit_drop_le (ℓ := ℓ) hEr.1 hEr.2
    (by linarith [show (5 / 4 : ℝ) * (6 * 2 ^ 145) + 40 ≤ 2 ^ 155 by norm_num])
    (M := ∑ i : Fin (2 ^ 1), |chebRem (2 ^ 1) c i|) (Finset.sum_nonneg fun i _ => abs_nonneg _) hcr
  simp only [ckksChebBSGSErr, bsgsRecErr, giantHeadErr]
  exact ⟨add_nonneg hM.1 hD.1, (add_le_add hM.2 hD.2).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hcq (by linarith : 0 ≤ 6 * B + 40),
      mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ^ (-15 : ℤ) ≤ 1 / 96) hB0,
      (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 24).trans hBlo])⟩

private theorem wit_cmp_le {k ℓ : ℕ} {E B : ℝ} (hℓ : ℓ + 3 * (k + 1) ≤ 90)
    (hE0 : 0 ≤ E) (hEB : E ≤ B) (hBlo : (2 : ℝ) ^ 24 ≤ B)
    (hBhi : (16 : ℝ) ^ k * B ≤ (2 : ℝ) ^ 145) :
    0 ≤ ckksCompareErr argmaxWitParams k ℓ E ∧
      ckksCompareErr argmaxWitParams k ℓ E ≤ (16 : ℝ) ^ (k + 1) * B := by
  have hcs (c : Fin (2 ^ (1 + 1)) → ℝ) (h : c = signStepCoeffs ∨ c = compStepCoeffs) :
      ∑ i : Fin (2 ^ 1), |chebQuot (2 ^ 1) c i| ≤ 1 / 4 ∧
      ∑ i : Fin (2 ^ 1), |chebRem (2 ^ 1) c i| ≤ 5 / 4 := by
    rcases h with rfl | rfl
    all_goals
      simp only [chebQuot, chebRem, signStepCoeffs, compStepCoeffs, Nat.reducePow, Fin.sum_univ_two]
      norm_num
  have hiter (j : ℕ) : ∀ ℓ' {E' B' : ℝ}, ℓ' + 3 * j ≤ 90 → 0 ≤ E' → E' ≤ B' →
      (2 : ℝ) ^ 24 ≤ B' → (16 : ℝ) ^ j * B' ≤ (2 : ℝ) ^ 145 →
      0 ≤ ckksIterSignErr argmaxWitParams j ℓ' E' ∧
        ckksIterSignErr argmaxWitParams j ℓ' E' ≤ (16 : ℝ) ^ j * B' := by
    induction j with
    | zero =>
      exact fun _ _ _ _ h0 h1 _ _ => ⟨h0, by simpa only [ckksIterSignErr, pow_zero, one_mul]⟩
    | succ j ih =>
      intro ℓ' E' B' hl h0 h1 hlo hhi
      have hst := wit_cheb_le (ℓ := ℓ' + 3 * j) (by omega) h0 h1 hlo
        ((le_mul_of_one_le_left (by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity])
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))).trans hhi)
        signStepCoeffs (hcs _ (Or.inl rfl)).1 (hcs _ (Or.inl rfl)).2
      obtain ⟨hlo', hbd'⟩ := ih ℓ' (by omega) hst.1 hst.2 (by linarith)
        ((show (16 : ℝ) ^ j * (16 * B') = (16 : ℝ) ^ (j + 1) * B' by rw [pow_succ]; ring) ▸ hhi)
      exact ⟨hlo', hbd'.trans_eq (by rw [pow_succ]; ring)⟩
  obtain ⟨hi0, hi1⟩ := hiter k (ℓ + 3) (by omega) hE0 hEB hBlo hBhi
  have hc := wit_cheb_le (ℓ := ℓ) (by omega) hi0 hi1
    (hBlo.trans (le_mul_of_one_le_left (by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity])
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))))
    hBhi compStepCoeffs (hcs _ (Or.inr rfl)).1 (hcs _ (Or.inr rfl)).2
  exact ⟨hc.1, hc.2.trans_eq (by rw [pow_succ']; ring)⟩

private theorem wit_max_step_le {ℓ : ℕ} {E B : ℝ} (hℓ : ℓ ≤ 60) (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hBlo : (2 : ℝ) ^ 24 ≤ B) (hBhi : B ≤ (2 : ℝ) ^ 100) :
    let dR : ℝ := (2 ^ 3 : ℕ)
    let E_rot := E + dR * (argmaxWitParams.ksLen (ℓ + 25) : ℝ) * dR *
      ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ)
    0 ≤ ckksMaxErr argmaxWitParams 7 ℓ E E_rot ∧
      ckksMaxErr argmaxWitParams 7 ℓ E E_rot ≤ (2 : ℝ) ^ 36 * B := by
  intro dR E_rot
  have hB0 : 0 ≤ B := by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity]
  have hks := wit_ks_le (ℓ := ℓ + 25) (by omega)
  have hks_nn : 0 ≤ dR * (argmaxWitParams.ksLen (ℓ + 25) : ℝ) * dR *
      ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ) := by
    simp only [dR, argmaxWitParams]
    positivity
  have hdb := wit_dropLevels_le (r := 25) (ℓ := ℓ) (M := 1 / 2) (by decide) (by linarith)
    (by linarith : E_rot ≤ 2 * B) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hda := wit_dropLevels_le (r := 24) (ℓ := ℓ + 1) (M := 1) (by decide) (by linarith)
    (by linarith : E + E_rot ≤ 4 * B) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hcm := wit_cmp_le (k := 7) (ℓ := ℓ + 1) (by omega) (by linarith)
    (by linarith : E + E_rot ≤ 4 * B) (by linarith) (by nlinarith)
  have hrl := wit_mul_le (ℓ := ℓ) (by omega) hda.1 hda.2 hcm.1 hcm.2 (M₁ := 1) (M₂ := 1)
    (by norm_num) (by norm_num)
  have hsq : (4 * B + 40 * (24 : ℝ)) * ((2 : ℝ) ^ 32 * (4 * B)) * (2 : ℝ) ^ (-160 : ℤ) ≤ B := by
    nlinarith [mul_le_mul_of_nonneg_left hBhi hB0,
      show (5 : ℝ) * (2 : ℝ) ^ 32 * 4 * (2 : ℝ) ^ 100 * (2 : ℝ) ^ (-160 : ℤ) ≤ 1 by norm_num]
  exact ⟨add_nonneg hdb.1 hrl.1, by
    rw [show (16 : ℝ) ^ (7 + 1) = (2 : ℝ) ^ 32 by norm_num] at hrl
    push_cast at hdb hda hrl
    dsimp only [ckksMaxErr, ckksReluErr]
    linarith [hdb.2, hda.2, hrl.2]⟩

private theorem wit_w1_bounds :
    ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ≤ (2 : ℝ) ^ 142 ∧
      ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24) ≤ (2 : ℝ) ^ 142 ∧
      ckksSlotArgmaxSelectErr argmaxWitParams 7 9 0 (1 / 2) (2 ^ 24) 12 ≤ (2 : ℝ) ^ 142 := by
  have hs0 := wit_max_step_le (ℓ := 56) (E := (2 : ℝ) ^ 24) (B := (2 : ℝ) ^ 24)
    (by decide) (by positivity) le_rfl le_rfl (by norm_num)
  have hs1 := wit_max_step_le (ℓ := 31) (B := (2 : ℝ) ^ 60)
    (by decide) hs0.1 (hs0.2.trans_eq (by norm_num)) (by norm_num) (by norm_num)
  have hEmax : 0 ≤ ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ∧
      ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ≤ (2 : ℝ) ^ 96 :=
    ⟨hs1.1, hs1.2.trans_eq (by norm_num)⟩
  have hdal := wit_dropLevels_le (r := 50) (ℓ := 31) (M := 1 / 2) (E := (2 : ℝ) ^ 24)
    (B := (2 : ℝ) ^ 24) (by decide) (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hEarg := wit_cmp_le (k := 9) (ℓ := 1) (E := (dropLevelsErr argmaxWitParams (1 / 2) 50 31
      (2 ^ 24) + 1 / 2) + ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24))
    (B := (2 : ℝ) ^ 97) (by decide) (add_nonneg (add_nonneg hdal.1 (by norm_num)) hEmax.1)
    ((add_le_add (add_le_add hdal.2 le_rfl) hEmax.2).trans (by norm_num))
    (by norm_num) (by norm_num)
  have harg_bd : ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24) ≤ (2 : ℝ) ^ 137 :=
    hEarg.2.trans_eq (by norm_num)
  have hsel_m := wit_mul_le (ℓ := 0) (B₁ := (2 : ℝ) ^ 137) (B₂ := 12) (by decide) hEarg.1 harg_bd
    (by norm_num) le_rfl (M₁ := 1) (M₂ := 1 / 2) (by norm_num) (by norm_num)
  have hks0 : ((2 ^ 3 : ℕ) : ℝ) * ((argmaxWitParams.ksLen 0 * 2 ^ 3 *
      (2 ^ argmaxWitParams.b - 1) * argmaxWitParams.kskBound : ℕ) : ℝ) ≤ (2 : ℝ) ^ 20 := by
    norm_num [argmaxWitParams]
  refine ⟨hEmax.2.trans (by norm_num), harg_bd.trans (by norm_num), ?_⟩
  dsimp only [ckksSlotArgmaxSelectErr, ckksTotalSumsErr]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hsel_m.2.trans (by norm_num : _ ≤ (2 : ℝ) ^ 138))
    (by positivity)) (mul_le_mul_of_nonneg_left hks0 (by positivity))).trans (by norm_num)

-- W1: concrete `m = 3` (`4`-slot, 2-rotation-step, unique winner `i* = 1`, `γ = 3 / 8`) witness
-- instantiating `decrypt_ckksSlotMax_error_le`, `decrypt_ckksSlotArgmax_error_le` (`< 1 / 4` per
-- slot), and `decrypt_ckksSlotArgmaxSelect_error_le` (recovering `v 1 = 1 / 2` within `1 / 4`).
private example :
    let rotk : (r : Fin (3 - 1)) →
        KeySwitchKey (2 ^ 3)
          (argmaxWitParams.q
            ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1))))
          (argmaxWitParams.ksLen
            ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1)))) :=
      fun r =>
        let lv := (0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1))
        kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
            (odd_powMod_five 3 (2 ^ r.val)) (castPoly argmaxWitKey))
          (fun _ => argmaxWitMask lv) (fun _ => argmaxWitNoise)
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 3) (argmaxWitParams.q k) (argmaxWitParams.ksLen k) :=
      fun k => kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey) (castPoly argmaxWitKey ^ 2)
        (fun _ => argmaxWitMask k) (fun _ => argmaxWitNoise)
    let sumKeys : Fin (3 - 1) → KeySwitchKey (2 ^ 3) (argmaxWitParams.q 0)
        (argmaxWitParams.ksLen 0) :=
      fun r => kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (castPoly argmaxWitKey))
        (fun _ => argmaxWitMask 0) (fun _ => argmaxWitNoise)
    let ct_x := encrypt (castPoly argmaxWitKey)
      (argmaxWitMask ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1))))
      (encode (m := 3) (by decide)
        (argmaxWitParams.Δ ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1))))
        (fun i => (argmaxWitX i : ℂ))) argmaxWitNoise
    let ct_v := encrypt (castPoly argmaxWitKey) (argmaxWitMask₂ (0 + 1))
      (encode (m := 3) (by decide) (argmaxWitParams.Δ (0 + 1)) (fun i => (argmaxWitV i : ℂ)))
      argmaxWitNoise₂
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ (0 + 1 + 3 * (7 + 2 + 1)))
          (castPoly (q := argmaxWitParams.q (0 + 1 + 3 * (7 + 2 + 1))) argmaxWitKey)
          (ckksSlotMax argmaxWitParams rlk (5 + 2) (0 + 1 + 3 * (7 + 2 + 1)) rotk ct_x) j -
        (3 / 8 : ℂ)‖ < 1 / 4) ∧
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ (0 + 1))
          (castPoly (q := argmaxWitParams.q (0 + 1)) argmaxWitKey)
          (ckksSlotArgmax argmaxWitParams rlk (5 + 2) (7 + 2) (0 + 1) (3 / 8) rotk ct_x) j -
        ((if j = ⟨1, by decide⟩ then 1 else 0 : ℝ) : ℂ)‖ < 1 / 4) ∧
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ 0)
          (castPoly (q := argmaxWitParams.q 0) argmaxWitKey)
          (ckksSlotArgmaxSelect argmaxWitParams rlk (5 + 2) (7 + 2) 0 (3 / 8) rotk sumKeys
            ct_x ct_v) j -
        (1 / 2 : ℂ)‖ < 1 / 4) := by
  intro rotk rlk sumKeys ct_x ct_v
  have hn₁ : ∀ i, |argmaxWitNoise.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hrlk : argmaxWitParams.ValidRelinKeys argmaxWitKey rlk :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => ⟨_, isKSK_kskEncrypt _ _ _ _ _, fun _ => hn₁⟩⟩
  have hrotk : ValidSlotRotKeys argmaxWitParams argmaxWitKey (5 + 2) (0 + 1 + 3 * (7 + 2 + 1))
      (3 - 1) rotk := fun _ => ⟨_, isKSK_kskEncrypt _ _ _ _ _, fun _ => hn₁⟩
  have hEx := fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide)
    (argmaxWitParams.Δ ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1)))) (B := 1)
    (fun i => (argmaxWitX i : ℂ)) argmaxWitNoise (fun i => by exact_mod_cast hn₁ i) j).trans
    (by norm_num : _ ≤ (2 : ℝ) ^ 24)
  have hEv := fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide)
    (argmaxWitParams.Δ (0 + 1)) (B := 1) (fun i => (argmaxWitV i : ℂ)) argmaxWitNoise₂
    (fun i => by fin_cases i <;> norm_num [argmaxWitNoise₂]) j).trans (by norm_num : _ ≤ (12 : ℝ))
  obtain ⟨hEmax_le, harg', hEsel⟩ := wit_w1_bounds
  have hx : ∀ j, |argmaxWitX j| ≤ 1 / 2 := fun j => by fin_cases j <;> norm_num [argmaxWitX]
  have hv : ∀ j, |argmaxWitV j| ≤ 1 / 2 := fun j => by fin_cases j <;> norm_num [argmaxWitV]
  have hsep : ∀ j, j ≠ ⟨1, by decide⟩ → argmaxWitX j + 3 / 8 ≤ argmaxWitX ⟨1, by decide⟩ :=
    fun j hj => by fin_cases j <;> first | exact absurd rfl hj | norm_num [argmaxWitX]
  have hnw {ℓ : ℕ} {E : ℝ} (hE : E ≤ (2 : ℝ) ^ 142) :
      argmaxWitParams.Δ ℓ * 2 + E < (argmaxWitParams.q ℓ : ℝ) / 2 := by
    have hq : (2 : ℝ) ^ 180 ≤ (argmaxWitParams.q ℓ : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 180 ≤ 180 + 160 * ℓ by omega)
    linarith [show argmaxWitParams.Δ ℓ = (2 : ℝ) ^ 160 from rfl,
      show (2 : ℝ) ^ 160 * 2 + (2 : ℝ) ^ 142 < (2 : ℝ) ^ 180 / 2 by norm_num]
  have hdiv {ℓ : ℕ} {E : ℝ} (hE : E ≤ (2 : ℝ) ^ 142) : E / argmaxWitParams.Δ ℓ ≤ 1 / 1000 :=
    (div_le_iff₀ (argmaxWitParams.Δ_pos ℓ)).2 (hE.trans (by norm_num [argmaxWitParams]))
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hnw1 : argmaxWitParams.Δ (0 + 1 + 3 * (7 + 2 + 1)) * (1 / 2) + ckksSlotMaxErr
        argmaxWitParams (5 + 2) (0 + 1 + 3 * (7 + 2 + 1)) (2 ^ 24) <
        (argmaxWitParams.q (0 + 1 + 3 * (7 + 2 + 1)) : ℝ) / 2 := by
      linarith [hnw (ℓ := 0 + 1 + 3 * (7 + 2 + 1)) hEmax_le,
        show argmaxWitParams.Δ (0 + 1 + 3 * (7 + 2 + 1)) = (2 : ℝ) ^ 160 from rfl]
    have hb := decrypt_ckksSlotMax_error_le argmaxWitParams argmaxWitKey rlk 5 2
      (0 + 1 + 3 * (7 + 2 + 1)) rotk (fun _ => hrlk) hrotk ct_x _ argmaxWitX
      (phase_encrypt _ _ _ _) hx hEx hnw1 (δ := 1 / 8) (fun _ => by norm_num) j
    rw [le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [argmaxWitX])
        ((show (3 / 8 : ℝ) = argmaxWitX ⟨1, by decide⟩ from rfl).trans_le
          (Finset.le_sup' argmaxWitX (Finset.mem_univ _))),
      show ((3 / 8 : ℝ) : ℂ) = 3 / 8 by norm_num] at hb
    exact lt_of_le_of_lt (hb.trans (add_le_add (hdiv hEmax_le) le_rfl)) (by norm_num)
  · have hnw2 : argmaxWitParams.Δ (0 + 1) + ckksSlotArgmaxErr argmaxWitParams (5 + 2) (7 + 2)
        (0 + 1) (2 ^ 24) < (argmaxWitParams.q (0 + 1) : ℝ) / 2 := by
      linarith [hnw (ℓ := 0 + 1) harg', show argmaxWitParams.Δ (0 + 1) = (2 : ℝ) ^ 160 from rfl]
    exact lt_of_le_of_lt ((decrypt_ckksSlotArgmax_error_le argmaxWitParams argmaxWitKey rlk 5 2 7 2
      (0 + 1) (3 / 8) rotk hrlk hrotk ct_x _ argmaxWitX ⟨1, by decide⟩ (phase_encrypt _ _ _ _) hx
      hsep (fun h => by omega) hEx hnw2 (δ_max := 1 / 8) (fun _ => by norm_num) (by norm_num)
      j).trans (add_le_add (hdiv harg') le_rfl)) (by norm_num)
  · have hnw3 : argmaxWitParams.Δ 0 * (((2 ^ 3 / 2 : ℕ) : ℝ) * (1 / 2)) +
        ckksSlotArgmaxSelectErr argmaxWitParams (5 + 2) (7 + 2) 0 (1 / 2) (2 ^ 24) 12 <
        (argmaxWitParams.q 0 : ℝ) / 2 := by
      simpa only [show ((2 ^ 3 / 2 : ℕ) : ℝ) * (1 / 2) = 2 by norm_num] using hnw (ℓ := 0) hEsel
    have hb := decrypt_ckksSlotArgmaxSelect_error_le argmaxWitParams argmaxWitKey rlk 5 2 7 2 0
      (3 / 8) rotk sumKeys (fun _ _ => argmaxWitNoise) hrlk hrotk
      (fun _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => hn₁) ct_x ct_v _ _ argmaxWitX argmaxWitV
      ⟨1, by decide⟩ (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) hx hv hsep
      (fun h => by omega) hEx hEv hnw3 (δ_max := 1 / 8) (fun _ => by norm_num) (by norm_num) j
    rw [show argmaxWitV ⟨1, by decide⟩ = 1 / 2 from rfl,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at hb
    exact lt_of_le_of_lt (hb.trans (add_le_add (hdiv hEsel) le_rfl)) (by norm_num)

-- W2: boundary and necessity witnesses: (a) on an exact tie `![1 / 4, 1 / 4]` at `m = 2`,
-- unshifted comparison yields `1 / 2` in every slot for all `k, k_ind`; (b) on a unique winner
-- `![1 / 2, 0]`, unshifted exact-max comparison yields `1 / 2` at the winner; (c) on `m = 3`
-- with unique winner `i* = 0` (`γ = 1 / 8`), `rotMaxApprox 3 0 2` undershoots below
-- `x 1 + γ / 2`, producing a strict positive false activation at non-winner slot `1`.
private example (k k_ind : ℕ) :
    let x_tie : Fin (2 ^ 2 / 2) → ℝ := ![1 / 4, 1 / 4]
    let x_sep : Fin (2 ^ 2 / 2) → ℝ := ![1 / 2, 0]
    let x_under : Fin (2 ^ 3 / 2) → ℝ := ![1 / 2, 3 / 8, -(1 / 2), -(1 / 2)]
    (∀ j, (1 + cubicSignStep^[k_ind] (x_tie j - rotMaxApprox 2 k 1 x_tie j)) / 2 = 1 / 2) ∧
    ((1 + cubicSignStep^[k_ind] (x_sep ⟨0, by decide⟩ - 1 / 2)) / 2 = 1 / 2) ∧
    (0 < x_under ⟨1, by decide⟩ + (1 / 8) / 2 - rotMaxApprox 3 0 2 x_under ⟨1, by decide⟩) := by
  have hzero (n : ℕ) : cubicSignStep^[n] 0 = 0 :=
    Function.iterate_fixed (by norm_num [cubicSignStep]) n
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hrm : rotMaxApprox 2 k 1 ![1 / 4, 1 / 4] j = 1 / 4 := by
      have hj : ![1 / 4, 1 / 4] j = (1 / 4 : ℝ) := by fin_cases j <;> rfl
      have hr : ![1 / 4, 1 / 4] (SlotBatching.rotCol 1 j) = (1 / 4 : ℝ) := by
        generalize SlotBatching.rotCol 1 j = i
        fin_cases i <;> rfl
      simp only [rotMaxApprox, pow_zero, maxApprox, reluApprox, hj, hr, sub_self, zero_mul,
        add_zero]
    have hj : (![1 / 4, 1 / 4] : Fin 2 → ℝ) j = 1 / 4 := by fin_cases j <;> rfl
    rw [hrm, hj, sub_self, hzero]
    norm_num
  · change (1 + cubicSignStep^[k_ind] (1 / 2 - 1 / 2)) / 2 = 1 / 2
    rw [sub_self, hzero]
    norm_num
  · have hrc (r : ℕ) (i : Fin (2 ^ 3 / 2)) :
        SlotBatching.rotCol r i = ⟨(i.val + r) % 4, Nat.mod_lt (i.val + r) (by decide : 0 < 4)⟩ :=
      Fin.ext (SlotBatching.rotCol_val r i)
    simp only [rotMaxApprox, maxApprox, reluApprox, hrc,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMod]
    have h0 : (![1 / 2, 3 / 8, -(1 / 2), -(1 / 2)] : Fin 4 → ℝ) ⟨0, by decide⟩ = 1 / 2 := rfl
    have h1 : (![1 / 2, 3 / 8, -(1 / 2), -(1 / 2)] : Fin 4 → ℝ) ⟨1, by decide⟩ = 3 / 8 := rfl
    have h2 : (![1 / 2, 3 / 8, -(1 / 2), -(1 / 2)] : Fin 4 → ℝ) ⟨2, by decide⟩ = -(1 / 2) := rfl
    have h3 : (![1 / 2, 3 / 8, -(1 / 2), -(1 / 2)] : Fin 4 → ℝ) ⟨3, by decide⟩ = -(1 / 2) := rfl
    norm_num [h0, h1, h2, h3]

end Cslib.Crypto.RLWE.CKKS
