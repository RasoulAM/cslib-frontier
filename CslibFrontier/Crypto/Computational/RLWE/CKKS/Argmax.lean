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
2. **Homomorphic packed-slot maximum** (`ValidSlotRotKeys`, `ckksSlotMaxStepsErr`, `ckksSlotMax`,
   `ckksSlotMaxErr`): composes a single-`ckksRelu` maximum consuming `1 + 3 * (k + 1)` levels and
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

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds. No asymptotic
  runtime or complexity claim is proved.
* Homomorphic operations (`ckksSlotMax`, `ckksSlotArgmax`, `ckksSlotArgmaxSelect`) are kept
  unexposed (matching `ckksRelu` and `ckksTournamentMax`), while real approximations,
  `ValidSlotRotKeys`, and `*Err` bounds are `@[expose]` so ordinary `module` clients can unfold
  concrete budgets. Single-step `ckksMax` and prefix recursion `ckksSlotMaxSteps` are kept
  `private`.
* `rotMaxApprox_le_windowMax` and `abs_rotMaxApprox_sub_windowMax_le` guard `hx` (and `hk₁`) on
  `s ≠ 0 →`. `ckksSlotMax` specializes to `m - 1` rounds and guards `hrlk` (and `hk₁` on
  decryption) by `1 < m →`, while `hx` is guarded by `1 < m →` in `ckksSlotMax_phase_and_error_le`
  and unguarded in `decrypt_ckksSlotMax_error_le` (needed for `hnowrap` at `m = 1`; at `m ≤ 1`,
  zero rotations run).
* `ckksSlotArgmax_phase_and_error_le` and `ckksSlotArgmaxSelect_phase_and_error_le` take the
  shifted difference bound `|x j + γ / 2 - rotMaxApprox ... j| ≤ 1` directly and guard `hx` by
  `1 < m →`. `decrypt_ckksSlotArgmax_error_le` and `decrypt_ckksSlotArgmaxSelect_error_le` guard
  `hx` by `1 < m →`, deriving `1 ≤ m`, `0 < γ`, `ε_max < γ / 2`, and `1 < m → γ ≤ 1` internally
  (requiring `hγ_one : m = 1 → γ ≤ 2`).
* `ckksSlotArgmaxSelect` takes an arbitrary output level `ℓ` and `m - 1` level-`ℓ` rotation keys
  (`sumKeys`) for `totalSumsCt`, distinct from the `m - 1` max-tree rotation keys (`rotk`).
* The concrete `m = 3` (`4`-slot, 2-rotation-step, `i* = 1`) leveled witness instantiating all
  three decryption theorems lives in `CslibFrontierTests/Crypto/CKKS.lean`
  (`section SlotArgmaxWitnesses`, reusing `Pow2ErrCfg 3`). The inline witness below demonstrates
  tie failure, exact-max unshifted failure, and an undershoot false positive at `m = 3, k = 0`
  when `ε_max > γ / 2`.
* Non-unique argmax tie-breaking, bootstrapping between rounds, minimax sign polynomials, and
  probabilistic noise bounds are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.windowMax`, `Cslib.Crypto.RLWE.CKKS.rotMaxApprox`: exact window maximum
  and iterative approximate rotation-tree maximum (reusing `SlotBatching.rotCol`).
* `Cslib.Crypto.RLWE.CKKS.ValidSlotRotKeys`: exact-level Galois rotation-key validity predicate
  for `s` doubling rounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxStepsErr`, `Cslib.Crypto.RLWE.CKKS.ckksSlotMax`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotMaxErr`: rotation-tree error recurrence and full packed-slot
  maximum with tracked error bound.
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
* `Cslib.Crypto.RLWE.CKKS.ckksSlotMax_phase_and_error_le`,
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

/-- Upper domination: `rotMaxApprox` never overshoots the exact window maximum `windowMax`.
`hx` is guarded on `s ≠ 0 →`. -/
theorem rotMaxApprox_le_windowMax {m : ℕ} (k s : ℕ) {x : Fin (2 ^ m / 2) → ℝ}
    (hx : s ≠ 0 → ∀ j, |x j| ≤ 1 / 2) (j : Fin (2 ^ m / 2)) :
    rotMaxApprox m k s x j ≤ windowMax m s x j := by
  induction s generalizing j with
  | zero => exact le_rfl
  | succ s ih =>
    have hx' := hx s.succ_ne_zero
    have ha := abs_le.mp (abs_rotMaxApprox_le_half k s hx' j)
    have hb := abs_le.mp (abs_rotMaxApprox_le_half k s hx' (SlotBatching.rotCol (2 ^ s) j))
    have hab : |rotMaxApprox m k s x j -
        rotMaxApprox m k s x (SlotBatching.rotCol (2 ^ s) j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact (maxApprox_minApprox_mem_Icc k hab).1.2.trans
      (max_le_max (ih (fun _ => hx') j) (ih (fun _ => hx') (SlotBatching.rotCol (2 ^ s) j)))

/-- Uniform additive error bound for `rotMaxApprox` after `s` doubling rounds on inputs in
`[-1 / 2, 1 / 2]` (no separation gap hypothesis). `hk₁` and `hx` are guarded on `s ≠ 0 →`. -/
theorem abs_rotMaxApprox_sub_windowMax_le {m : ℕ} {k₁ k₂ : ℕ} {δ : ℝ} (s : ℕ)
    (hk₁ : s ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) {x : Fin (2 ^ m / 2) → ℝ}
    (hx : s ≠ 0 → ∀ j, |x j| ≤ 1 / 2) (j : Fin (2 ^ m / 2)) :
    |rotMaxApprox m (k₁ + k₂) s x j - windowMax m s x j| ≤
      (s : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))) := by
  induction s generalizing j with
  | zero => simp [rotMaxApprox, windowMax]
  | succ s ih =>
    have hk := hk₁ s.succ_ne_zero
    have hx' := hx s.succ_ne_zero
    have ha := abs_le.mp (abs_rotMaxApprox_le_half (k₁ + k₂) s hx' j)
    have hb := abs_le.mp (abs_rotMaxApprox_le_half (k₁ + k₂) s hx' (SlotBatching.rotCol (2 ^ s) j))
    have hab : |rotMaxApprox m (k₁ + k₂) s x j -
        rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hstep := abs_maxApprox_sub_max_le (k₂ := k₂) hk hab
    have hmx := (abs_max_sub_max_le_max
      (rotMaxApprox m (k₁ + k₂) s x j)
      (rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j))
      (windowMax m s x j) (windowMax m s x (SlotBatching.rotCol (2 ^ s) j))).trans
      (max_le (ih (fun _ => hk) (fun _ => hx') j)
        (ih (fun _ => hk) (fun _ => hx') (SlotBatching.rotCol (2 ^ s) j)))
    refine (abs_sub_le (rotMaxApprox m (k₁ + k₂) (s + 1) x j)
      (max (rotMaxApprox m (k₁ + k₂) s x j)
        (rotMaxApprox m (k₁ + k₂) s x (SlotBatching.rotCol (2 ^ s) j)))
      (windowMax m (s + 1) x j)).trans ?_
    exact (add_le_add hstep hmx).trans_eq (by
      push_cast
      ring)

/-! ### 2. Homomorphic Packed-Slot Maximum -/

private noncomputable def ckksMax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + (1 + 3 * (k + 1))))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_diff := congrArg P.q (add_assoc ℓ 1 (3 * (k + 1))).symm ▸
    materializeCiphertext (ct_a - ct_b)
  materializeCiphertext (ckksDropLevels P (1 + 3 * (k + 1)) ℓ ct_b + ckksRelu P rlk k ℓ ct_diff)

private theorem ckksMax_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + (1 + 3 * (k + 1)))))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + (1 + 3 * (k + 1)))) v_b)
    (hab : ∀ j, |a j - b j| ≤ 1) (hb : ∀ j, |b j| ≤ 1 / 2)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + (1 + 3 * (k + 1))) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + (1 + 3 * (k + 1))) : ℂ) * (b j : ℂ)‖ ≤ E_b) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksMax P rlk k ℓ ct_a ct_b).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (maxApprox (k + 1) (a j) (b j) : ℂ)‖ ≤
          dropLevelsErr P (1 / 2) (1 + 3 * (k + 1)) ℓ E_b + ckksReluErr P k ℓ (E_a + E_b) := by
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

private noncomputable def ckksSlotMaxSteps {m : ℕ} (P : LeveledParams m)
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

/-- Canonical-embedding error bound tracked along the `t`-round rotation-tree maximum prefix from
input error `E_x`. -/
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
    dropLevelsErr P (1 / 2) step (ℓ + (s - (t + 1)) * step) E_rot +
      ckksReluErr P k (ℓ + (s - (t + 1)) * step) (E_prev + E_rot)

private theorem ckksSlotMaxSteps_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ s t : ℕ) (ht : t ≤ s)
    (rotk : (r : Fin s) → KeySwitchKey (2 ^ m) (P.q (ℓ + (s - r.val) * (1 + 3 * (k + 1))))
      (P.ksLen (ℓ + (s - r.val) * (1 + 3 * (k + 1)))))
    (hm : t ≠ 0 → 1 ≤ m) (hrlk : t ≠ 0 → P.ValidRelinKeys s_key rlk)
    (hrotk : ∀ r : Fin s, r.val < t →
      let lv := ℓ + (s - r.val) * (1 + 3 * (k + 1))
      ∃ e_rot : Fin (P.ksLen lv) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q lv) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q lv) s_key))
          (rotk r) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)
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
      (fun _ => hrlk t.succ_ne_zero) (fun r hr => hrotk r (Nat.lt_succ_of_lt hr))
      (fun _ => hx t.succ_ne_zero)
    let step := 1 + 3 * (k + 1)
    let lv := ℓ + (s - t) * step
    have : NeZero (P.q lv) := ⟨(P.q_pos lv).ne'⟩
    obtain ⟨e_rot, hksk, hbd⟩ := hrotk ⟨t, ht⟩ (Nat.lt_succ_self t)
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
    have hab (j : Fin (2 ^ m / 2)) :
        |rotMaxApprox m (k + 1) t x j -
          rotMaxApprox m (k + 1) t x (SlotBatching.rotCol (2 ^ t) j)| ≤ 1 := by
      have ha' := abs_le.mp (abs_rotMaxApprox_le_half (k + 1) t (hx t.succ_ne_zero) j)
      have hb' := abs_le.mp (abs_rotMaxApprox_le_half (k + 1) t (hx t.succ_ne_zero)
        (SlotBatching.rotCol (2 ^ t) j))
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨v_out, hp_out, he_out⟩ := ckksMax_phase_and_error_le P s_key rlk k
      (ℓ + (s - (t + 1)) * step) (hrlk t.succ_ne_zero) _ _ _ _
      (rotMaxApprox m (k + 1) t x)
      (fun j => rotMaxApprox m (k + 1) t x (SlotBatching.rotCol (2 ^ t) j))
      hpa' hpb' hab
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
    le_rfl rotk (fun h => by omega) (fun h => hrlk (by omega)) (fun r _ => hrotk r) ct_x v_x x hph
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
    (fun hne => hk₁ (by omega)) (fun _ => hx) j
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
within `ckksSlotArgmaxErr P k_max k_ind ℓ E_x`. `hx` is guarded on `1 < m →`. -/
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
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2)
    (hab : ∀ j, |x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j| ≤ 1)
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
    (fun _ => hrlk) hrotk ct_x v_x x hph hx hE
  obtain ⟨v_al, hp_al, he_al⟩ := ckksDropLevels_phase_and_error_le P
    ((m - 1) * (1 + 3 * (k_max + 1))) ℓ_mid (fun _ => hrlk.secret_le) ct_x v_x x
    (fun hk => hx (by
      by_contra h
      have h0 : m - 1 = 0 := by omega
      simp [h0] at hk)) hph hE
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
  exact ckksCompare_phase_and_error_le P s_key rlk k_ind ℓ hrlk _ _ (v_al + v_sc) v_max
    (fun j => x j + γ / 2) (rotMaxApprox m (k_max + 1) (m - 1) x) hph_sh
    (by rwa [materializeCiphertext_eq]) hab he_sh he_max

private theorem argmax_gamma_bounds {m : ℕ} {γ : ℝ} {x : Fin (2 ^ m / 2) → ℝ}
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2) :
    γ ≤ 2 ∧ (1 < m → γ ≤ 1) := by
  by_cases h1 : m = 1
  · exact ⟨hγ_one h1, fun h => by omega⟩
  · have hm : 1 ≤ m := one_le_of_fin_half iStar
    have hm1 : 1 < m := by omega
    have hpow : 2 ^ m / 2 = 2 ^ (m - 1) := by
      rw [show 2 ^ m = 2 * 2 ^ (m - 1) from by rw [← pow_succ']; congr 1; omega,
        Nat.mul_div_cancel_left _ (by decide)]
    have hcard : 1 < Fintype.card (Fin (2 ^ m / 2)) := by
      rw [Fintype.card_fin, hpow]
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 1))
    obtain ⟨j', hne⟩ := Fintype.exists_ne_of_one_lt_card hcard iStar
    have hxb := hx hm1
    have hb : γ ≤ 1 := by
      linarith [hsep j' hne, (abs_le.mp (hxb iStar)).2, (abs_le.mp (hxb j')).1]
    exact ⟨by linarith, fun _ => hb⟩

private theorem argmax_slot_sep {m : ℕ} {k_max1 k_max2 : ℕ} {δ_max γ : ℝ}
    {x : Fin (2 ^ m / 2) → ℝ} (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hδ_ind : 0 < γ / 2 - ((m - 1 : ℕ) : ℝ) *
      ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1))))) :
    (∀ j, |x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j| ≤ 1) ∧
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
    (rotMaxApprox_le_windowMax _ _ (fun hne => hx (by omega)) j).trans_eq
      ((windowMax_eq_sup' x j).trans (hsup j))
  have hlo_dom (j : Fin (2 ^ m / 2)) :
      x iStar - ε_max ≤ rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j := by
    have h := abs_rotMaxApprox_sub_windowMax_le (k₂ := k_max2 + 1) (m - 1)
      (fun hne => hk_max1 (by omega)) (fun hne => hx (by omega)) j
    rw [← add_assoc, windowMax_eq_sup' x j, hsup j, abs_le] at h
    dsimp only [ε_max]
    linarith [h.1]
  have hγ_bd := argmax_gamma_bounds hx iStar hsep hγ_one
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases h1 : m = 1
    · have hε0 : ε_max = 0 := by simp [ε_max, h1]
      have hrm : rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j = x j := by
        simp [h1, rotMaxApprox]
      rw [hrm, abs_le]
      exact ⟨by linarith, by linarith [hγ_bd.1]⟩
    · have hm1 : 1 < m := by
        have := one_le_of_fin_half iStar
        omega
      have hxj := abs_le.mp (hx hm1 j)
      have hrm := abs_le.mp (abs_rotMaxApprox_le_half (k_max1 + k_max2 + 1) (m - 1) (hx hm1) j)
      exact abs_le.mpr ⟨by linarith, by linarith [hlo_dom j, hγ_bd.2 hm1, hle_max j]⟩
  · by_cases hji : j = iStar
    · subst hji
      exact ⟨by rw [abs_of_nonneg (by linarith [hup_dom j])]; linarith [hup_dom j],
        ⟨fun _ => rfl, fun _ => by linarith [hup_dom j]⟩⟩
    · have hneg : x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j ≤
          -(γ / 2 - ε_max) := by linarith [hlo_dom j, hsep j hji]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith,
        ⟨fun hlt => by linarith, fun h => absurd h hji⟩⟩

private theorem argmax_ind_bounds {m : ℕ} {k_max1 k_max2 k_ind1 k_ind2 : ℕ} {δ_max γ : ℝ}
    {x : Fin (2 ^ m / 2) → ℝ} (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (iStar : Fin (2 ^ m / 2))
    (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar) (hγ_one : m = 1 → γ ≤ 2)
    (hk_max1 : 1 < m → 1 / 2 ≤ (11 / 8 : ℝ) ^ k_max1 * δ_max)
    (hk_ind1 : 1 / 2 ≤ (11 / 8 : ℝ) ^ k_ind1 *
      (γ / 2 - ((m - 1 : ℕ) : ℝ) *
        ((1 / 2) * max δ_max ((2 / 3) * (3 / 4) ^ (2 ^ (k_max2 + 1)))))) :
    (∀ j, |x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j| ≤ 1) ∧
      (∀ j, |(1 + cubicSignStep^[k_ind1 + k_ind2 + 1]
          (x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j)) / 2| ≤ 1) ∧
      ∀ j, |(1 + cubicSignStep^[k_ind1 + k_ind2 + 1]
          (x j + γ / 2 - rotMaxApprox m (k_max1 + k_max2 + 1) (m - 1) x j)) / 2 -
          (if j = iStar then 1 else 0)| ≤ (1 / 3) * (3 / 4) ^ (2 ^ (k_ind2 + 1)) := by
  have hδ_pos := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hk_ind1)
    (by positivity : (0 : ℝ) ≤ (11 / 8 : ℝ) ^ k_ind1)
  obtain ⟨hab, hsep_slot⟩ := argmax_slot_sep hx iStar hsep hγ_one hk_max1 hδ_pos
  refine ⟨hab, fun j => abs_le.mpr ?_, fun j => ?_⟩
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
internally; `hx` is guarded on `1 < m →`. -/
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
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (hsep : ∀ j, j ≠ iStar → x j + γ ≤ x iStar)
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
  obtain ⟨hab, hbnd, hterm⟩ := argmax_ind_bounds (k_ind2 := k_ind2) hx iStar hsep hγ_one
    hk_max1 hk_ind1
  obtain ⟨v_out, hp, he⟩ := ckksSlotArgmax_phase_and_error_le P s_key rlk (k_max1 + k_max2)
    (k_ind1 + k_ind2) ℓ γ rotk hrlk hrotk ct_x v_x x hph hx hab hE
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
`ckksSlotArgmaxSelectErr P k_max k_ind ℓ B_v E_x E_v`. `hx` is guarded on `1 < m →`. -/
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
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (hv : ∀ j, |v j| ≤ B_v)
    (hab : ∀ j, |x j + γ / 2 - rotMaxApprox m (k_max + 1) (m - 1) x j| ≤ 1)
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
    rotk hrlk hrotk ct_x v_x x hph_x hx hab hE_x
  have hind (r : Fin (2 ^ m / 2)) : |ind r| ≤ 1 := by
    have hs := abs_le.mp (abs_cubicSignStep_iter_le_one (k_ind + 1) (hab r))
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
(2 ^ (k_ind2 + 1)))`. Derives `1 ≤ m`, `0 < γ`, `ε_max < γ / 2`, and `1 < m → γ ≤ 1` internally;
`hx` is guarded on `1 < m →`. -/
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
    (hx : 1 < m → ∀ j, |x j| ≤ 1 / 2) (hv : ∀ j, |v j| ≤ B_v)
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
  obtain ⟨hab, hind, hterm⟩ := argmax_ind_bounds (k_ind2 := k_ind2) hx iStar hsep hγ_one
    hk_max1 hk_ind1
  have hsel := ckksSlotArgmaxSelect_phase_and_error_le P s_key rlk (k_max1 + k_max2)
    (k_ind1 + k_ind2) ℓ γ rotk sumKeys e_sum hrlk hrotk hsum he_sum ct_x ct_v v_x v_v x v
    hph_x hph_v hx hv hab hE_x hE_v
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

/-! ### 5. Boundary and Necessity Witnesses -/

-- Boundary and necessity witnesses: (a) on an exact tie `![1 / 4, 1 / 4]` at `m = 2`,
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
