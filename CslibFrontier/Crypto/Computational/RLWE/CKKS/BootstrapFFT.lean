/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal
public import CslibFrontier.Init

import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radix-2 Butterfly Factorization for CKKS `CoeffToSlot` / `SlotToCoeff`

Exact radix-2 Cooley–Tukey / CHKKS18 butterfly factorization of the full-slot (`h = 2 ^ m / 2`,
`1 ≤ m`) CKKS Vandermonde blocks `slotToCoeffMat m false` (`U₀`), `slotToCoeffMat m true` (`U₁`),
and their conjugate transposes `U₀ᴴ`, `U₁ᴴ`, together with computable sparse-diagonal homomorphic
evaluation (`slotToCoeffFFT`, `coeffToSlotHalfFFT`) and exact canonical-embedding error bounds
(background: [CheonHanKimKimSong2018], [CheonKimKimSong2017], [CooleyTukey1965]):

1. **Block relation (`U₁ = iRoot m hm • U₀`):** from `5 ^ j ≡ 1 (mod 4)`, every root satisfies
   `(root (2 ^ m) j) ^ (2 ^ m / 2) = iRoot m hm`, where `iRoot m hm = (root (2 ^ m) 0) ^ (2 ^ m /
   2)` satisfies `iRoot ^ 2 = -1`, `star iRoot = -iRoot`, and `‖iRoot‖ = 1` (yielding
   `slotToCoeffMat m true = iRoot m hm • U₀` and `(slotToCoeffMat m true)ᴴ = (-iRoot m hm) • U₀ᴴ`).
2. **Half-period anti-symmetry of `5 ^ (2 ^ a)`:** lifting
   `5 ^ (2 ^ (t - 2)) ≡ 1 + 2 ^ t (mod 2 ^ (t + 1))` by induction and applying `root_pow_five_pow`
   and `root_pow_d` gives `(root (2 ^ m) (j + step)) ^ (2 ^ s) = -(root (2 ^ m) j) ^ (2 ^ s)` at
   stride `step = 2 ^ (m - 2 - s)`, splitting `U₀` into `m - 1` butterfly stages
   `fftStageMat m s` (`s : Fin (m - 1)`) followed by bit-reversal `Cslib.Radix.bitRev (m - 1)` on
   the coefficient index (reused from `CslibFrontier/Foundations/Data/Nat/Radix/Reversal.lean`).
3. **Exact row and cyclic-diagonal sparsity:** each `fftStageMat m s` and its conjugate transpose
   have at most `2` nonzero entries per row, exact `ℓ₁` row norm `2`, and cyclic-diagonal support
   contained in `fftStageDiags m s = {0, step, (h - step) % h}` of cardinality at most `3`
   (`2` at `s = 0`).
4. **Homomorphic FFT evaluation:** `fftStageEval`, `slotToCoeffFFT`, and `coeffToSlotHalfFFT` are
   computable ciphertext transforms chaining `m - 1` materialized calls to `sparseDiagLinear`
   over `fftStageDiags m s` (at most `3` rotations per stage; no asymptotic runtime claim is
   proved), with explicit recursive error bounds `fftStageErr` driven by
   `sparseDiagLinear_twoScale_phase_and_error_le` (delegating directly to
   `CKKS.sparseDiagLinear_phase_and_error_le`).

## Scope

* Because `root` is unexposed in `CslibFrontier/Crypto/Computational/RLWE/CKKS/Embedding.lean`,
  this 1-file leaf states the `U₁` / `U₀` relation in terms of
  `iRoot m hm := (root (2 ^ m) 0) ^ (2 ^ m / 2)` and proves `iRoot ^ 2 = -1`,
  `star iRoot = -iRoot`, and `‖iRoot‖ = 1` from the exported `root_pow_d`, `star_root_eq_pow`, and
  `norm_root` theorems. Under the unexposed definition of `root`, `iRoot m hm` equals `Complex.I`.
* Deterministic algebraic matrix factorizations, exact `Finset.card` sparsity bounds, and
  canonical-embedding approximation error bounds without rescaling between butterfly stages
  (output scale after `m - 1` stages is `Δ_in * Δ_d ^ (m - 1)`).
* Bit-reversal (`Cslib.Radix.bitRev (m - 1)`) acts on the coefficient index `k` of `halfCoeffs`
  and `slotToCoeffMat` (`0` homomorphic rotations when input/output plaintexts are encoded in
  bit-reversed order).
* `slotToCoeffFFT_phase_and_error_le` assumes `2 ≤ m` (so stage `0` exists to carry the
  `iRoot m hm` factor for `U₁`), and `coeffToSlotHalfFFT_phase_and_error_le` assumes
  `hi = true → 2 ≤ m` (so stage `m - 2` exists to carry `-iRoot m hm` when `hi = true`).
  All three homomorphic FFT theorems require rotation keys only on the active offsets
  `k ∈ fftStageDiags m st`, drop derivable `0 ≤` norm/error premises, and guard empty-stage
  scale/input bounds (`stages ≠ [] →` or `1 < m →`).
* Post-stage rescaling, BSGS hoisting, polynomial `EvalMod`, probabilistic noise sampling, and
  security or runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.iRoot`: `(root (2 ^ m) 0) ^ (2 ^ m / 2)` (equals `Complex.I` under the
  unexposed definition of `root`).
* `Cslib.Crypto.RLWE.CKKS.stageMatGen`, `Cslib.Crypto.RLWE.CKKS.fftGenFold`: generic radix-2
  butterfly stage matrix and ordered product of size `2 ^ r` over arbitrary `ζ : Fin (2 ^ r) → ℂ`.
* `Cslib.Crypto.RLWE.CKKS.fftStageMat`: the `s`-th radix-2 butterfly matrix of size `h × h`.
* `Cslib.Crypto.RLWE.CKKS.fftStageDiags`: cyclic-diagonal offset set `{0, step, (h - step) % h}`.
* `Cslib.Crypto.RLWE.CKKS.fftStageProd`, `Cslib.Crypto.RLWE.CKKS.fftStageConjProd`: ordered
  products of the `m - 1` forward and conjugate-transpose butterfly stages.
* `Cslib.Crypto.RLWE.CKKS.fftStageEval`: computable fold of `sparseDiagLinear` over butterfly
  stages.
* `Cslib.Crypto.RLWE.CKKS.fftStageErr`: recursive canonical-embedding error bound across stages.
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFT`, `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFT`:
  computable homomorphic `SlotToCoeff` and one-half `CoeffToSlot` FFT transforms.

## Main results

* `Cslib.Crypto.RLWE.CKKS.iRoot_sq`, `Cslib.Crypto.RLWE.CKKS.star_iRoot`,
  `Cslib.Crypto.RLWE.CKKS.norm_iRoot`, `Cslib.Crypto.RLWE.CKKS.root_pow_halfDim_eq_iRoot`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffMat_true_eq_iRoot_smul`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffMat_true_conjTranspose`: algebraic properties of `iRoot` and
  exact relation between `U₁` and `U₀`.
* `Cslib.Crypto.RLWE.CKKS.root_pow_two_pow_add_half`: half-period sign flip of
  `(root (2 ^ m) j) ^ (2 ^ s)`.
* `Cslib.Crypto.RLWE.CKKS.fftStageDiags_card_le_three`,
  `Cslib.Crypto.RLWE.CKKS.fftStageMat_eq_zero_of_notMem_diags`,
  `Cslib.Crypto.RLWE.CKKS.fftStageMat_conjTranspose_eq_zero_of_notMem_diags`,
  `Cslib.Crypto.RLWE.CKKS.fftStageMat_row_support_card_le_two`,
  `Cslib.Crypto.RLWE.CKKS.fftStageMat_row_l1_eq_two`,
  `Cslib.Crypto.RLWE.CKKS.fftStageMat_conjTranspose_row_l1_eq_two`: exact sparsity and `ℓ₁`
  row-norm theorems.
* `Cslib.Crypto.RLWE.CKKS.stageMatGen_succ_eq_fromBlocks`,
  `Cslib.Crypto.RLWE.CKKS.stageMatGen_zero_mul_apply`,
  `Cslib.Crypto.RLWE.CKKS.fftGenFold_succ`, `Cslib.Crypto.RLWE.CKKS.vanderMat_eq_fftGenFold`:
  generic Cooley–Tukey radix-2 stage decomposition, butterfly step action, splitting recurrence,
  and Vandermonde factorization over any half-period anti-symmetric `ζ : Fin (2 ^ r) → ℂ`.
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffMat_false_eq_fftStageProd`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffMat_false_conjTranspose_eq_fftStageConjProd`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlot_canonicalEmbedReal_fft`: exact butterfly factorizations and
  `CoeffToSlot` inversion in bit-reversed order.
* `Cslib.Crypto.RLWE.CKKS.sparseDiagLinear_twoScale_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.fftStageEval_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFT_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFT_phase_and_error_le`: homomorphic phase and
  canonical-embedding approximation error bounds.

## References

Background references only:

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360–384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965], Mathematics of Computation 19(90), 1965, pp. 297–301.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE

/-! ### 1. Relation between `U₁` and `U₀` and Half-Period Root Anti-Symmetry -/

private theorem five_pow_mod_four (j : ℕ) : 5 ^ j % 4 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- The imaginary unit realized as `(root (2 ^ m) 0) ^ (2 ^ m / 2)` (equals `Complex.I` under the
unexposed definition of `root` in `CslibFrontier/Crypto/Computational/RLWE/CKKS/Embedding.lean`). -/
@[expose] noncomputable def iRoot (m : ℕ) (hm : 1 ≤ m) : ℂ :=
  (root (2 ^ m) ⟨0, halfDim_pos hm⟩) ^ (2 ^ m / 2)

/-- `iRoot m hm` squares to `-1`. -/
theorem iRoot_sq {m : ℕ} (hm : 1 ≤ m) : iRoot m hm ^ 2 = -1 := by
  rw [iRoot, ← pow_mul, mul_comm, Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))]
  exact root_pow_d (pow_ne_zero m two_ne_zero) _

/-- `iRoot m hm` is purely imaginary: `star (iRoot m hm) = -iRoot m hm`. -/
theorem star_iRoot {m : ℕ} (hm : 1 ≤ m) : star (iRoot m hm) = -iRoot m hm := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have h2 : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hmul : (2 * 2 ^ m - 1) * (2 ^ m / 2) = 2 ^ m * (2 ^ m - 1) + 2 ^ m / 2 := by
    have hsub : 2 * 2 ^ m - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ two_pos
      omega
    rw [hsub, add_mul, one_mul, mul_assoc, mul_comm (2 ^ m - 1), ← mul_assoc, h2]
  have hodd : Odd (2 ^ m - 1) :=
    ⟨2 ^ (m - 1) - 1, by
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ two_pos
      have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
      omega⟩
  rw [iRoot, star_pow, star_root_eq_pow hd, ← pow_mul, hmul, pow_add, pow_mul, root_pow_d hd,
    hodd.neg_one_pow, neg_one_mul]

/-- `iRoot m hm` lies on the unit circle. -/
@[simp] theorem norm_iRoot {m : ℕ} (hm : 1 ≤ m) : ‖iRoot m hm‖ = 1 := by
  simp [iRoot, norm_root]

/-- For `1 ≤ m`, every CKKS root satisfies `(root (2 ^ m) j) ^ (2 ^ m / 2) = iRoot m hm`, since
`5 ^ j ≡ 1 (mod 4)`. -/
theorem root_pow_halfDim_eq_iRoot {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 ^ m / 2)) :
    (root (2 ^ m) j) ^ (2 ^ m / 2) = iRoot m hm := by
  have hj : root (2 ^ m) j = (root (2 ^ m) ⟨0, halfDim_pos hm⟩) ^ (5 ^ j.val) := by
    have h := root_pow_five_pow hm j.val ⟨0, halfDim_pos hm⟩
    rw [show ⟨(0 + j.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ = j from
      Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])] at h
    exact h.symm
  rw [hj, ← pow_mul, mul_comm, pow_mul,
    show (root (2 ^ m) ⟨0, halfDim_pos hm⟩) ^ (2 ^ m / 2) = iRoot m hm from rfl]
  have h5 : 5 ^ j.val = 4 * (5 ^ j.val / 4) + 1 := by
    have := Nat.div_add_mod (5 ^ j.val) 4
    rw [five_pow_mod_four] at this
    exact this.symm
  have h4 : iRoot m hm ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, iRoot_sq hm]
    norm_num
  rw [h5, pow_add, pow_mul, h4, one_pow, one_mul, pow_one]

/-- The upper Vandermonde block `U₁` equals `iRoot m hm • U₀` for every `1 ≤ m`. -/
theorem slotToCoeffMat_true_eq_iRoot_smul {m : ℕ} (hm : 1 ≤ m) :
    slotToCoeffMat m true = iRoot m hm • slotToCoeffMat m false := by
  ext j k
  simp [slotToCoeffMat, pow_add, root_pow_halfDim_eq_iRoot hm]

/-- The conjugate transpose `U₁ᴴ` equals `(-iRoot m hm) • U₀ᴴ` for every `1 ≤ m`. -/
theorem slotToCoeffMat_true_conjTranspose {m : ℕ} (hm : 1 ≤ m) :
    (slotToCoeffMat m true).conjTranspose =
      (-iRoot m hm) • (slotToCoeffMat m false).conjTranspose := by
  rw [slotToCoeffMat_true_eq_iRoot_smul hm, Matrix.conjTranspose_smul, star_iRoot hm]

/-- Half-period sign flip for squared CKKS roots: whenever `s + 2 ≤ m`, shifting the slot index by
`step = 2 ^ (m - 2 - s)` negates `(root (2 ^ m) j) ^ (2 ^ s)`. -/
theorem root_pow_two_pow_add_half {m s : ℕ} (hs : s + 2 ≤ m) (j : Fin (2 ^ m / 2))
    (hj : j.val + 2 ^ (m - 2 - s) < 2 ^ m / 2) :
    (root (2 ^ m) ⟨j.val + 2 ^ (m - 2 - s), hj⟩) ^ (2 ^ s) = -(root (2 ^ m) j) ^ (2 ^ s) := by
  have hm : 1 ≤ m := by omega
  set t := m - s
  have hstep_eq : root (2 ^ m) ⟨j.val + 2 ^ (m - 2 - s), hj⟩ =
      (root (2 ^ m) j) ^ (5 ^ (2 ^ (m - 2 - s))) := by
    have h := root_pow_five_pow hm (2 ^ (m - 2 - s)) j
    rw [show ⟨(j.val + 2 ^ (m - 2 - s)) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ =
        ⟨j.val + 2 ^ (m - 2 - s), hj⟩ from Fin.ext (Nat.mod_eq_of_lt hj)] at h
    exact h.symm
  rw [hstep_eq, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := 4) (v := 2)
    Nat.prime_two (by decide) (by decide) 1 (m - 2 - s)
  have h5 : 5 ^ (2 ^ (m - 2 - s)) = 2 ^ (t + 1) * y + 2 ^ t + 1 := by
    have hy' : 5 ^ 2 ^ (m - 2 - s) = 1 + 2 ^ (m - 2 - s) * 4 * (1 + 2 * y) := by
      simpa only [Nat.cast_id, show 1 + 4 * 1 = 5 from rfl] using hy
    rw [hy', show 2 ^ (m - 2 - s) * 4 = 2 ^ t by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show m - 2 - s + 2 = t by omega], pow_succ]
    ring
  have hz_neg : ((root (2 ^ m) j) ^ (2 ^ s)) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, ← pow_add, show s + t = m by omega]
    exact root_pow_d (pow_ne_zero m two_ne_zero) j
  have hz_one : ((root (2 ^ m) j) ^ (2 ^ s)) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hz_neg]
    norm_num
  rw [h5, pow_add, pow_add, pow_mul, hz_one, one_pow, one_mul, hz_neg, pow_one, neg_one_mul]

/-! ### 2. Sparse Radix-2 Butterfly Stages and Exact Factorizations -/

/-- The `s`-th radix-2 butterfly stage matrix of size `h × h` (`h = 2 ^ m / 2`, `s : Fin (m - 1)`),
with half-stride `step = 2 ^ (m - 2 - s.val)` and twiddle `(root (2 ^ m) (j % step)) ^ (2 ^ s)`. -/
@[expose] noncomputable def fftStageMat (m : ℕ) (s : Fin (m - 1)) :
    Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
  let step := 2 ^ (m - 2 - s.val)
  Matrix.of fun j i =>
    let w := (root (2 ^ m) ⟨j.val % step,
      lt_of_lt_of_le (Nat.mod_lt _ (pow_pos two_pos _))
        (le_of_le_of_eq (Nat.pow_le_pow_right two_pos (show m - 2 - s.val ≤ m - 1 by omega))
          (Nat.div_eq_of_eq_mul_right two_pos (by
            rw [← pow_succ', show m - 1 + 1 = m by
              have := s.isLt
              omega])).symm)⟩) ^ (2 ^ s.val)
    if (j.val / step) % 2 = 0 then
      if i.val = j.val then 1
      else if i.val = j.val + step then w
      else 0
    else
      if i.val + step = j.val then 1
      else if i.val = j.val then -w
      else 0

private theorem stage_step_lt_halfDim {m : ℕ} (s : Fin (m - 1)) :
    2 ^ (m - 2 - s.val) < 2 ^ m / 2 := by
  have hs := s.isLt
  rw [show 2 ^ m / 2 = 2 ^ (m - 1) from pow_one 2 ▸ Nat.pow_div (by omega) two_pos]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

/-- Cyclic-diagonal offset set `{0, step, (h - step) % h}` supporting `fftStageMat m s` and
`(fftStageMat m s)ᴴ`. -/
@[expose] def fftStageDiags (m : ℕ) (s : Fin (m - 1)) : Finset (Fin (2 ^ m / 2)) :=
  have hs := s.isLt
  have hh : 0 < 2 ^ m / 2 := halfDim_pos (by omega)
  have hstep : 2 ^ (m - 2 - s.val) < 2 ^ m / 2 :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_right one_lt_two (show m - 2 - s.val < m - 1 by omega))
      (Nat.div_eq_of_eq_mul_right two_pos (by
        rw [← pow_succ', show m - 1 + 1 = m by omega])).symm
  {⟨0, hh⟩, ⟨2 ^ (m - 2 - s.val), hstep⟩,
    ⟨(2 ^ m / 2 - 2 ^ (m - 2 - s.val)) % (2 ^ m / 2), Nat.mod_lt _ hh⟩}

/-- Ordered product `F_0 * F_1 * ... * F_{m - 2}` of the forward butterfly stages. -/
@[expose] noncomputable def fftStageProd (m : ℕ) :
    Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
  (List.finRange (m - 1)).foldl (fun acc s => acc * fftStageMat m s) 1

/-- Ordered product `F_{m - 2}ᴴ * ... * F_1ᴴ * F_0ᴴ` of the conjugate-transpose butterfly stages. -/
@[expose] noncomputable def fftStageConjProd (m : ℕ) :
    Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
  (List.finRange (m - 1)).reverse.foldl (fun acc s => acc * (fftStageMat m s).conjTranspose) 1

/-- Every butterfly stage touches at most `3` cyclic diagonals (`2` at stage `s = 0`). -/
theorem fftStageDiags_card_le_three (m : ℕ) (s : Fin (m - 1)) :
    (fftStageDiags m s).card ≤ 3 := by
  unfold fftStageDiags
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))

private theorem fin_sub_mem_diags {h step : ℕ} (hstep : step < h)
    {j i : Fin h} (hdiff : i.val = j.val ∨ i.val = j.val + step ∨ i.val + step = j.val) :
    i - j ∈ ({⟨0, Nat.zero_lt_of_lt hstep⟩, ⟨step, hstep⟩,
      ⟨(h - step) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt hstep)⟩} : Finset (Fin h)) := by
  have hsub : (i - j).val = (h - j.val + i.val) % h := Fin.sub_def i j ▸ rfl
  rcases hdiff with h0 | h1 | h2
  · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by
      rw [hsub, h0, show h - j.val + j.val = h by omega, Nat.mod_self])))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by
      rw [hsub, h1, show h - j.val + (j.val + step) = step + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hstep])))))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr (Fin.ext (by
        rw [hsub, show h - j.val + i.val = h - step by omega]))))))

private theorem fftStageMat_eq_zero_of_ne {m : ℕ} (s : Fin (m - 1))
    {j i : Fin (2 ^ m / 2)}
    (h0 : i.val ≠ j.val) (h1 : i.val ≠ j.val + 2 ^ (m - 2 - s.val))
    (h2 : i.val + 2 ^ (m - 2 - s.val) ≠ j.val) :
    fftStageMat m s j i = 0 := by
  dsimp only [fftStageMat, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem notMem_diags_of_ne {m : ℕ} (s : Fin (m - 1)) {j k : Fin (2 ^ m / 2)}
    (hk : k ∉ fftStageDiags m s)
    (hdiff : (j + k).val = j.val ∨ (j + k).val = j.val + 2 ^ (m - 2 - s.val) ∨
      (j + k).val + 2 ^ (m - 2 - s.val) = j.val) : False := by
  have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt j.pos⟩
  have hmem := fin_sub_mem_diags (stage_step_lt_halfDim s) hdiff
  rw [add_sub_cancel_left] at hmem
  exact hk hmem

/-- `fftStageMat m s` vanishes on every cyclic diagonal outside `fftStageDiags m s`. -/
theorem fftStageMat_eq_zero_of_notMem_diags (m : ℕ) (s : Fin (m - 1))
    (j k : Fin (2 ^ m / 2)) (hk : k ∉ fftStageDiags m s) :
    fftStageMat m s j (j + k) = 0 := by
  by_contra hne
  apply notMem_diags_of_ne s hk (j := j)
  by_contra hall
  push Not at hall
  exact hne (fftStageMat_eq_zero_of_ne s hall.1 hall.2.1 hall.2.2)

/-- `(fftStageMat m s)ᴴ` vanishes on every cyclic diagonal outside `fftStageDiags m s`. -/
theorem fftStageMat_conjTranspose_eq_zero_of_notMem_diags (m : ℕ) (s : Fin (m - 1))
    (j k : Fin (2 ^ m / 2)) (hk : k ∉ fftStageDiags m s) :
    (fftStageMat m s).conjTranspose j (j + k) = 0 := by
  rw [Matrix.conjTranspose_apply]
  by_contra hne
  apply notMem_diags_of_ne s hk (j := j)
  by_contra hall
  push Not at hall
  exact hne (by rw [fftStageMat_eq_zero_of_ne s hall.1.symm hall.2.2.symm hall.2.1.symm, star_zero])

private theorem add_step_lt_pow {r s x : ℕ} (hs : s < r) (hx : x < 2 ^ r)
    (hpar : (x / 2 ^ (r - 1 - s)) % 2 = 0) : x + 2 ^ (r - 1 - s) < 2 ^ r := by
  set step := 2 ^ (r - 1 - s)
  have hstep_pos : 0 < step := pow_pos two_pos _
  have hmul : 2 ^ r = (2 * step) * 2 ^ s := by
    rw [show 2 * step = 2 ^ (r - s) by rw [show r - s = r - 1 - s + 1 by omega, pow_succ'],
      ← pow_add, show r - s + s = r by omega]
  have hblk : x / (2 * step) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * step), mul_comm, ← hmul]
    exact hx
  have hmod : x % (2 * step) < step := by
    have h1 : x / step = 2 * (x / (2 * step)) + (x % (2 * step)) / step := by
      conv_lhs => rw [← Nat.div_add_mod x (2 * step)]
      rw [show 2 * step * (x / (2 * step)) = step * (2 * (x / (2 * step))) by ring,
        Nat.mul_add_div hstep_pos]
    have h2 : (x % (2 * step)) / step < 2 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [mul_comm]
      exact Nat.mod_lt _ (by omega)
    by_contra hge
    have := Nat.div_pos (Nat.le_of_not_lt hge) hstep_pos
    omega
  have hdm := Nat.div_add_mod x (2 * step)
  have hle : x / (2 * step) + 1 ≤ 2 ^ s := hblk
  exact lt_of_lt_of_eq (by nlinarith) hmul.symm

private theorem add_step_lt_halfDim {m : ℕ} (s : Fin (m - 1)) {j : Fin (2 ^ m / 2)}
    (hpar : (j.val / 2 ^ (m - 2 - s.val)) % 2 = 0) :
    j.val + 2 ^ (m - 2 - s.val) < 2 ^ m / 2 := by
  have hs := s.isLt
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div (by omega) two_pos
  have hidx : m - 1 - 1 - s.val = m - 2 - s.val := by omega
  exact lt_of_lt_of_eq (hidx ▸ add_step_lt_pow hs (lt_of_lt_of_eq j.isLt hh) (hidx.symm ▸ hpar))
    hh.symm

private theorem step_le_of_div_mod_ne_zero {step x : ℕ} (hpos : 0 < step)
    (hpar : ¬ (x / step) % 2 = 0) : step ≤ x := by
  have h1 : 1 ≤ x / step := Nat.pos_of_ne_zero fun hz => hpar (by simp [hz])
  exact one_mul step ▸ (Nat.le_div_iff_mul_le hpos).mp h1

private theorem fftStageMat_row_pair {m : ℕ} (s : Fin (m - 1)) (j : Fin (2 ^ m / 2)) :
    ∃ a b : Fin (2 ^ m / 2), a ≠ b ∧ ‖fftStageMat m s j a‖ = 1 ∧
      ‖fftStageMat m s j b‖ = 1 ∧ ∀ i : Fin (2 ^ m / 2), i ≠ a → i ≠ b →
        fftStageMat m s j i = 0 := by
  let step := 2 ^ (m - 2 - s.val)
  have hstep_pos : 0 < step := pow_pos two_pos _
  by_cases hpar : (j.val / step) % 2 = 0
  · have hlt := add_step_lt_halfDim s hpar
    have hne_val : j.val + step ≠ j.val := Nat.ne_of_gt (Nat.lt_add_of_pos_right hstep_pos)
    refine ⟨j, ⟨j.val + step, hlt⟩, fun h => hne_val (congrArg Fin.val h).symm, ?_, ?_,
      fun i ha hb => ?_⟩
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_left hpar, ite_eq_left rfl, norm_one]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_left hpar, ite_eq_right hne_val, ite_eq_left rfl, norm_pow, norm_root, one_pow]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_left hpar, ite_eq_right (fun h => ha (Fin.ext h)),
        ite_eq_right (fun h => hb (Fin.ext h))]
  · have hge := step_le_of_div_mod_ne_zero hstep_pos hpar
    have hsub_add : j.val - step + step = j.val := Nat.sub_add_cancel hge
    have hne_val : j.val - step ≠ j.val := Nat.ne_of_lt (Nat.sub_lt (by omega) hstep_pos)
    refine ⟨⟨j.val - step, by omega⟩, j, fun h => hne_val (congrArg Fin.val h), ?_, ?_,
      fun i ha hb => ?_⟩
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_right hpar, ite_eq_left hsub_add, norm_one]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_right hpar, ite_eq_right (Nat.ne_of_gt (Nat.lt_add_of_pos_right hstep_pos)),
        ite_eq_left rfl, norm_neg, norm_pow, norm_root, one_pow]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_right hpar, ite_eq_right (fun h => ha (Fin.ext (Nat.eq_sub_of_add_eq h))),
        ite_eq_right (fun h => hb (Fin.ext h))]

private theorem fftStageMat_col_pair {m : ℕ} (s : Fin (m - 1)) (i : Fin (2 ^ m / 2)) :
    ∃ a b : Fin (2 ^ m / 2), a ≠ b ∧ ‖fftStageMat m s a i‖ = 1 ∧
      ‖fftStageMat m s b i‖ = 1 ∧ ∀ j : Fin (2 ^ m / 2), j ≠ a → j ≠ b →
        fftStageMat m s j i = 0 := by
  let step := 2 ^ (m - 2 - s.val)
  have hstep_pos : 0 < step := pow_pos two_pos _
  by_cases hpar : (i.val / step) % 2 = 0
  · have hlt := add_step_lt_halfDim s hpar
    have hpar' : ¬((i.val + step) / step) % 2 = 0 := by
      rw [Nat.add_div_right _ hstep_pos]
      omega
    have hne_val : i.val + step ≠ i.val := Nat.ne_of_gt (Nat.lt_add_of_pos_right hstep_pos)
    refine ⟨i, ⟨i.val + step, hlt⟩, fun h => hne_val (congrArg Fin.val h).symm, ?_, ?_,
      fun j ha hb => ?_⟩
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_left hpar, ite_eq_left rfl, norm_one]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_right hpar', ite_eq_left rfl, norm_one]
    · dsimp only [fftStageMat, Matrix.of_apply]
      split_ifs with hj h1 h2 h3 h4
      · exact (ha (Fin.ext h1.symm)).elim
      · have hd := Nat.add_div_right j.val hstep_pos
        change (j.val + step) / step = j.val / step + 1 at hd
        rw [← h2] at hd
        dsimp only [step] at hj hpar hd
        omega
      · rfl
      · exact (hb (Fin.ext h3.symm)).elim
      · exact (ha (Fin.ext h4.symm)).elim
      · rfl
  · have hge := step_le_of_div_mod_ne_zero hstep_pos hpar
    have hsub_add : i.val - step + step = i.val := Nat.sub_add_cancel hge
    have hpar' : ((i.val - step) / step) % 2 = 0 := by
      have hd := Nat.add_div_right (i.val - step) hstep_pos
      rw [hsub_add] at hd
      omega
    have hne_val : i.val - step ≠ i.val := Nat.ne_of_lt (Nat.sub_lt (by omega) hstep_pos)
    refine ⟨⟨i.val - step, by omega⟩, i, fun h => hne_val (congrArg Fin.val h), ?_, ?_,
      fun j ha hb => ?_⟩
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_left hpar', ite_eq_right hne_val.symm, ite_eq_left hsub_add.symm, norm_pow,
        norm_root, one_pow]
    · dsimp only [fftStageMat, Matrix.of_apply]
      rw [ite_eq_right hpar, ite_eq_right (Nat.ne_of_gt (Nat.lt_add_of_pos_right hstep_pos)),
        ite_eq_left rfl, norm_neg, norm_pow, norm_root, one_pow]
    · dsimp only [fftStageMat, Matrix.of_apply]
      split_ifs with hj h1 h2 h3 h4
      · exact (hb (Fin.ext h1.symm)).elim
      · exact (ha (Fin.ext (Nat.eq_sub_of_add_eq h2.symm))).elim
      · rfl
      · have hd := Nat.add_div_right i.val hstep_pos
        change (i.val + step) / step = i.val / step + 1 at hd
        rw [h3] at hd
        dsimp only [step] at hpar hd hj
        omega
      · exact (hb (Fin.ext h4.symm)).elim
      · rfl

/-- Every row of `fftStageMat m s` has at most `2` nonzero entries. -/
theorem fftStageMat_row_support_card_le_two (m : ℕ) (s : Fin (m - 1)) (j : Fin (2 ^ m / 2)) :
    (Finset.univ.filter fun i => fftStageMat m s j i ≠ 0).card ≤ 2 := by
  obtain ⟨a, b, -, -, -, hzero⟩ := fftStageMat_row_pair s j
  refine (Finset.card_le_card (t := {a, b}) fun i hi => ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact hi (hzero i hnot.1 hnot.2)

/-- Every row of `fftStageMat m s` has exact `ℓ₁` norm `2`. -/
theorem fftStageMat_row_l1_eq_two (m : ℕ) (s : Fin (m - 1)) (j : Fin (2 ^ m / 2)) :
    ∑ i : Fin (2 ^ m / 2), ‖fftStageMat m s j i‖ = 2 := by
  obtain ⟨a, b, hab, ha, hb, hzero⟩ := fftStageMat_row_pair s j
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset _)) fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hzero i hi.1 hi.2], Finset.sum_pair hab, ha, hb]
  norm_num

/-- Every row of `(fftStageMat m s)ᴴ` has exact `ℓ₁` norm `2`. -/
theorem fftStageMat_conjTranspose_row_l1_eq_two (m : ℕ) (s : Fin (m - 1)) (j : Fin (2 ^ m / 2)) :
    ∑ i : Fin (2 ^ m / 2), ‖(fftStageMat m s).conjTranspose j i‖ = 2 := by
  obtain ⟨a, b, hab, ha, hb, hzero⟩ := fftStageMat_col_pair s j
  simp only [Matrix.conjTranspose_apply, norm_star]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset _)) fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hzero i hi.1 hi.2], Finset.sum_pair hab, ha, hb]
  norm_num

/-! ### 3. Recursive Radix-2 Butterfly Factorization Theorem -/

private theorem fromBlocks_foldl_mul {n : ℕ} {α : Type*} (l : List α)
    (f : α → Matrix (Fin n) (Fin n) ℂ) (acc : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.fromBlocks (l.foldl (fun a x => a * f x) acc) 0 0 (l.foldl (fun a x => a * f x) acc) =
      l.foldl (fun a x => a * Matrix.fromBlocks (f x) 0 0 (f x))
        (Matrix.fromBlocks acc 0 0 acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]

/-- Generic `s`-th radix-2 Cooley–Tukey butterfly stage matrix of size `2 ^ r × 2 ^ r` over an
arbitrary evaluation vector `ζ : Fin (2 ^ r) → ℂ`, with half-stride `2 ^ (r - 1 - s)`. -/
@[expose] noncomputable def stageMatGen (r s : ℕ) (ζ : Fin (2 ^ r) → ℂ) :
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ :=
  let step := 2 ^ (r - 1 - s)
  Matrix.of fun j i =>
    let w := (ζ ⟨j.val % step,
      lt_of_lt_of_le (Nat.mod_lt _ (pow_pos two_pos _))
        (Nat.pow_le_pow_right two_pos (by omega))⟩) ^ (2 ^ s)
    if (j.val / step) % 2 = 0 then
      if i.val = j.val then 1
      else if i.val = j.val + step then w
      else 0
    else
      if i.val + step = j.val then 1
      else if i.val = j.val then -w
      else 0

/-- Ordered product `B_0 * B_1 * ... * B_{r - 1}` of generic radix-2 butterfly stages over `ζ`. -/
@[expose] noncomputable def fftGenFold (r : ℕ) (ζ : Fin (2 ^ r) → ℂ) :
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ :=
  (List.finRange r).foldl (fun acc s => acc * stageMatGen r s.val ζ) 1

private theorem stageMatGen_zero_eq {r : ℕ} (ζ : Fin (2 ^ (r + 1)) → ℂ)
    (j i : Fin (2 ^ (r + 1))) :
    stageMatGen (r + 1) 0 ζ j i =
      if j.val < 2 ^ r then
        if i.val = j.val then 1
        else if i.val = j.val + 2 ^ r then ζ j
        else 0
      else
        if i.val + 2 ^ r = j.val then 1
        else if i.val = j.val then -ζ ⟨j.val - 2 ^ r, by omega⟩
        else 0 := by
  have hstep : 2 ^ (r + 1 - 1 - 0) = 2 ^ r := by simp
  have hlt_j : j.val < 2 ^ r * 2 := lt_of_lt_of_eq j.isLt (pow_succ 2 r)
  have hpar : (j.val / 2 ^ r) % 2 = 0 ↔ j.val < 2 ^ r := by
    have hlt2 : j.val / 2 ^ r < 2 := Nat.div_lt_of_lt_mul hlt_j
    refine ⟨fun h => ?_, fun h => by simp [Nat.div_eq_of_lt h]⟩
    by_contra hge
    have := Nat.div_pos (Nat.le_of_not_lt hge) (pow_pos two_pos r)
    omega
  unfold stageMatGen
  simp only [Matrix.of_apply, hstep, pow_zero, pow_one]
  by_cases hj : j.val < 2 ^ r
  · simp [hj, hpar.mpr hj, Nat.mod_eq_of_lt hj]
  · have hm : j.val % 2 ^ r = j.val - 2 ^ r := by
      rw [Nat.mod_eq_sub_mod (by omega : 2 ^ r ≤ j.val), Nat.mod_eq_of_lt (by omega)]
    simp [hj, show ¬ (j.val / 2 ^ r) % 2 = 0 from fun h => hj (hpar.mp h), hm]

/-- **Block-diagonal decomposition of shifted butterfly stages**: stage `s + 1` of size
`2 ^ (r + 1)` splits into two copies of stage `s` of size `2 ^ r` over `ζ' x = (ζ x) ^ 2`. -/
theorem stageMatGen_succ_eq_fromBlocks {r s : ℕ} (hs : s < r) (ζ : Fin (2 ^ (r + 1)) → ℂ) :
    let e : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [← two_mul, ← pow_succ']))
    let ζ' : Fin (2 ^ r) → ℂ := fun x =>
      (ζ ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right two_pos (Nat.le_succ r))⟩) ^ 2
    Matrix.fromBlocks (stageMatGen r s ζ') 0 0 (stageMatGen r s ζ') =
      Matrix.reindex e.symm e.symm (stageMatGen (r + 1) (s + 1) ζ) := by
  intro e ζ'
  have hstep_pos : 0 < 2 ^ (r - 1 - s) := pow_pos two_pos _
  have h2r_eq : 2 ^ r = 2 ^ (r - 1 - s) * 2 ^ (s + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hmod_add (x : ℕ) : (2 ^ r + x) % 2 ^ (r - 1 - s) = x % 2 ^ (r - 1 - s) := by
    rw [Nat.add_comm, h2r_eq, Nat.add_mul_mod_self_left]
  have hdiv_add (x : ℕ) : (2 ^ r + x) / 2 ^ (r - 1 - s) % 2 = x / 2 ^ (r - 1 - s) % 2 := by
    rw [Nat.add_comm, show 2 ^ r = 2 ^ (r - 1 - s) * (2 * 2 ^ s) by rw [← pow_succ', h2r_eq],
      Nat.add_mul_div_left _ _ hstep_pos]
    omega
  ext (i | i) (k | k) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, stageMatGen, Matrix.of_apply, e, ζ', Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd, show r + 1 - 1 - (s + 1) = r - 1 - s by omega, ← pow_mul, ← pow_succ']
  · by_cases hp : i.val / 2 ^ (r - 1 - s) % 2 = 0
    · have := add_step_lt_pow hs i.isLt hp
      simp [hp, show ¬ 2 ^ r + k.val = i.val by omega,
        show ¬ 2 ^ r + k.val = i.val + 2 ^ (r - 1 - s) by omega]
    · simp [hp, show ¬ 2 ^ r + k.val = i.val by omega,
        show ¬ 2 ^ r + k.val + 2 ^ (r - 1 - s) = i.val by omega]
  · rw [hdiv_add i.val]
    by_cases hp : i.val / 2 ^ (r - 1 - s) % 2 = 0
    · simp [hp, show ¬ k.val = 2 ^ r + i.val by omega,
        show ¬ k.val = 2 ^ r + i.val + 2 ^ (r - 1 - s) by omega]
    · have hne : ¬ k.val + 2 ^ (r - 1 - s) = 2 ^ r + i.val := fun heq => by
        have hd : (2 ^ r + i.val) / 2 ^ (r - 1 - s) = k.val / 2 ^ (r - 1 - s) + 1 := by
          rw [← heq, Nat.add_div_right k.val hstep_pos]
        have hdiv := hdiv_add i.val
        rw [hd] at hdiv
        have := add_step_lt_pow hs k.isLt (by omega)
        omega
      simp [hp, hne, show ¬ k.val = 2 ^ r + i.val by omega]
  · have hlt_m (x : ℕ) : x % 2 ^ (r - 1 - s) < 2 ^ (r + 1) :=
      lt_of_lt_of_le (Nat.mod_lt _ hstep_pos) (Nat.pow_le_pow_right two_pos (by omega))
    rw [hdiv_add i.val,
      show ζ ⟨(2 ^ r + i.val) % 2 ^ (r - 1 - s), hlt_m _⟩ =
        ζ ⟨i.val % 2 ^ (r - 1 - s), hlt_m _⟩ from congrArg ζ (Fin.ext (hmod_add i.val))]
    by_cases hp : i.val / 2 ^ (r - 1 - s) % 2 = 0 <;>
      simp [hp, show 2 ^ r + k.val = 2 ^ r + i.val + 2 ^ (r - 1 - s) ↔
          k.val = i.val + 2 ^ (r - 1 - s) by omega,
        show 2 ^ r + k.val + 2 ^ (r - 1 - s) = 2 ^ r + i.val ↔
          k.val + 2 ^ (r - 1 - s) = i.val by omega]

/-- **Recursive Cooley–Tukey radix-2 butterfly splitting identity**: `fftGenFold (r + 1) ζ` factors
into stage `0` times a block-diagonal copy of `fftGenFold r ζ'` where `ζ' x = (ζ x) ^ 2`. -/
theorem fftGenFold_succ (r : ℕ) (ζ : Fin (2 ^ (r + 1)) → ℂ) :
    let e : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [← two_mul, ← pow_succ']))
    let ζ' : Fin (2 ^ r) → ℂ := fun x =>
      (ζ ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right two_pos (Nat.le_succ r))⟩) ^ 2
    fftGenFold (r + 1) ζ =
      stageMatGen (r + 1) 0 ζ *
        Matrix.reindex e e (Matrix.fromBlocks (fftGenFold r ζ') 0 0 (fftGenFold r ζ')) := by
  intro e ζ'
  unfold fftGenFold
  rw [List.finRange_succ, List.foldl_cons, one_mul, fromBlocks_foldl_mul, Matrix.fromBlocks_one]
  have htail : ∀ (l : List (Fin r))
      (acc : Matrix (Fin (2 ^ r) ⊕ Fin (2 ^ r)) (Fin (2 ^ r) ⊕ Fin (2 ^ r)) ℂ),
      l.foldl (fun a s => a * stageMatGen (r + 1) s.succ.val ζ)
        (stageMatGen (r + 1) 0 ζ * Matrix.reindex e e acc) =
      stageMatGen (r + 1) 0 ζ * Matrix.reindex e e
        (l.foldl (fun a s => a * Matrix.fromBlocks (stageMatGen r s.val ζ') 0 0
          (stageMatGen r s.val ζ')) acc) := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons s ls ihl =>
      simp only [List.foldl_cons]
      have hst : stageMatGen (r + 1) s.succ.val ζ = Matrix.reindex e e
          (Matrix.fromBlocks (stageMatGen r s.val ζ') 0 0 (stageMatGen r s.val ζ')) := by
        rw [stageMatGen_succ_eq_fromBlocks s.isLt ζ]
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Fin.val_succ]
        exact congrArg₂ _ (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm
      rw [mul_assoc, hst, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv acc _ e.symm e.symm e.symm, ← Matrix.reindex_apply, ihl]
  rw [List.foldl_map]
  have h1 := htail (List.finRange r) 1
  have hone : Matrix.reindex e e
      (1 : Matrix (Fin (2 ^ r) ⊕ Fin (2 ^ r)) (Fin (2 ^ r) ⊕ Fin (2 ^ r)) ℂ) = 1 := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  rwa [hone, mul_one] at h1

/-- **Stage-`0` butterfly step formula**: left-multiplying any matrix `D` by
`stageMatGen (r + 1) 0 ζ` computes the radix-2 Cooley–Tukey combination across offset `2 ^ r`. -/
theorem stageMatGen_zero_mul_apply {r : ℕ} (ζ : Fin (2 ^ (r + 1)) → ℂ)
    (D : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℂ)
    (j br : Fin (2 ^ (r + 1))) :
    (stageMatGen (r + 1) 0 ζ * D) j br =
      if hj : j.val < 2 ^ r then
        D j br + ζ j * D ⟨j.val + 2 ^ r, lt_of_lt_of_eq (by omega) (pow_succ' 2 r).symm⟩ br
      else
        D ⟨j.val - 2 ^ r, by omega⟩ br -
          ζ ⟨j.val - 2 ^ r, by omega⟩ * D j br := by
  have hj_lt : j.val < 2 * 2 ^ r := lt_of_lt_of_eq j.isLt (pow_succ' 2 r)
  rw [Matrix.mul_apply]
  split_ifs with hj
  · have hj2 : j.val + 2 ^ r < 2 ^ (r + 1) := lt_of_lt_of_eq (by omega) (pow_succ' 2 r).symm
    have hne : j ≠ ⟨j.val + 2 ^ r, hj2⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({j, ⟨j.val + 2 ^ r, hj2⟩} : Finset _))
      fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [stageMatGen_zero_eq]
        simp [hj, show x.val ≠ j.val from fun h => hx.1 (Fin.ext h),
          show x.val ≠ j.val + 2 ^ r from fun h => hx.2 (Fin.ext h)],
      Finset.sum_pair hne, stageMatGen_zero_eq, stageMatGen_zero_eq]
    simp [hj]
  · have hne : (⟨j.val - 2 ^ r, by omega⟩ : Fin (2 ^ (r + 1))) ≠ j := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({⟨j.val - 2 ^ r, by omega⟩, j} : Finset _))
      fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [stageMatGen_zero_eq]
        rw [ite_eq_right hj,
          ite_eq_right (fun h => hx.1 (Fin.ext (Nat.eq_sub_of_add_eq h))),
          ite_eq_right (fun h => hx.2 (Fin.ext h)), zero_mul],
      Finset.sum_pair hne, stageMatGen_zero_eq, stageMatGen_zero_eq]
    simp [hj, show j.val - 2 ^ r + 2 ^ r = j.val by omega, sub_eq_add_neg]

private theorem fromBlocks_fftGenFold_apply {r : ℕ} (ζ : Fin (2 ^ (r + 1)) → ℂ)
    (hanti : ∀ s : ℕ, s < r + 1 → ∀ j : Fin (2 ^ (r + 1)),
      ∀ (hj : j.val + 2 ^ (r + 1 - 1 - s) < 2 ^ (r + 1)),
        (ζ ⟨j.val + 2 ^ (r + 1 - 1 - s), hj⟩) ^ (2 ^ s) = -(ζ j) ^ (2 ^ s))
    (ih : ∀ (ζ' : Fin (2 ^ r) → ℂ),
      (∀ s : ℕ, s < r → ∀ j : Fin (2 ^ r), ∀ (hj : j.val + 2 ^ (r - 1 - s) < 2 ^ r),
        (ζ' ⟨j.val + 2 ^ (r - 1 - s), hj⟩) ^ (2 ^ s) = -(ζ' j) ^ (2 ^ s)) →
      ∀ j k : Fin (2 ^ r),
        (ζ' j) ^ k.val =
          fftGenFold r ζ' j ⟨Cslib.Radix.bitRev r k.val, Cslib.Radix.bitRev_lt r k.val⟩)
    (idx k : Fin (2 ^ (r + 1))) :
    let e : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [← two_mul, ← pow_succ']))
    let ζ' : Fin (2 ^ r) → ℂ := fun x =>
      (ζ ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right two_pos (Nat.le_succ r))⟩) ^ 2
    Matrix.reindex e e (Matrix.fromBlocks (fftGenFold r ζ') 0 0 (fftGenFold r ζ')) idx
        ⟨Cslib.Radix.bitRev (r + 1) k.val, Cslib.Radix.bitRev_lt _ _⟩ =
      if (idx.val < 2 ^ r ↔ k.val % 2 = 0) then
        (ζ ⟨idx.val % 2 ^ r, lt_of_lt_of_le (Nat.mod_lt _ (pow_pos two_pos r))
          (Nat.pow_le_pow_right two_pos (Nat.le_succ r))⟩) ^ (2 * (k.val / 2))
      else 0 := by
  intro e ζ'
  have hanti' : ∀ s < r, ∀ x : Fin (2 ^ r), ∀ hx : x.val + 2 ^ (r - 1 - s) < 2 ^ r,
      (ζ' ⟨x.val + 2 ^ (r - 1 - s), hx⟩) ^ (2 ^ s) = -(ζ' x) ^ (2 ^ s) := fun s hs x hx => by
    have hh := hanti (s + 1) (by omega) ⟨x.val, lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right two_pos (Nat.le_succ r))⟩
      (lt_of_lt_of_le (by rwa [show r + 1 - 1 - (s + 1) = r - 1 - s by omega])
        (Nat.pow_le_pow_right two_pos (Nat.le_succ r)))
    dsimp only [ζ']
    rw [← pow_mul, ← pow_mul, ← pow_succ']
    simpa only [show r + 1 - 1 - (s + 1) = r - 1 - s by omega] using hh
  have hbr_eq := Cslib.Radix.bitRev_succ r k.val
  have hbr_lt := Cslib.Radix.bitRev_lt r (k.val / 2)
  have hhalf_k : k.val / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (pow_succ' 2 r))
  have hsub_lt (x : Fin (2 ^ (r + 1))) (h : ¬ x.val < 2 ^ r) : x.val - 2 ^ r < 2 ^ r := by
    have := x.isLt
    have := pow_succ' 2 r
    omega
  have hsymm (x : Fin (2 ^ (r + 1))) :
      e.symm x = if hx : x.val < 2 ^ r then Sum.inl ⟨x.val, hx⟩
        else Sum.inr ⟨x.val - 2 ^ r, hsub_lt x hx⟩ := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    split_ifs with hx
    · exact Fin.ext rfl
    · exact Fin.ext (by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hsymm idx, hsymm ⟨_, Cslib.Radix.bitRev_lt _ _⟩]
  by_cases hi : idx.val < 2 ^ r <;> rcases Nat.mod_two_eq_zero_or_one k.val with hp | hp
  · have hbr0 : Cslib.Radix.bitRev (r + 1) k.val = Cslib.Radix.bitRev r (k.val / 2) := by
      rw [hbr_eq, hp, zero_mul, zero_add]
    have hb : Cslib.Radix.bitRev (r + 1) k.val < 2 ^ r := hbr0.symm ▸ hbr_lt
    simp only [hi, hb, hp, iff_self, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
      Nat.mod_eq_of_lt hi, show (⟨Cslib.Radix.bitRev (r + 1) k.val, hb⟩ : Fin (2 ^ r)) =
        ⟨_, hbr_lt⟩ from Fin.ext hbr0]
    rw [← ih ζ' hanti' ⟨idx.val, hi⟩ ⟨k.val / 2, hhalf_k⟩, ← pow_mul]
  · have hnb : ¬ Cslib.Radix.bitRev (r + 1) k.val < 2 ^ r := by
      rw [hbr_eq, hp, one_mul]
      omega
    simp [hi, hnb, hp]
  · have hb : Cslib.Radix.bitRev (r + 1) k.val < 2 ^ r := by
      rw [hbr_eq, hp, zero_mul, zero_add]
      exact hbr_lt
    simp [hi, hb, hp]
  · have hbr1 : Cslib.Radix.bitRev (r + 1) k.val = 2 ^ r + Cslib.Radix.bitRev r (k.val / 2) := by
      rw [hbr_eq, hp, one_mul]
    have hnb : ¬ Cslib.Radix.bitRev (r + 1) k.val < 2 ^ r :=
      Nat.not_lt.mpr (hbr1 ▸ Nat.le_add_right _ _)
    have hmod_ge : idx.val % 2 ^ r = idx.val - 2 ^ r := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi), Nat.mod_eq_of_lt (hsub_lt idx hi)]
    simp only [hi, hnb, hp, one_ne_zero, iff_self, ↓reduceDIte, ↓reduceIte,
      Matrix.fromBlocks_apply₂₂, hmod_ge,
      show (⟨Cslib.Radix.bitRev (r + 1) k.val - 2 ^ r,
          hsub_lt ⟨_, Cslib.Radix.bitRev_lt _ _⟩ hnb⟩ : Fin (2 ^ r)) =
        ⟨_, hbr_lt⟩ from Fin.ext (by rw [Fin.val_mk, hbr1, Nat.add_sub_cancel_left])]
    rw [← ih ζ' hanti' ⟨idx.val - 2 ^ r, hsub_lt idx hi⟩ ⟨k.val / 2, hhalf_k⟩, ← pow_mul]

/-- **Generic radix-2 Cooley–Tukey Vandermonde factorization**: for any `r : ℕ` and any half-period
anti-symmetric vector `ζ : Fin (2 ^ r) → ℂ`, `(ζ j) ^ k = fftGenFold r ζ j (bitRev r k)`. -/
theorem vanderMat_eq_fftGenFold (r : ℕ) (ζ : Fin (2 ^ r) → ℂ)
    (hanti : ∀ s : ℕ, s < r → ∀ j : Fin (2 ^ r),
      ∀ (hj : j.val + 2 ^ (r - 1 - s) < 2 ^ r),
        (ζ ⟨j.val + 2 ^ (r - 1 - s), hj⟩) ^ (2 ^ s) = -(ζ j) ^ (2 ^ s))
    (j k : Fin (2 ^ r)) :
    (ζ j) ^ k.val =
      fftGenFold r ζ j ⟨Cslib.Radix.bitRev r k.val, Cslib.Radix.bitRev_lt r k.val⟩ := by
  induction r with
  | zero =>
    rw [show k.val = 0 by omega]
    simp [fftGenFold, Fin.eq_zero j]
  | succ r ih =>
    have hD := fromBlocks_fftGenFold_apply ζ hanti ih
    rw [fftGenFold_succ r ζ, stageMatGen_zero_mul_apply]
    split_ifs with hj
    · rw [hD j k, hD ⟨j.val + 2 ^ r, _⟩ k]
      simp only [hj, true_iff, show ¬ j.val + 2 ^ r < 2 ^ r by omega, false_iff,
        Nat.mod_eq_of_lt hj, Nat.add_mod_right]
      rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
      · simp only [hk0, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
        conv_lhs => rw [show k.val = 2 * (k.val / 2) by omega]
      · simp only [hk1, one_ne_zero, ↓reduceIte, not_false_eq_true, zero_add]
        conv_lhs => rw [show k.val = 2 * (k.val / 2) + 1 by omega, pow_succ']
    · have hj_is := j.isLt
      have hpow := pow_succ' 2 r
      have hlo : j.val - 2 ^ r < 2 ^ r := by omega
      have hsign : ζ j = -ζ ⟨j.val - 2 ^ r, by omega⟩ := by
        simpa [show j.val - 2 ^ r + 2 ^ r = j.val by omega] using
          hanti 0 (Nat.succ_pos r) ⟨j.val - 2 ^ r, by omega⟩ (by
            simp only [Nat.add_sub_cancel, Nat.sub_zero]
            omega)
      rw [hD ⟨j.val - 2 ^ r, by omega⟩ k, hD j k]
      simp only [hlo, true_iff, hj, false_iff, Nat.mod_eq_of_lt hlo,
        Nat.mod_eq_sub_mod (Nat.le_of_not_lt hj)]
      have hsq : (ζ j) ^ 2 = (ζ ⟨j.val - 2 ^ r, by omega⟩) ^ 2 := by
        rw [hsign]
        ring
      rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
      · simp only [hk0, ↓reduceIte, not_true_eq_false, mul_zero, sub_zero]
        conv_lhs => rw [show k.val = 2 * (k.val / 2) by omega]
        rw [pow_mul, hsq, ← pow_mul]
      · simp only [hk1, one_ne_zero, ↓reduceIte, not_false_eq_true, zero_sub]
        conv_lhs => rw [show k.val = 2 * (k.val / 2) + 1 by omega]
        rw [pow_succ', pow_mul, hsq, ← pow_mul, hsign, neg_mul]

/-- **Exact radix-2 butterfly factorization of `U₀`**: for `1 ≤ m`, `slotToCoeffMat m false j k`
equals `fftStageProd m j (bitRev (m - 1) k)`. -/
theorem slotToCoeffMat_false_eq_fftStageProd {m : ℕ} (hm : 1 ≤ m)
    (j k : Fin (2 ^ m / 2)) :
    slotToCoeffMat m false j k =
      fftStageProd m j
        ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (match m, hm with
            | r + 1, _ => by simp [pow_succ'] : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩ := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  let e : Fin (2 ^ m / 2) ≃ Fin (2 ^ (m - 1)) := finCongr hh
  let ζ : Fin (2 ^ (m - 1)) → ℂ := fun x => root (2 ^ m) (e.symm x)
  have hanti : ∀ s : ℕ, s < m - 1 → ∀ x : Fin (2 ^ (m - 1)),
      ∀ (hx : x.val + 2 ^ (m - 1 - 1 - s) < 2 ^ (m - 1)),
        (ζ ⟨x.val + 2 ^ (m - 1 - 1 - s), hx⟩) ^ (2 ^ s) = -(ζ x) ^ (2 ^ s) := fun s hs x hx => by
    have hidx : m - 1 - 1 - s = m - 2 - s := by omega
    have hbd : (e.symm x).val + 2 ^ (m - 2 - s) < 2 ^ m / 2 := by
      have : x.val + 2 ^ (m - 2 - s) < 2 ^ (m - 1) := hidx ▸ hx
      exact lt_of_lt_of_eq this hh.symm
    simpa [ζ, e, hidx] using root_pow_two_pow_add_half (by omega : s + 2 ≤ m) (e.symm x) hbd
  have hmain := vanderMat_eq_fftGenFold (m - 1) ζ hanti (e j) (e k)
  have hfold_eq : ∀ (l : List (Fin (m - 1)))
      (acc : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ),
      l.foldl (fun a s => a * stageMatGen (m - 1) s.val ζ) (Matrix.reindex e e acc) =
      Matrix.reindex e e (l.foldl (fun a s => a * fftStageMat m s) acc) := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons s ls ih =>
      simp only [List.foldl_cons]
      have hst : stageMatGen (m - 1) s.val ζ = Matrix.reindex e e (fftStageMat m s) := by
        ext a b
        have hsub : m - 1 - 1 - s.val = m - 2 - s.val := by omega
        simp [stageMatGen, fftStageMat, ζ, e, hsub]
      rw [hst, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv acc _ e.symm e.symm e.symm, ← Matrix.reindex_apply, ih]
  have h1 : fftGenFold (m - 1) ζ = Matrix.reindex e e (fftStageProd m) := by
    unfold fftGenFold fftStageProd
    have h := hfold_eq (List.finRange (m - 1)) 1
    have hone : Matrix.reindex e e (1 : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) = 1 := by
      ext a b
      simp [Matrix.reindex_apply, Matrix.one_apply]
    simpa [hone] using h
  rw [show slotToCoeffMat m false j k = (ζ (e j)) ^ (e k).val by simp [slotToCoeffMat, ζ, e],
    hmain, h1]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]

private theorem foldl_mul_left_mul {n : ℕ} {α : Type*} (l : List α)
    (f : α → Matrix (Fin n) (Fin n) ℂ) (a b : Matrix (Fin n) (Fin n) ℂ) :
    l.foldl (fun acc x => acc * f x) (a * b) = a * l.foldl (fun acc x => acc * f x) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, mul_assoc]
    exact ih (b * f x)

private theorem conjTranspose_foldl_mul {n : ℕ} {α : Type*} (l : List α)
    (f : α → Matrix (Fin n) (Fin n) ℂ) :
    (l.foldl (fun a x => a * f x) 1).conjTranspose =
      l.reverse.foldl (fun a x => a * (f x).conjTranspose) 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, one_mul,
      show xs.foldl (fun a y => a * f y) (f x) = f x * xs.foldl (fun a y => a * f y) 1 by
        simpa only [mul_one] using foldl_mul_left_mul xs f (f x) 1,
      Matrix.conjTranspose_mul, ih, List.reverse_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]

/-- **Exact radix-2 butterfly factorization of `U₀ᴴ`**: for `1 ≤ m`,
`(slotToCoeffMat m false)ᴴ k j = fftStageConjProd m (bitRev (m - 1) k) j`. -/
theorem slotToCoeffMat_false_conjTranspose_eq_fftStageConjProd {m : ℕ} (hm : 1 ≤ m)
    (k j : Fin (2 ^ m / 2)) :
    (slotToCoeffMat m false).conjTranspose k j =
      fftStageConjProd m
        ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (match m, hm with
            | r + 1, _ => by simp [pow_succ'] : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩ j := by
  rw [Matrix.conjTranspose_apply, slotToCoeffMat_false_eq_fftStageProd hm j k]
  have hct : (fftStageProd m).conjTranspose = fftStageConjProd m :=
    conjTranspose_foldl_mul (List.finRange (m - 1)) (fftStageMat m)
  rw [← hct, Matrix.conjTranspose_apply]

/-- **`CoeffToSlot` inversion via the butterfly stages**: for `1 ≤ m` and `hi : Bool`, applying
`fftStageConjProd m` (scaled by `-iRoot m hm` when `hi = true`) to `canonicalEmbedReal a` and
adding its complex conjugate recovers `(2 ^ m) • halfCoeffs hi a` in bit-reversed order. -/
theorem coeffToSlot_canonicalEmbedReal_fft {m : ℕ} (hm : 1 ≤ m) (hi : Bool)
    (a : Negacyclic ℝ (2 ^ m)) (k : Fin (2 ^ m / 2)) :
    let w := canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) a
    let c : ℂ := if hi then -iRoot m hm else 1
    let br : Fin (2 ^ m / 2) := ⟨Cslib.Radix.bitRev (m - 1) k.val,
      lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
        (match m, hm with
        | r + 1, _ => by simp [pow_succ'] : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩
    c * (fftStageConjProd m).mulVec w br + star (c * (fftStageConjProd m).mulVec w br) =
      ((2 ^ m : ℕ) : ℂ) * halfCoeffs hi a k := by
  intro w c br
  have hinv := congrFun (coeffToSlot_canonicalEmbedReal hi a) k
  simp only [Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul] at hinv
  have hsum : (slotToCoeffMat m false).conjTranspose.mulVec w k =
      (fftStageConjProd m).mulVec w br := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slotToCoeffMat_false_conjTranspose_eq_fftStageConjProd hm k j]
  have hmv : (slotToCoeffMat m hi).conjTranspose.mulVec w k =
      c * (fftStageConjProd m).mulVec w br := by
    cases hi
    · simpa [c] using hsum
    · simp only [c, ↓reduceIte, slotToCoeffMat_true_conjTranspose hm, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, hsum]
  rwa [hmv] at hinv

/-! ### 4. Computable Sparse-Diagonal FFT Evaluation and Error Bounds -/

/-- Two-scale phase and canonical-embedding error bound for `sparseDiagLinear`: delegates directly
to `CKKS.sparseDiagLinear_phase_and_error_le` by rescaling `z` (and replacing `M` with `0` when
`Δ_d = 0`), allowing separate input and diagonal scales across butterfly stages. -/
theorem sparseDiagLinear_twoScale_phase_and_error_le {m q : ℕ} (b ℓ B_ksk : ℕ)
    (S : Finset (Fin (2 ^ m / 2)))
    (hq_pos : S.Nonempty → 0 < q) (hq : S.Nonempty → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, ∃ e_rot : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    {Δ_in Δ_d M_z E_in ε_diag : ℝ}
    (hΔ_in : S.Nonempty → 0 ≤ Δ_in) (hΔ_d : S.Nonempty → 0 ≤ Δ_d)
    (hzero : ∀ j k : Fin (2 ^ m / 2), k ∉ S → M j (j + k) = 0)
    (happrox : ∀ k ∈ S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j - (Δ_d : ℂ) * M j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : S.Nonempty → ct.phase s = castPoly v)
    (hM_z : S.Nonempty → ∀ j : Fin (2 ^ m / 2), ‖z j‖ ≤ M_z)
    (hE_in : S.Nonempty → ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * z j‖ ≤ E_in) :
    let hd := pow_ne_zero m two_ne_zero
    let dR : ℝ := (2 ^ m : ℕ)
    let B_ks : ℝ := dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (sparseDiagLinear b S rotPow diagPt ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j - ((Δ_in * Δ_d : ℝ) : ℂ) * M.mulVec z j‖ ≤
          (∑ i : Fin (2 ^ m / 2), ‖M j i‖) * Δ_d * (E_in + B_ks) +
            (S.card : ℝ) * ε_diag * (Δ_in * M_z + E_in + B_ks) := by
  intro hd dR B_ks
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · obtain ⟨v_out, hph_out, hbd⟩ := sparseDiagLinear_phase_and_error_le b ℓ B_ksk ∅
      hq_pos hq s rotPow hrk diagPt M (Δ₁ := 1) (M_z := M_z) (E_in := E_in) (ε_diag := ε_diag)
      (fun h => (Finset.not_nonempty_empty h).elim) hzero
      (fun _ hk => (Finset.notMem_empty _ hk).elim) ct v z hph hM_z
      (fun h => (Finset.not_nonempty_empty h).elim)
    refine ⟨v_out, hph_out, fun j => ?_⟩
    have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt j.pos⟩
    have hM0 i : M j i = 0 := by simpa using hzero j (i - j) (Finset.notMem_empty _)
    simpa [Matrix.mulVec, dotProduct, hM0, sparseDiagLinearErr] using hbd j
  · rcases (hΔ_d hSne).eq_or_lt with h0 | hpos
    · have h0' : Δ_d = 0 := h0.symm
      obtain ⟨v_out, hph_out, hbd⟩ := sparseDiagLinear_phase_and_error_le b ℓ B_ksk S
        hq_pos hq s rotPow hrk diagPt 0 (Δ₁ := 1) (M_z := Δ_in * M_z) (E_in := E_in)
        (ε_diag := ε_diag) (fun _ => zero_le_one) (fun _ _ _ => rfl)
        (fun k hk j => by simpa [h0'] using happrox k hk j) ct v (fun j => (Δ_in : ℂ) * z j) hph
        (fun _ j => by
          simpa [abs_of_nonneg (hΔ_in hSne)] using
            mul_le_mul_of_nonneg_left (hM_z hSne j) (hΔ_in hSne))
        (fun _ j => by simpa only [Complex.ofReal_one, one_mul] using hE_in hSne j)
      refine ⟨v_out, hph_out, fun j => ?_⟩
      simpa [h0', sparseDiagLinearErr, B_ks, dR] using hbd j
    · obtain ⟨v_out, hph_out, hbd⟩ := sparseDiagLinear_phase_and_error_le b ℓ B_ksk S
        hq_pos hq s rotPow hrk diagPt M (Δ₁ := Δ_d) (M_z := (Δ_in / Δ_d) * M_z) (E_in := E_in)
        (ε_diag := ε_diag) (fun _ => hpos.le) hzero happrox ct v
        (fun j => ((Δ_in / Δ_d : ℝ) : ℂ) * z j) hph
        (fun _ j => by
          have hnn : 0 ≤ Δ_in / Δ_d := div_nonneg (hΔ_in hSne) hpos.le
          simpa [abs_of_nonneg hnn, abs_of_nonneg (hΔ_in hSne), abs_of_pos hpos] using
            mul_le_mul_of_nonneg_left (hM_z hSne j) hnn)
        (fun _ j => by
          have hsc : (Δ_d : ℂ) * (((Δ_in / Δ_d : ℝ) : ℂ) * z j) = (Δ_in : ℂ) * z j := by
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ Δ_in hpos.ne']
          simpa only [hsc] using hE_in hSne j)
      refine ⟨v_out, hph_out, fun j => ?_⟩
      have hlhs : ((Δ_d ^ 2 : ℝ) : ℂ) * M.mulVec (fun i => ((Δ_in / Δ_d : ℝ) : ℂ) * z i) j =
          ((Δ_in * Δ_d : ℝ) : ℂ) * M.mulVec z j := by
        change ((Δ_d ^ 2 : ℝ) : ℂ) * M.mulVec (((Δ_in / Δ_d : ℝ) : ℂ) • z) j = _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        field_simp [hpos.ne']
      have hrhs : sparseDiagLinearErr m b ℓ B_ksk S.card Δ_d (∑ i, ‖M j i‖)
            ((Δ_in / Δ_d) * M_z) E_in ε_diag =
          (∑ i, ‖M j i‖) * Δ_d * (E_in + B_ks) +
            (S.card : ℝ) * ε_diag * (Δ_in * M_z + E_in + B_ks) := by
        rw [sparseDiagLinearErr, ← mul_assoc Δ_d, mul_div_cancel₀ Δ_in hpos.ne']
        ring
      simpa only [hlhs, hrhs] using hbd j

/-- Computable evaluation of a list of sparse butterfly stages via `sparseDiagLinear`,
materializing the accumulator after each stage to avoid nested closure blowup. -/
@[expose] def fftStageEval {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (stages : List (Fin (m - 1)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  stages.foldl
    (fun acc s => materializeCiphertext (sparseDiagLinear b (fftStageDiags m s) rotPow (diagPt s)
      acc)) ct

/-- Recursive canonical-embedding error bound after `t` butterfly stages at input scale `Δ_in` and
per-stage diagonal scale `Δ_d`, using `R_M = 2` and `S.card ≤ 3`. -/
@[expose] noncomputable def fftStageErr (m b ℓ B_ksk : ℕ) (Δ_in Δ_d M_z E_in ε_diag : ℝ) : ℕ → ℝ
  | 0 => E_in
  | t + 1 =>
    let E_t := fftStageErr m b ℓ B_ksk Δ_in Δ_d M_z E_in ε_diag t
    let dR : ℝ := (2 ^ m : ℕ)
    let B_ks : ℝ := dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
    2 * Δ_d * (E_t + B_ks) + 3 * ε_diag * (Δ_in * Δ_d ^ t * (2 ^ t : ℝ) * M_z + E_t + B_ks)

private theorem fftStageErr_succ_shift (m b ℓ B_ksk : ℕ) (Δ_in Δ_d M_z E_in ε_diag : ℝ) (t : ℕ) :
    fftStageErr m b ℓ B_ksk (Δ_in * Δ_d) Δ_d (2 * M_z)
      (fftStageErr m b ℓ B_ksk Δ_in Δ_d M_z E_in ε_diag 1) ε_diag t =
    fftStageErr m b ℓ B_ksk Δ_in Δ_d M_z E_in ε_diag (t + 1) := by
  induction t with
  | zero => rfl
  | succ t iht =>
    conv_lhs => rw [fftStageErr]
    conv_rhs => rw [fftStageErr]
    dsimp only
    rw [iht]
    have hmul : Δ_in * Δ_d * Δ_d ^ t * 2 ^ t * (2 * M_z) =
        Δ_in * Δ_d ^ (t + 1) * 2 ^ (t + 1) * M_z := by
      rw [pow_succ', pow_succ']
      ring
    rw [hmul]

private theorem norm_mulVec_le_two_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    {B : ℝ} (hM : ∀ j, ∑ i, ‖M j i‖ ≤ 2) (hz : ∀ i, ‖z i‖ ≤ B) (hB : 0 ≤ B) (j : Fin n) :
    ‖M.mulVec z j‖ ≤ 2 * B := by
  change ‖∑ i, M j i * z i‖ ≤ 2 * B
  calc ‖∑ i, M j i * z i‖ ≤ ∑ i, ‖M j i * z i‖ := norm_sum_le _ _
    _ = ∑ i, ‖M j i‖ * ‖z i‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    _ ≤ ∑ i, ‖M j i‖ * B := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    _ = (∑ i, ‖M j i‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (hM j) hB

/-- Phase and canonical-embedding error bound for `fftStageEval` over any list of butterfly
stages whose target matrices are supported on `fftStageDiags m s` with `ℓ₁` row norm at most `2`.
Rotation keys are required only on active offsets `k ∈ fftStageDiags m st`, and scale/input bounds
are guarded on `stages ≠ [] →`. -/
theorem fftStageEval_phase_and_error_le {m q : ℕ} (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (stages : List (Fin (m - 1)))
    (hq_pos : stages ≠ [] → 0 < q) (hq : stages ≠ [] → q ≤ 2 ^ (ks.ℓ * ks.b))
    (hrk : ∀ st ∈ stages, ∀ k ∈ fftStageDiags m st, ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Fin (m - 1) → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    {Δ_in Δ_d M_z E_in ε_diag : ℝ}
    (hΔ_in : stages ≠ [] → 0 ≤ Δ_in) (hΔ_d : stages ≠ [] → 0 ≤ Δ_d)
    (hzero : ∀ st ∈ stages, ∀ j k, k ∉ fftStageDiags m st → M st j (j + k) = 0)
    (hrow : ∀ st ∈ stages, ∀ j, ∑ i, ‖M st j i‖ ≤ 2)
    (happrox : ∀ st ∈ stages, ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j - (Δ_d : ℂ) * M st j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase s = castPoly v)
    (hz : stages ≠ [] → ∀ j, ‖z j‖ ≤ M_z)
    (hEin : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * z j‖ ≤ E_in) :
    let hd := pow_ne_zero m two_ne_zero
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (fftStageEval ks.b rotPow stages diagPt ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j -
            ((Δ_in * Δ_d ^ stages.length : ℝ) : ℂ) *
              (stages.reverse.foldl (fun acc st => acc * M st) 1).mulVec z j‖ ≤
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d M_z E_in ε_diag stages.length := by
  induction stages generalizing ct v z Δ_in M_z E_in with
  | nil =>
    refine ⟨v, hph, fun j => ?_⟩
    simpa [fftStageEval, fftStageErr] using hEin j
  | cons st rest ih =>
    have hne : (st :: rest) ≠ [] := List.cons_ne_nil _ _
    let j0 : Fin (2 ^ m / 2) := ⟨0, halfDim_pos (by
      have := st.isLt
      omega)⟩
    have hM_z : 0 ≤ M_z := (norm_nonneg _).trans (hz hne j0)
    have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hEin j0)
    have hε : 0 ≤ ε_diag := (norm_nonneg _).trans
      (happrox st (List.mem_cons_self ..) j0 (by simp [fftStageDiags, j0]) j0)
    obtain ⟨v₁, hph₁, hbd₁⟩ := sparseDiagLinear_twoScale_phase_and_error_le ks.b ks.ℓ ks.noiseBound
      (fftStageDiags m st) (fun _ => hq_pos hne) (fun _ => hq hne) s rotPow
      (hrk st (List.mem_cons_self ..)) (diagPt st) (M st)
      (fun _ => hΔ_in hne) (fun _ => hΔ_d hne)
      (hzero st (List.mem_cons_self ..)) (happrox st (List.mem_cons_self ..))
      ct v z (fun _ => hph) (fun _ => hz hne) (fun _ => hEin)
    have hE1_le (j : Fin (2 ^ m / 2)) :
        ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j -
            ((Δ_in * Δ_d : ℝ) : ℂ) * (M st).mulVec z j‖ ≤
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d M_z E_in ε_diag 1 := by
      have hcard : ((fftStageDiags m st).card : ℝ) ≤ 3 := by
        exact_mod_cast fftStageDiags_card_le_three m st
      have hr := hrow st (List.mem_cons_self ..) j
      have h1 := hbd₁ j
      simp only [fftStageErr, pow_zero, mul_one]
      have hBks_nn : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * ks.ℓ * (2 ^ m : ℕ) *
          ((2 ^ ks.b - 1 : ℕ) : ℝ) * ks.noiseBound := by positivity
      have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (hΔ_d hne))
        (add_nonneg hE_in hBks_nn)
      have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hε)
        (add_nonneg (add_nonneg (mul_nonneg (hΔ_in hne) hM_z) hE_in) hBks_nn)
      linarith
    obtain ⟨v_out, hph_out, hbd_out⟩ := ih
      (fun _ => hq_pos hne) (fun _ => hq hne) (fun s' hs' => hrk s' (List.mem_cons_of_mem _ hs'))
      (fun _ => mul_nonneg (hΔ_in hne) (hΔ_d hne)) (fun _ => hΔ_d hne)
      (fun s' hs' => hzero s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hrow s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => happrox s' (List.mem_cons_of_mem _ hs'))
      (materializeCiphertext (sparseDiagLinear ks.b (fftStageDiags m st) rotPow (diagPt st) ct))
      v₁ ((M st).mulVec z) (by rw [materializeCiphertext_eq, hph₁])
      (fun _ => norm_mulVec_le_two_mul (M st) z (hrow st (List.mem_cons_self ..)) (hz hne) hM_z)
      hE1_le
    refine ⟨v_out, hph_out, fun j => ?_⟩
    have hscale : (Δ_in * Δ_d) * Δ_d ^ rest.length = Δ_in * Δ_d ^ (st :: rest).length := by
      simp [List.length_cons, pow_succ']
      ring
    have hprod_mv :
        (rest.reverse.foldl (fun acc s' => acc * M s') 1).mulVec ((M st).mulVec z) =
        ((st :: rest).reverse.foldl (fun acc s' => acc * M s') 1).mulVec z := by
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Matrix.mulVec_mulVec]
    rw [← hscale, ← hprod_mv]
    exact (hbd_out j).trans_eq (fftStageErr_succ_shift ..)

private theorem foldl_smul_head {n r : ℕ} (hr : 0 < r) (c : ℂ)
    (f : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (List.finRange r).foldl (fun acc st => acc * if st.val = 0 then c • f st else f st) 1 =
      c • (List.finRange r).foldl (fun acc st => acc * f st) 1 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have htail : ∀ (l : List (Fin r')) (acc : Matrix (Fin n) (Fin n) ℂ),
      l.foldl (fun a st => a * if st.succ.val = 0 then c • f st.succ else f st.succ) (c • acc) =
      c • l.foldl (fun a st => a * f st.succ) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons st ls ihl =>
      rw [List.foldl_cons, List.foldl_cons, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero st.val),
        smul_mul_assoc]
      exact ihl (acc * f st.succ)
  rw [List.finRange_succ, List.foldl_cons, List.foldl_cons]
  simp only [Fin.val_zero, ↓reduceIte, one_mul, List.foldl_map]
  exact htail (List.finRange r') (f 0)

private theorem foldl_smul_last {n r : ℕ} (hr : 0 < r) (c : ℂ)
    (f : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (List.finRange r).reverse.foldl
      (fun acc st => acc * if st.val = r - 1 then c • f st else f st) 1 =
    c • (List.finRange r).reverse.foldl (fun acc st => acc * f st) 1 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have htail : ∀ (l : List (Fin r')) (acc : Matrix (Fin n) (Fin n) ℂ),
      l.foldl (fun a st => a * if st.castSucc.val = r' then c • f st.castSucc
        else f st.castSucc) (c • acc) =
      c • l.foldl (fun a st => a * f st.castSucc) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons st ls ihl =>
      rw [List.foldl_cons, List.foldl_cons, Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt st.isLt),
        smul_mul_assoc]
      exact ihl (acc * f st.castSucc)
  rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.foldl_cons, List.foldl_cons, ← List.map_reverse]
  simp only [Fin.val_last, Nat.add_sub_cancel, ↓reduceIte, one_mul, List.foldl_map]
  exact htail (List.finRange r').reverse (f (Fin.last r'))

private theorem mulVec_bitRev_eq {m : ℕ} (hm : 1 ≤ m)
    (P : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (z : Fin (2 ^ m / 2) → ℂ)
    (j : Fin (2 ^ m / 2)) :
    P.mulVec z j =
      (Matrix.of fun r (k : Fin (2 ^ m / 2)) => P r ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (pow_one 2 ▸ Nat.pow_div hm two_pos : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩).mulVec
        (fun (k : Fin (2 ^ m / 2)) => z ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (pow_one 2 ▸ Nat.pow_div hm two_pos : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩) j := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  let e : Fin (2 ^ m / 2) ≃ Fin (2 ^ m / 2) :=
    { toFun := fun k => ⟨Cslib.Radix.bitRev (m - 1) k.val,
        lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _) hh.symm⟩
      invFun := fun k => ⟨Cslib.Radix.bitRev (m - 1) k.val,
        lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _) hh.symm⟩
      left_inv := fun k => Fin.ext (Cslib.Radix.bitRev_involutive (lt_of_lt_of_eq k.isLt hh))
      right_inv := fun k => Fin.ext (Cslib.Radix.bitRev_involutive (lt_of_lt_of_eq k.isLt hh)) }
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact (Fintype.sum_equiv e (fun k => P j (e k) * z (e k)) (fun i => P j i * z i)
    fun _ => rfl).symm

/-- Computable homomorphic `SlotToCoeff` FFT: applies stages `F_{m - 2}, ..., F_0` via
`fftStageEval` to `ctLo` and `ctHi`, sums the results, and materializes the output. -/
@[expose] def slotToCoeffFFT {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  materializeCiphertext
    (fftStageEval b rotPow (List.finRange (m - 1)).reverse diagLo ctLo +
      fftStageEval b rotPow (List.finRange (m - 1)).reverse diagHi ctHi)

/-- Phase and canonical-embedding error bound for `slotToCoeffFFT` (`2 ≤ m`, so stage `0` exists
to carry `iRoot m hm` for `U₁`): requires rotation keys only on `k ∈ fftStageDiags m st` and
approximates `Δ_in * Δ_d ^ (m - 1) * (U₀ *ᵥ zLo' + U₁ *ᵥ zHi')` on the bit-reversed inputs. -/
theorem slotToCoeffFFT_phase_and_error_le {m q : ℕ} (hm : 2 ≤ m) [NeZero q] (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hq : q ≤ 2 ^ (ks.ℓ * ks.b))
    (hrk : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
      ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound)
    (diagLo diagHi : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    {Δ_in Δ_d B_lo B_hi E_lo E_hi ε_diag : ℝ}
    (hΔ_in : 0 ≤ Δ_in) (hΔ_d : 0 ≤ Δ_d)
    (happroxLo : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo st k) j -
        (Δ_d : ℂ) * fftStageMat m st j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi st k) j -
        (Δ_d : ℂ) *
          (if st.val = 0 then iRoot m (by omega) • fftStageMat m st else fftStageMat m st)
          j (j + k)‖ ≤ ε_diag)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (vLo vHi : Negacyclic ℤ (2 ^ m))
    (zLo zHi : Fin (2 ^ m / 2) → ℂ)
    (hphLo : ctLo.phase s = castPoly vLo) (hphHi : ctHi.phase s = castPoly vHi)
    (hzLo : ∀ j, ‖zLo j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi j‖ ≤ B_hi)
    (hEinLo : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vLo j - (Δ_in : ℂ) * zLo j‖ ≤ E_lo)
    (hEinHi : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vHi j - (Δ_in : ℂ) * zHi j‖ ≤ E_hi) :
    let hd := pow_ne_zero m two_ne_zero
    let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
      z ⟨Cslib.Radix.bitRev (m - 1) k.val,
        lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
          (match m, hm with
          | r + 2, _ => by simp [pow_succ'] : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (slotToCoeffFFT ks.b rotPow diagLo diagHi ctLo ctHi).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j -
            ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) *
              ((slotToCoeffMat m false).mulVec (br zLo) +
                (slotToCoeffMat m true).mulVec (br zHi)) j‖ ≤
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
            fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1) := by
  intro hd br
  have hm1 : 1 ≤ m := by omega
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm1 two_pos
  let stages := (List.finRange (m - 1)).reverse
  let MHi st := if st.val = 0 then iRoot m hm1 • fftStageMat m st else fftStageMat m st
  obtain ⟨oLo, hoLo, hbLo⟩ := fftStageEval_phase_and_error_le ks s rotPow stages
    (fun _ => NeZero.pos q) (fun _ => hq) (fun st _ => hrk st) diagLo (fftStageMat m)
    (fun _ => hΔ_in) (fun _ => hΔ_d) (fun st _ => fftStageMat_eq_zero_of_notMem_diags m st)
    (fun st _ j => (fftStageMat_row_l1_eq_two m st j).le) (fun st _ => happroxLo st)
    ctLo vLo zLo hphLo (fun _ => hzLo) hEinLo
  obtain ⟨oHi, hoHi, hbHi⟩ := fftStageEval_phase_and_error_le ks s rotPow stages
    (fun _ => NeZero.pos q) (fun _ => hq) (fun st _ => hrk st) diagHi MHi
    (fun _ => hΔ_in) (fun _ => hΔ_d)
    (fun st _ j k hk => by
      dsimp only [MHi]
      split_ifs <;> simp [fftStageMat_eq_zero_of_notMem_diags m st j k hk])
    (fun st _ j => by
      dsimp only [MHi]
      split_ifs <;> simp [Matrix.smul_apply, norm_iRoot hm1, fftStageMat_row_l1_eq_two])
    (fun st _ => happroxHi st) ctHi vHi zHi hphHi (fun _ => hzHi) hEinHi
  have hU0 (z : Fin (2 ^ m / 2) → ℂ) :
      (slotToCoeffMat m false).mulVec (br z) = (fftStageProd m).mulVec z := by
    funext j
    rw [mulVec_bitRev_eq hm1]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, br]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinv := Cslib.Radix.bitRev_involutive (lt_of_lt_of_eq k.isLt hh)
    rw [slotToCoeffMat_false_eq_fftStageProd hm1 j
      ⟨Cslib.Radix.bitRev (m - 1) k.val, lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _) hh.symm⟩]
    simp only [hinv]
  have hU1 : (slotToCoeffMat m true).mulVec (br zHi) =
      (iRoot m hm1 • fftStageProd m).mulVec zHi := by
    rw [slotToCoeffMat_true_eq_iRoot_smul hm1, Matrix.smul_mulVec, hU0, Matrix.smul_mulVec]
  have hprod_hi : stages.reverse.foldl (fun acc st => acc * MHi st) 1 =
      iRoot m hm1 • fftStageProd m := by
    simp only [stages, List.reverse_reverse, fftStageProd]
    exact foldl_smul_head (by omega) (iRoot m hm1) (fftStageMat m)
  refine ⟨oLo + oHi, ?_, fun j => ?_⟩
  · rw [slotToCoeffFFT, materializeCiphertext_eq, Ciphertext.phase_add, hoLo, hoHi, ← map_add]
  · have h1 := hbLo j
    have h2 := hbHi j
    rw [show stages.length = m - 1 by simp [stages],
      show stages.reverse.foldl (fun acc st => acc * fftStageMat m st) 1 = fftStageProd m by
        simp [stages, fftStageProd], ← hU0] at h1
    rw [show stages.length = m - 1 by simp [stages], hprod_hi, ← hU1] at h2
    simp only [map_add, Pi.add_apply]
    have hsplit : embedInt hd oLo j + embedInt hd oHi j -
        ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) *
          ((slotToCoeffMat m false).mulVec (br zLo) j + (slotToCoeffMat m true).mulVec (br zHi) j) =
        (embedInt hd oLo j - ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) *
          (slotToCoeffMat m false).mulVec (br zLo) j) +
        (embedInt hd oHi j - ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) *
          (slotToCoeffMat m true).mulVec (br zHi) j) := by ring
    exact hsplit ▸ (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Computable homomorphic `CoeffToSlot` FFT (one half): applies stages `F_0ᴴ, ..., F_{m - 2}ᴴ`
via `fftStageEval`, adds the slotwise complex conjugate via `conjugate`, and materializes the
output. -/
@[expose] def coeffToSlotHalfFFT {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) (ck : KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let u := fftStageEval b rotPow (List.finRange (m - 1)) diagPt ct
  materializeCiphertext (u + conjugate (pow_ne_zero m two_ne_zero) b ℓ ck u)

private theorem norm_add_star_sub_real_mul_le (u e z : ℂ) {Δ E B : ℝ}
    (hu : ‖u - (Δ : ℂ) * z‖ ≤ E) (he : ‖e‖ ≤ B) :
    ‖u + (star u + e) - (Δ : ℂ) * (z + star z)‖ ≤ 2 * E + B := by
  have hΔstar : star ((Δ : ℂ) * z) = (Δ : ℂ) * star z := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  rw [show u + (star u + e) - (Δ : ℂ) * (z + star z) =
      (u - (Δ : ℂ) * z) + star (u - (Δ : ℂ) * z) + e by
    rw [star_sub, hΔstar]
    ring]
  linarith [norm_add_le ((u - (Δ : ℂ) * z) + star (u - (Δ : ℂ) * z)) e,
    norm_add_le (u - (Δ : ℂ) * z) (star (u - (Δ : ℂ) * z)), norm_star (u - (Δ : ℂ) * z)]

/-- Phase and canonical-embedding error bound for `coeffToSlotHalfFFT`: requires rotation keys only
on `k ∈ fftStageDiags m st`, guards scale/message bounds on `1 < m →`, and approximates
`Δ_in * Δ_d ^ (m - 1) * (2 ^ m) * (halfCoeffs hi msg ∘ bitRev (m - 1))` (`hi = true` requires
`2 ≤ m` so stage `m - 2` exists to carry `-iRoot m hm`). -/
theorem coeffToSlotHalfFFT_phase_and_error_le {m q : ℕ} (hm : 1 ≤ m) [NeZero q] (hi : Bool)
    (hhi : hi = true → 2 ≤ m) (ks : KeySwitchSpec) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
      ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    {Δ_in Δ_d B_msg E_in ε_diag : ℝ}
    (hΔ_in : 1 < m → 0 ≤ Δ_in) (hΔ_d : 1 < m → 0 ≤ Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * (if hi ∧ st.val = m - 2 then (-iRoot m hm) • (fftStageMat m st).conjTranspose
          else (fftStageMat m st).conjTranspose) j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (msg : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmsg : 1 < m → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hEin : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
      (Δ_in : ℂ) * embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ E_in) :
    let hd := pow_ne_zero m two_ne_zero
    let dR : ℝ := (2 ^ m : ℕ)
    let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
    let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (coeffToSlotHalfFFT ks.b rotPow ck diagPt ct).phase s = castPoly v_out ∧
      ∀ k : Fin (2 ^ m / 2),
        ‖embedInt hd v_out k -
            ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * ((2 ^ m : ℕ) : ℂ) *
              halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
                ⟨Cslib.Radix.bitRev (m - 1) k.val,
                  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
                    (match m, hm with
                    | r + 1, _ => by simp [pow_succ'] : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩‖ ≤
          2 * E_fft + B_ks := by
  intro hd dR B_ks E_fft
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  let stages := List.finRange (m - 1)
  have hgt : stages ≠ [] → 1 < m := fun h => by
    by_contra hle
    simp [stages, show m - 1 = 0 by omega] at h
  let MC st := if hi ∧ st.val = m - 2 then (-iRoot m hm) • (fftStageMat m st).conjTranspose
    else (fftStageMat m st).conjTranspose
  obtain ⟨v_u, hph_u, hb_u⟩ := fftStageEval_phase_and_error_le ks s rotPow stages
    (fun _ => NeZero.pos q) (fun _ => hck.1) (fun st _ => hrk st) diagPt MC
    (fun h => hΔ_in (hgt h)) (fun h => hΔ_d (hgt h))
    (fun st _ j k hk => by
      dsimp only [MC]
      split_ifs
      · dsimp only [Matrix.smul_apply]
        rw [fftStageMat_conjTranspose_eq_zero_of_notMem_diags m st j k hk, smul_zero]
      · exact fftStageMat_conjTranspose_eq_zero_of_notMem_diags m st j k hk)
    (fun st _ j => by
      dsimp only [MC]
      split_ifs
      · simpa only [Matrix.smul_apply, norm_smul, norm_neg, norm_iRoot hm, one_mul] using
          (fftStageMat_conjTranspose_row_l1_eq_two m st j).le
      · exact (fftStageMat_conjTranspose_row_l1_eq_two m st j).le)
    (fun st _ => happrox st) ct v (embedInt hd msg) hph (fun h => hmsg (hgt h)) hEin
  obtain ⟨e_c, hph_c, herr_c⟩ := conjugate_phase_and_error_le hd ks s ck hck
    (fftStageEval ks.b rotPow stages diagPt ct) v_u 0 (B := 0)
    (by simpa only [add_zero] using hph_u) (fun _ => by simp)
  have hprod_c : stages.reverse.foldl (fun acc st => acc * MC st) 1 =
      (if hi then -iRoot m hm else 1) • fftStageConjProd m := by
    cases hi
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_smul, MC, stages, fftStageConjProd]
    · have h2 := hhi rfl
      simp only [↓reduceIte, stages, fftStageConjProd]
      simpa [MC, show m - 1 - 1 = m - 2 by omega] using
        foldl_smul_last (by omega) (-iRoot m hm) (fun st => (fftStageMat m st).conjTranspose)
  refine ⟨v_u + (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one hd) v_u + e_c),
    by rw [coeffToSlotHalfFFT, materializeCiphertext_eq, Ciphertext.phase_add, hph_u, hph_c,
      ← map_add], fun k => ?_⟩
  let br : Fin (2 ^ m / 2) :=
    ⟨Cslib.Radix.bitRev (m - 1) k.val, lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _) hh.symm⟩
  have hbu := hb_u k
  rw [show stages.length = m - 1 by simp [stages], hprod_c, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at hbu
  have hbc := herr_c k
  rw [zero_add] at hbc
  set Δ := Δ_in * Δ_d ^ (m - 1)
  set z := (if hi then -iRoot m hm else 1) * (fftStageConjProd m).mulVec (embedInt hd msg) k
  have htgt : z + star z =
      ((2 ^ m : ℕ) : ℂ) * halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) br := by
    have hinv := coeffToSlot_canonicalEmbedReal_fft hm hi (mapPoly (Int.castRingHom ℝ) msg) br
    have hbr_inv := Cslib.Radix.bitRev_involutive (lt_of_lt_of_eq k.isLt hh)
    rwa [show (⟨Cslib.Radix.bitRev (m - 1) br.val,
        lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _) hh.symm⟩ : Fin (2 ^ m / 2)) = k from
        Fin.ext hbr_inv, ← embedInt_eq_canonicalEmbedReal] at hinv
  change ‖embedInt hd (v_u + (galoisAutomorph _ _ v_u + e_c)) k -
    (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) br‖ ≤ _
  simp only [map_add, Pi.add_apply, embedInt_automorph_neg_one]
  rw [mul_assoc, ← htgt]
  exact norm_add_star_sub_real_mul_le _ _ _ hbu hbc

/-! ### 5. Non-Degenerate (`m = 3`) and Ciphertext/Boundary (`m = 1, 2`) Witnesses -/

private theorem witKeyOne_isKSK (m : ℕ) (k : ℕ) (hk : Odd k) :
    IsKSK 1 (0 : Negacyclic (ZMod (2 ^ 50)) (2 ^ m))
      (galoisAutomorph k hk 0) (⟨fun _ => ⟨0, castPoly 1⟩⟩ : KeySwitchKey (2 ^ m) (2 ^ 50) 50)
      (fun _ => 1) := fun _ => by
  simp [Ciphertext.phase]

private theorem witOne_coeffs_le (m : ℕ) (_ : Fin 50) (i : Fin (2 ^ m)) :
    |((1 : Negacyclic ℤ (2 ^ m))).coeffs i| ≤ (1 : ℕ) := by
  exact_mod_cast Negacyclic.abs_one_coeffs_le i

-- W1: Non-degenerate `m = 3` (`d = 8, h = 4`, `2` butterfly stages) witness checking exact
-- matrix factorization, cyclic-diagonal cardinalities (`2` at stage `0`, `3` at stage `1`),
-- and homomorphic FFT error bounds strictly below `Δ_out` / `4 * Δ_out` with consistent
-- `q = 2 ^ 55 = 2 ^ (ℓ * b)` and nonzero `B_ksk = 1`, `E_in = 4`, and `ε_diag = 4`.
private example :
    let ks : KeySwitchSpec := ⟨1, 55, 1⟩
    let s0 : Fin 2 := ⟨0, by decide⟩
    let s1 : Fin 2 := ⟨1, by decide⟩
    (∀ j k : Fin 4, slotToCoeffMat 3 false j k =
      fftStageProd 3 j ⟨Cslib.Radix.bitRev 2 k.val, by
        have := Cslib.Radix.bitRev_lt 2 k.val
        omega⟩) ∧
    (fftStageDiags 3 s0).card = 2 ∧
    (fftStageDiags 3 s1).card = 3 ∧
    2 * ((100000 : ℝ) * 100000 ^ 2 +
      fftStageErr 3 ks.b ks.ℓ ks.noiseBound 100000 100000 1 4 4 2) < (2 ^ 55 : ℝ) ∧
    fftStageErr 3 ks.b ks.ℓ ks.noiseBound 100000 100000 1 4 4 2 <
      (100000 : ℝ) * 100000 ^ 2 ∧
    2 * fftStageErr 3 ks.b ks.ℓ ks.noiseBound 100000 100000 1 4 4 2 +
      (8 : ℝ) * 55 * 8 * 1 * 1 < (100000 : ℝ) * 100000 ^ 2 * 4 := by
  refine ⟨slotToCoeffMat_false_eq_fftStageProd (m := 3) (by decide), by simp [fftStageDiags],
    by simp [fftStageDiags], ?_, ?_, ?_⟩ <;> norm_num [fftStageErr]

-- W2a: Concrete `m = 2` (`d = 4, h = 2, q = 2 ^ 50, ks = ⟨1, 50, 1⟩`) ciphertext witness invoking
-- `slotToCoeffFFT_phase_and_error_le` with `CKKS.encode` diagonals, nonzero `B_ksk = 1`, sparse
-- rotation keys, and `2 * (Δ_out + err) < q`.
private example :
    let ks : KeySwitchSpec := ⟨1, 50, 1⟩
    let Δ : ℝ := 100000
    let hd := pow_ne_zero 2 two_ne_zero
    let s : Negacyclic (ZMod (2 ^ 50)) 4 := 0
    let rotPow : Fin 2 → KeySwitchKey 4 (2 ^ 50) 50 := fun _ => ⟨fun _ => ⟨0, castPoly 1⟩⟩
    let diagLo (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j => fftStageMat 2 st j (j + k)
    let diagHi (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j =>
        (if st.val = 0 then iRoot 2 (by decide) • fftStageMat 2 st else fftStageMat 2 st) j (j + k)
    let z : Fin 2 → ℂ := fun _ => 1
    let v := encode (m := 2) (by decide) Δ z
    let ct : Ciphertext 4 (2 ^ 50) := ⟨0, castPoly v⟩
    let E := fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 1 2 2 1
    2 * (Δ * Δ + (E + E)) < (2 ^ 50 : ℝ) ∧ E + E < Δ * Δ ∧
      ∃ v_out : Negacyclic ℤ 4,
        (slotToCoeffFFT (m := 2) ks.b rotPow diagLo diagHi ct ct).phase s = castPoly v_out ∧
        ∀ j : Fin 2,
          ‖embedInt hd v_out j - ((Δ * Δ : ℝ) : ℂ) *
              ((slotToCoeffMat 2 false).mulVec (fun k => z ⟨Cslib.Radix.bitRev 1 k.val,
                  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val) (by decide)⟩) +
                (slotToCoeffMat 2 true).mulVec (fun k => z ⟨Cslib.Radix.bitRev 1 k.val,
                  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val) (by decide)⟩)) j‖ ≤ E + E := by
  intro ks Δ hd s rotPow diagLo diagHi z v ct E
  have hbound := slotToCoeffFFT_phase_and_error_le (le_refl 2) ks s rotPow (by norm_num)
    (fun _ _ _ => ⟨fun _ => 1, witKeyOne_isKSK 2 _ (Odd.pow odd_five), witOne_coeffs_le 2⟩)
    diagLo diagHi (Δ_in := Δ) (Δ_d := Δ) (B_lo := 1) (B_hi := 1) (E_lo := 2) (E_hi := 2)
    (ε_diag := 2) (by norm_num [Δ]) (by norm_num [Δ])
    (fun st k _ j => by
      simpa [diagLo] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ
        (fun j => fftStageMat 2 st j (j + k)) j).trans_eq (by norm_num))
    (fun st k _ j => by
      simpa [diagHi] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ
        (fun j => (if st.val = 0 then iRoot 2 (by decide) • fftStageMat 2 st
          else fftStageMat 2 st) j (j + k)) j).trans_eq (by norm_num))
    ct ct v v z z (by simp [ct, s, Ciphertext.phase]) (by simp [ct, s, Ciphertext.phase])
    (fun _ => by simp [z]) (fun _ => by simp [z])
    (fun j => by
      simpa [v] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ z j).trans_eq
        (by norm_num))
    (fun j => by
      simpa [v] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ z j).trans_eq
        (by norm_num))
  refine ⟨by norm_num [E, ks, Δ, fftStageErr], by norm_num [E, ks, Δ, fftStageErr], ?_⟩
  simpa [E, Δ] using hbound

-- W2b: Concrete `coeffToSlotHalfFFT_phase_and_error_le` witnesses at `m = 2, hi = true` (with
-- `CKKS.encode` diagonals, nonzero `B_ksk = 1`, `2 * (4 * Δ_out + err) < 2 ^ 50`) and at `m = 1,
-- hi = false` (arbitrary `rotPow` and negative `Δ_in = Δ_d = -1`, exercising `1 < m →`).
private example (rotPow₁ : Fin (2 ^ 1 / 2) → KeySwitchKey 2 (2 ^ 50) 50) :
    let ks : KeySwitchSpec := ⟨1, 50, 1⟩
    let Δ : ℝ := 100000
    let s : Negacyclic (ZMod (2 ^ 50)) 4 := 0
    let rk : KeySwitchKey 4 (2 ^ 50) 50 := ⟨fun _ => ⟨0, castPoly 1⟩⟩
    let rk₁ : KeySwitchKey 2 (2 ^ 50) 50 := ⟨fun _ => ⟨0, castPoly 1⟩⟩
    let rotPow : Fin 2 → KeySwitchKey 4 (2 ^ 50) 50 := fun _ => rk
    let diagPt (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j =>
        (if true ∧ st.val = 0 then (-iRoot 2 (by decide)) • (fftStageMat 2 st).conjTranspose
          else (fftStageMat 2 st).conjTranspose) j (j + k)
    let msg : Negacyclic ℤ 4 := 1
    let v := encode (m := 2) (by decide) Δ (embedInt (pow_ne_zero 2 two_ne_zero) msg)
    let ct : Ciphertext 4 (2 ^ 50) := ⟨0, castPoly v⟩
    let E := 2 * fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 1 2 2 1 + (4 : ℝ) * 50 * 4 * 1 * 1
    2 * (4 * Δ * Δ + E) < (2 ^ 50 : ℝ) ∧ E < 4 * Δ * Δ ∧
      (∃ v_out : Negacyclic ℤ 4,
        (coeffToSlotHalfFFT (m := 2) ks.b rotPow rk diagPt ct).phase s =
          castPoly v_out ∧
        ∀ k : Fin 2,
          ‖embedInt (pow_ne_zero 2 two_ne_zero) v_out k -
              ((Δ * Δ : ℝ) : ℂ) * (4 : ℂ) *
                halfCoeffs true (mapPoly (Int.castRingHom ℝ) msg)
                  ⟨Cslib.Radix.bitRev 1 k.val,
                    lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val)
                      (show 2 ^ 1 = 2 ^ 2 / 2 by decide)⟩‖ ≤ E) ∧
      (∃ v₁ : Negacyclic ℤ 2,
        (coeffToSlotHalfFFT (m := 1) ks.b rotPow₁ rk₁ Fin.elim0
          (⟨0, castPoly 1⟩ : Ciphertext 2 (2 ^ 50))).phase 0 = castPoly v₁ ∧
        ∀ k : Fin (2 ^ 1 / 2),
          ‖embedInt (pow_ne_zero 1 two_ne_zero) v₁ k -
              ((-1 : ℝ) : ℂ) * (2 : ℂ) *
                halfCoeffs false (mapPoly (Int.castRingHom ℝ) (1 : Negacyclic ℤ 2))
                  ⟨Cslib.Radix.bitRev 0 k.val,
                    lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 0 k.val)
                      (show 2 ^ 0 = 2 ^ 1 / 2 by decide)⟩‖ ≤
            2 * 2 + (2 : ℝ) * 50 * 2 * 1 * 1) := by
  intro ks Δ s rk rk₁ rotPow diagPt msg v ct E
  have h2 := coeffToSlotHalfFFT_phase_and_error_le (m := 2) (by decide) true (fun _ => le_refl 2)
    ks s rotPow rk
    (fun _ _ _ => ⟨fun _ => 1, witKeyOne_isKSK 2 _ (Odd.pow odd_five), witOne_coeffs_le 2⟩)
    ⟨by norm_num, fun _ => 1, witKeyOne_isKSK 2 _ (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero)),
      witOne_coeffs_le 2⟩
    diagPt (Δ_in := Δ) (Δ_d := Δ) (B_msg := 1) (E_in := 2) (ε_diag := 2)
    (fun _ => by norm_num [Δ]) (fun _ => by norm_num [Δ])
    (fun st k _ j => by
      simpa [diagPt] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ
        (fun j => (if true ∧ st.val = 0 then
            (-iRoot 2 (by decide)) • (fftStageMat 2 st).conjTranspose
          else (fftStageMat 2 st).conjTranspose) j (j + k)) j).trans_eq (by norm_num))
    ct v msg (by simp [ct, s, Ciphertext.phase]) (fun _ _ => by simp [msg])
    (fun j => by
      simpa [v] using (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ
        (embedInt (pow_ne_zero 2 two_ne_zero) msg) j).trans_eq (by norm_num))
  have h1 := coeffToSlotHalfFFT_phase_and_error_le (m := 1) (le_refl 1) false (by decide)
    ks (0 : Negacyclic (ZMod (2 ^ 50)) 2) rotPow₁ rk₁ (fun st => st.elim0)
    ⟨by norm_num, fun _ => 1, witKeyOne_isKSK 1 _ (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero)),
      witOne_coeffs_le 1⟩
    Fin.elim0 (Δ_in := -1) (Δ_d := -1) (B_msg := 0) (E_in := 2) (ε_diag := 0)
    (by decide) (by decide) (fun st => st.elim0)
    ⟨0, castPoly 1⟩ 1 1 (by simp [Ciphertext.phase]) (by decide)
    (fun j => by norm_num)
  exact ⟨by norm_num [E, ks, Δ, fftStageErr], by norm_num [E, ks, Δ, fftStageErr],
    by simpa [E, Δ, ks] using h2, by simpa [ks, fftStageErr] using h1⟩

end Cslib.Crypto.RLWE.CKKS
