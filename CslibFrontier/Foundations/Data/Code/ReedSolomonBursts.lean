/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BurstPacking
public import CslibFrontier.Foundations.Data.Code.ErrorCorrection
public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Probability.BinaryEntropy
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Correcting several bursts

An error pattern is specified by all positions where the received word differs from the
transmitted one. Intervals may overlap, contain correct bits, or extend past the word's end.
For binary words this is exactly the support condition on the additive error vector.

## Main definitions

* `Cslib.Code.BurstErrors` covers discrepancies with at most `s` windows of width `t`.
* `Cslib.Code.CorrectsBursts` asserts uniqueness given any such received word.

## Main results

* `Cslib.Code.CorrectsErrors.correctsBursts` bounds the total number of errors.
* `Cslib.Code.exists_correctsBursts_of_quarter` applies the Gilbert–Varshamov bound.
* `Cslib.Code.exists_correctsBursts_of_reedSolomon` counts damaged field symbols.
* `Cslib.Code.eventually_exists_correctsBursts` approaches half the redundancy for long bursts.

## References

* [GuruswamiRudraSudan2025, Exercise 5.16, p. 107]
-/

public section

namespace Cslib.Code

open Finset

variable {A : Type*} {s t n b k N : ℕ}

/-- All disagreements lie in at most `s` intervals of width `t`. Unused intervals may
start beyond the end of the word. -/
@[expose] def BurstErrors (s t : ℕ) (y x : Fin n → A) : Prop :=
  ∃ a : Fin s → ℕ, ∀ i, y i ≠ x i → ∃ j, i.val ∈ Set.Ico (a j) (a j + t)

/-- A received word with at most `s` bursts of width `t` determines its codeword uniquely. -/
@[expose] def CorrectsBursts (C : Set (Fin n → A)) (s t : ℕ) : Prop :=
  ∀ x ∈ C, ∀ z ∈ C, ∀ y, BurstErrors s t y x → BurstErrors s t y z → x = z

/-- For one interval the discrepancy condition agrees with the single-burst predicate
on the additive error vector. -/
theorem burstErrors_one_iff [AddGroup A] {x y : Fin n → A} :
    BurstErrors 1 t y x ↔ IsNonwrappingBurst t (y - x) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a 0, fun i hi => sub_eq_zero.mpr ?_⟩
    by_contra h
    obtain ⟨j, hj⟩ := ha i h
    exact hi ((Subsingleton.elim j 0) ▸ hj)
  · rintro ⟨a, ha⟩
    refine ⟨fun _ => a, fun i hi => ⟨0, ?_⟩⟩
    exact of_not_not fun h => hi (sub_eq_zero.mp (ha i h))

private theorem card_window_cover {d : Finset (Fin n)} {a : Fin s → ℕ}
    (h : ∀ i ∈ d, ∃ j, i.val ∈ Set.Ico (a j) (a j + t)) : #d ≤ s * t := by
  let I (j : Fin s) := Ico (a j) (a j + t)
  calc
    #d ≤ #(univ.biUnion I) := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i hi
      obtain ⟨j, hj⟩ := h i hi
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_Ico.mpr hj⟩
    _ ≤ s * t := by
      simpa using card_biUnion_le_card_mul univ I t (by simp [I])

/-- Correcting `s * t` arbitrary errors suffices for `s` bursts of length `t`
[GuruswamiRudraSudan2025, Exercise 5.16(1)]. -/
theorem CorrectsErrors.correctsBursts [DecidableEq A] {C : Set (Fin n → A)}
    (h : CorrectsErrors C (s * t)) : CorrectsBursts C s t := by
  obtain ⟨D, hD⟩ := correctsErrors_iff_exists_decoder.mp h
  intro x hx z hz y hxy hzy
  have hdec (c : C) (hc : BurstErrors s t y c.val) : D y = c := by
    obtain ⟨a, ha⟩ := hc
    apply hD
    rw [hammingDist_comm, hammingDist]
    exact card_window_cover (a := a) fun i hi => ha i (mem_filter.mp hi).2
  exact congrArg Subtype.val ((hdec ⟨x, hx⟩ hxy).symm.trans (hdec ⟨z, hz⟩ hzy))

open Cslib.Probability Real in
/-- Binary codes of rate at least `4 ε²` correct any collection of bursts of total length
at most `(1/4 - ε)n` [GuruswamiRudraSudan2025, Exercise 5.16(1)]. -/
theorem exists_correctsBursts_of_quarter (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ C : Set (Fin n → ZMod 2), 4 * ε ^ 2 ≤ rate C ∧
      ∀ s t : ℕ, (s : ℝ) * t ≤ (1 / 4 - ε) * n → CorrectsBursts C s t := by
  let θ := 1 / 2 - 2 * ε
  have hθ : θ ∈ Set.Icc 0 (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) := by
    norm_num [Set.mem_Icc, θ, ZMod.card]
    constructor <;> linarith
  have he := binaryEntropy_le_one_sub_sq_div_four hθ.1 (by dsimp [θ]; linarith)
  have hr : 4 * ε ^ 2 ≤ 1 - binaryEntropy θ := by dsimp [θ] at *; nlinarith
  let d := ⌈(n : ℝ) * (4 * ε ^ 2)⌉₊
  obtain ⟨C, hC, hd⟩ := exists_linearCode_of_le_entropyRate (ZMod 2) (k := d) (n := n)
    hθ (by
      rw [ZMod.card, qaryEntropy_two, Nat.cast_ofNat]
      exact (Nat.ceil_lt_add_one (by positivity)).trans_le
        (add_le_add_left (mul_le_mul_of_nonneg_left hr (by positivity)) _))
  refine ⟨C, ?_, fun s t hst => CorrectsErrors.correctsBursts ?_⟩
  · rw [rate_linearCode_eq_finrank_div_card (by simpa), hC, Fintype.card_fin,
      le_div_iff₀ (by positivity), mul_comm]
    exact Nat.le_ceil _
  · apply (correctsErrors_iff ⟨0, C.zero_mem⟩).mpr
    refine lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_floor ?_)) hd
    push_cast
    dsimp only [θ]
    linarith

private theorem block_window (hb : 0 < b) {a i j : ℕ} (hj : j < b)
    (h : j + b * i ∈ Set.Ico a (a + t)) :
    i ∈ Set.Ico (a / b) (a / b + (t / b + 2)) := by
  obtain ⟨ha, ht⟩ := h
  constructor
  · have hlt : a / b < i + 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by
      rw [Nat.add_mul, one_mul, mul_comm i]
      omega)
    omega
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le b)
    rw [Nat.add_mul, Nat.add_mul, mul_comm i]
    have := Nat.lt_div_mul_add (a := a) hb
    have := Nat.lt_div_mul_add (a := t) hb
    omega

private theorem folded_distance {F : Type*} [DecidableEq F] (hb : 0 < b)
    (u : Fin N × Fin b → Fin n) (hu : ∀ i j, (u (i, j)).val = j.val + b * i.val)
    (e : F ≃ (Fin b → ZMod 2)) {x y : Fin n → ZMod 2} {c : Fin N → F}
    (hx : ∀ i j, x (u (i, j)) = e (c i) j) (h : BurstErrors s t y x) :
    hammingDist (fun i => e.symm (fun j => y (u (i, j)))) c ≤ s * (t / b + 2) := by
  obtain ⟨a, ha⟩ := h
  apply card_window_cover (a := fun j => a j / b)
  intro i hi
  have hne := (mem_filter.mp hi).2
  obtain ⟨j, hj⟩ : ∃ j, y (u (i, j)) ≠ x (u (i, j)) := by
    by_contra! h
    exact hne ((congrArg e.symm (funext fun j => (h j).trans (hx i j))).trans
      (e.symm_apply_apply _))
  obtain ⟨l, hl⟩ := ha _ hj
  rw [hu] at hl
  exact ⟨l, block_window hb j.isLt hl⟩

/-- Flattening a length-`N` Reed–Solomon code over the field of size `2^b` and padding
to `n` bits. Each burst corrupts at most `t / b + 2` symbols, including both endpoints
[GuruswamiRudraSudan2025, Exercise 5.16(2)]. -/
theorem exists_correctsBursts_of_reedSolomon (hb : 0 < b) (hn : N * b ≤ n)
    (hN : N ≤ 2 ^ b) (hk : k ≤ N) :
    ∃ C : Set (Fin n → ZMod 2), rate C = (k : ℝ) * b / n ∧
      ∀ s t : ℕ, 2 * (s * (t / b + 2)) + k ≤ N → CorrectsBursts C s t := by
  classical
  let F := GaloisField 2 b
  let := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ b := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 b hb.ne'
  let e : F ≃ (Fin b → ZMod 2) := Fintype.equivOfCardEq (by
    rw [hF, Fintype.card_fun, Fintype.card_fin, ZMod.card])
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card F by simpa [hF])
  let u (x : Fin N × Fin b) := Fin.castLE hn (finProdFinEquiv x)
  have hu : Function.Injective u := (Fin.castLE_injective hn).comp finProdFinEquiv.injective
  let enc (c : Fin N → F) := Function.extend u
    (fun x => e (c x.1) x.2) (fun _ => (0 : ZMod 2))
  have henc (c : Fin N → F) (i : Fin N) (j : Fin b) : enc c (u (i, j)) = e (c i) j :=
    hu.extend_apply _ _ _
  refine ⟨enc '' (reedSolomon α k : Set (Fin N → F)), ?_, ?_⟩
  · have hinj : Function.Injective enc := by
      intro c d h
      exact funext fun i => e.injective (funext fun j => by rw [← henc, ← henc, h])
    have hcard : Nat.card (reedSolomon α k : Set (Fin N → F)) = 2 ^ (k * b) := by
      change Nat.card (reedSolomon α k) = _
      rw [card_linearCode_eq_pow_finrank, finrank_reedSolomon α.injective (by simpa), hF,
        ← pow_mul, mul_comm]
    rw [rate, Nat.card_image_of_injOn hinj.injOn, hcard, ZMod.card, Fintype.card_fin,
      Nat.cast_pow, Real.logb_self_pow (by norm_num) (by norm_num), Nat.cast_mul]
  · intro s t huniq
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy hz
    exact congrArg enc (eq_of_hammingDist_le_reedSolomon α.injective
      (e := s * (t / b + 2)) (by simpa) hc hd
      (folded_distance hb u (fun _ _ => rfl) e (henc c) hy)
      (folded_distance hb u (fun _ _ => rfl) e (henc d) hz))

private theorem burst_budget {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hb : 0 < b)
    (hbn : 4 * (b : ℝ) ≤ ε * n) (hk : (k : ℝ) * b ≤ R * n + b)
    (ht : 4 * (b : ℝ) ≤ ε * t) (hst : 2 * (s : ℝ) * t ≤ (1 - R - ε) * n) :
    2 * (s * (t / b + 2)) + k ≤ n / b := by
  have hst' : 2 * (s : ℝ) * t ≤ n := by
    apply hst.trans
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hb' : 4 * (s : ℝ) * b ≤ ε * n / 2 := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_left hst' hε.le]
  have ht' : (↑(t / b) : ℝ) * b ≤ t := by exact_mod_cast Nat.div_mul_le_self t b
  apply (Nat.le_div_iff_mul_le hb).mpr
  suffices (2 * ((s : ℝ) * (↑(t / b) + 2)) + k) * b ≤ n by exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) s)]

open Filter Real in
/-- For every target rate `R` and positive slack `ε`, all sufficiently large lengths admit
binary codes of rate at least `R` correcting the indicated bursts simultaneously
[GuruswamiRudraSudan2025, Exercise 5.16(2)]. Taking `R = ε` gives fraction `1/2 - ε`. -/
theorem eventually_exists_correctsBursts {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hRε : R + ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Set (Fin n → ZMod 2), R ≤ rate C ∧
      ∀ s t : ℕ, 4 * (Nat.clog 2 n : ℝ) ≤ ε * t →
        (s : ℝ) * t ≤ (1 - R - ε) / 2 * n → CorrectsBursts C s t := by
  have hsmall := (isLittleO_logb_id_atTop (b := 2)).bound (show 0 < ε / 8 by positivity)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually hsmall,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / ε))] with n hn hs hn'
  let b := Nat.clog 2 n
  have hb : 0 < b := Nat.clog_pos (by decide) hn
  have hbn : 4 * (b : ℝ) ≤ ε * n := by
    have hlog : 0 ≤ logb 2 n := logb_nonneg (by norm_num) (by exact_mod_cast hn.le)
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hlog, Nat.abs_cast] at hs
    have hceil : (b : ℝ) < logb 2 n + 1 := by
      unfold b
      rw [← natCeil_logb_natCast, Nat.cast_ofNat]
      exact Nat.ceil_lt_add_one hlog
    linarith [(div_le_iff₀ hε).mp hn']
  let k := ⌈R * n / b⌉₊
  have hk : (k : ℝ) * b ≤ R * n + b := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R * n / b by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h
    unfold k
    linarith
  have hkn : k ≤ n / b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    suffices (k : ℝ) * b ≤ n by exact_mod_cast this
    linarith [mul_le_mul_of_nonneg_right hRε (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨C, hrate, hC⟩ := exists_correctsBursts_of_reedSolomon hb (Nat.div_mul_le_self n b)
    ((Nat.div_le_self n b).trans (Nat.le_pow_clog (by decide) n)) hkn
  refine ⟨C, ?_, fun s t ht hst => hC s t (burst_budget hR.le hε hb hbn hk ht (by linarith))⟩
  rw [hrate, le_div_iff₀ (by positivity), ← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

-- Two eight-bit bursts can cross symbol boundaries. Padding one extra bit
-- still gives the promised length and rate.
private example :
    ∃ C : Set (Fin 129 → ZMod 2), rate C = 32 / 129 ∧ CorrectsBursts C 2 8 := by
  obtain ⟨C, hrate, hC⟩ := exists_correctsBursts_of_reedSolomon
    (b := 8) (n := 129) (N := 16) (k := 4) (by decide) (by decide) (by decide) (by decide)
  refine ⟨C, ?_, hC 2 8 (by decide)⟩
  rw [hrate]
  norm_num

-- A width-two window can straddle the internal boundary but cannot wrap around.
private example : ¬BurstErrors 1 2 (fun i : Fin 4 => i == 0 || i == 3) (fun _ => false) := by
  rintro ⟨a, h⟩
  obtain ⟨j, hj⟩ := h 0 (by decide)
  obtain ⟨l, hl⟩ := h 3 (by decide)
  rw [Subsingleton.elim l j] at hl
  simp only [Set.mem_Ico, Fin.val_zero] at hj hl
  omega

end Cslib.Code
