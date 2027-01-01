/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.ErrorCorrection.FiveQubitCode
import CslibFrontier.Foundations.Quantum.ErrorCorrection.WeightEnumerator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Knill–Laflamme conditions and non-degenerate quantum code distance

Exercises `HasDistance`, `KnillLaflammeCondition`, `ExistsRecoveryChannel`,
`quantum_singleton_bound_lt`, `exists_logical_not_mem_connectedTransversalSubgroup`, and
`hasDistance_iff_weightEnumerator_eq` on both sides of the rank-`2` boundary:

1. **Rank-`≤ 1` negative `HasDistance` checks**: both `0 : QuditOp 1 2` (`codeDim = 0`) and the
   rank-1 projector `|0⟩⟨0|` (`codeDim = 1`) fail `HasDistance P d` for every `d` even though
   `P * O * P = c • P` holds for every 1-qubit operator `O`.
2. **Rank-2 3-qubit repetition code `|000⟩⟨000| + |111⟩⟨111|`**:
   - positive `HasDistance rep3Proj 1` (`codeDim = 2`);
   - negative distance counterexample `¬ HasDistance rep3Proj 2` witnessed by 1-local `Z₀`;
   - positive `KnillLaflammeCondition` and `ExistsRecoveryChannel` for a single-qubit bit-flip
     CPTP channel;
   - negative `¬ KnillLaflammeCondition` and `¬ ExistsRecoveryChannel` counterexample for a
     single-qubit phase-flip CPTP channel.
3. **Rank-`≥ 2`, distance-`≥ 2` checks**: `fourQubitProjector` (`codeDim = 4`, `HasDistance 2`,
   `¬ HasDistance 3`), `fiveQubitProjector` (`codeDim = 2`, `HasDistance 3`, weight-enumerator
   equality for `j < 3`), and `quantum_singleton_bound_lt` excluding any distance-2 single-qubit
   code.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.KnillLaflamme

open Matrix Finset Cslib.Quantum Cslib.Quantum.ErrorCorrection

/-! ### Rank-`≤ 1` negative `HasDistance` checks -/

-- A full-range matrix that scales by two is not an orthogonal code projector.
example {α : Type} [Fintype α] (E : α → Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ ExistsRecoveryChannel ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) E := by
  intro h
  have hid := h.1.idempotent
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hid
  norm_num [Matrix.smul_mul, Matrix.mul_smul] at he

-- Map |111b⟩ to |000b⟩ and annihilate every other basis state.
private noncomputable def shiftFour : QuditOp 4 2 := fun x y =>
  if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ x 3 = y 3 then 1 else 0

example : ¬ HasDistance shiftFour 3 := by
  intro hd
  have h := congrArg (fun M : QuditOp 4 2 => M 0 ![1, 1, 1, 0]) hd.projector.conjTranspose_eq
  simp [Matrix.conjTranspose_apply, shiftFour] at h

-- Even an idempotent similarity transform of the four-qubit projector must be Hermitian.
example (A B : QuditOp 4 2) (h : ¬ (A * fourQubitProjector * B).IsHermitian) :
    ¬ IsNonDegenerate (A * fourQubitProjector * B) 2 :=
  fun hnd => h hnd.hasDistance.projector.isHermitian

private theorem zeroProj_not_hasDistance (d : ℕ) : ¬ HasDistance (0 : QuditOp 1 2) d := by
  intro hd
  have hdim : codeDim (0 : QuditOp 1 2) = 0 := by
    have htr : (codeDim (0 : QuditOp 1 2) : ℂ) = 0 := by
      have hP : IsCodeProjector (0 : QuditOp 1 2) := ⟨isHermitian_zero, Matrix.zero_mul _⟩
      rw [← hP.trace_eq_codeDim, trace_zero]
    exact Nat.cast_eq_zero.mp htr
  have h2 := hd.nontrivial
  omega

private noncomputable def rankOneProj : QuditOp 1 2 :=
  Matrix.diagonal fun x => if x 0 = 0 then (1 : ℂ) else 0

private theorem rankOneProj_isCodeProjector : IsCodeProjector rankOneProj := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, rankOneProj, diagonal_conjTranspose]
    congr 1
    funext x
    by_cases h : x 0 = 0 <;> simp [h]
  · rw [rankOneProj, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases h : x 0 = 0 <;> simp [h]

private theorem rankOneProj_codeDim : codeDim rankOneProj = 1 := by
  have htr : (codeDim rankOneProj : ℂ) = 1 := by
    rw [← rankOneProj_isCodeProjector.trace_eq_codeDim, rankOneProj, trace_diagonal]
    have hsum : (∑ x : QuditConfig 1 2, if x 0 = 0 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ => 0)]
      · simp
      · intro x _ hx
        have hne : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          fin_cases i
          exact h0
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hsum
  exact Nat.cast_injective (R := ℂ) (by simpa only [Nat.cast_one] using htr)

-- On a rank-1 projector `|0⟩⟨0|`, every operator `O` satisfies `P * O * P = c • P`, yet
-- `HasDistance` rejects it for every `d` because `codeDim = 1 < 2`.
example (O : QuditOp 1 2) (d : ℕ) :
    (∃ c : ℂ, rankOneProj * O * rankOneProj = c • rankOneProj) ∧
      ¬ HasDistance rankOneProj d := by
  refine ⟨⟨O (fun _ => 0) (fun _ => 0), ?_⟩, fun hd => ?_⟩
  · ext x y
    simp only [Matrix.mul_apply, rankOneProj, diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hx : x 0 = 0
    · have hx0 : x = fun _ => 0 := funext fun i => by
        fin_cases i
        exact hx
      by_cases hy : y 0 = 0
      · have hy0 : y = fun _ => 0 := funext fun i => by
          fin_cases i
          exact hy
        subst hx0
        subst hy0
        rw [Finset.sum_eq_single (fun _ => 0)]
        · rw [Finset.sum_eq_single (fun _ => 0)]
          · simp
          · intro z _ hz
            simp [hz.symm]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          simp [hz]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hne : x ≠ y := fun h => hy (by rw [← h]; exact hx)
        simp only [hne, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun z _ => by
          by_cases hzy : z = y
          · subst hzy
            simp [hy]
          · simp [hzy]
    · simp [hx]
  · have h2 := hd.nontrivial
    rw [rankOneProj_codeDim] at h2
    omega

/-! ### Rank-2 3-qubit repetition code: positive and negative KL and distance witnesses -/

private def ket000 : QuditConfig 3 2 := fun _ => 0
private def ket111 : QuditConfig 3 2 := fun _ => 1

private theorem ket000_ne_ket111 : ket000 ≠ ket111 := by
  intro h
  have := congrFun h 0
  simp [ket000, ket111] at this

private noncomputable def rep3Proj : QuditOp 3 2 :=
  Matrix.diagonal fun x => if x = ket000 ∨ x = ket111 then (1 : ℂ) else 0

private theorem rep3Proj_isCodeProjector : IsCodeProjector rep3Proj := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, rep3Proj, diagonal_conjTranspose]
    congr 1
    funext x
    by_cases h : x = ket000 ∨ x = ket111 <;> simp [h]
  · rw [rep3Proj, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases h : x = ket000 ∨ x = ket111 <;> simp [h]

private theorem rep3Proj_codeDim : codeDim rep3Proj = 2 := by
  have htr : (codeDim rep3Proj : ℂ) = 2 := by
    rw [← rep3Proj_isCodeProjector.trace_eq_codeDim, rep3Proj, trace_diagonal]
    have hfilt : (Finset.univ.filter fun x : QuditConfig 3 2 => x = ket000 ∨ x = ket111) =
        {ket000, ket111} := by
      ext x
      simp
    calc
      (∑ x : QuditConfig 3 2, if x = ket000 ∨ x = ket111 then (1 : ℂ) else 0)
        = ∑ _x ∈ Finset.univ.filter (fun x : QuditConfig 3 2 => x = ket000 ∨ x = ket111),
            (1 : ℂ) := by rw [Finset.sum_filter]
      _ = ∑ _x ∈ ({ket000, ket111} : Finset (QuditConfig 3 2)), (1 : ℂ) := by rw [hfilt]
      _ = 2 := by
            rw [Finset.sum_pair ket000_ne_ket111]
            norm_num
  exact Nat.cast_injective (R := ℂ) (by simpa only [Nat.cast_ofNat] using htr)

private noncomputable def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else -1

private noncomputable def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i ≠ j then (1 : ℂ) else 0

private theorem pauliZ2_herm_unit :
    pauliZ2ᴴ = pauliZ2 ∧ pauliZ2 * pauliZ2 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [pauliZ2, diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  · rw [pauliZ2, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp

private theorem pauliX2_herm_unit :
    pauliX2ᴴ = pauliX2 ∧ pauliX2 * pauliX2 = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX2]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pauliX2]

private noncomputable def bitFlip0Kraus : Fin 2 → QuditOp 3 2
  | 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : QuditOp 3 2)
  | 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • oneLocalOp 0 pauliX2

private noncomputable def phaseFlip0Kraus : Fin 2 → QuditOp 3 2
  | 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : QuditOp 3 2)
  | 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • oneLocalOp 0 pauliZ2

private theorem invSqrt2_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem bitFlip0Kraus_isCPTP : IsCPTP bitFlip0Kraus := by
  rw [IsCPTP, Fin.sum_univ_two]
  simp only [bitFlip0Kraus, conjTranspose_smul, conjTranspose_one, oneLocalOp_conjTranspose,
    pauliX2_herm_unit.1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    oneLocalOp_mul, pauliX2_herm_unit.2, oneLocalOp_one, invSqrt2_mul_self]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem phaseFlip0Kraus_isCPTP : IsCPTP phaseFlip0Kraus := by
  rw [IsCPTP, Fin.sum_univ_two]
  simp only [phaseFlip0Kraus, conjTranspose_smul, conjTranspose_one, oneLocalOp_conjTranspose,
    pauliZ2_herm_unit.1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    oneLocalOp_mul, pauliZ2_herm_unit.2, oneLocalOp_one, invSqrt2_mul_self]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rep3Proj_mul_X0_mul_rep3Proj :
    rep3Proj * oneLocalOp 0 pauliX2 * rep3Proj = 0 := by
  ext x y
  simp only [Matrix.mul_apply, rep3Proj, diagonal_apply, oneLocalOp, pauliX2, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hzy : z = y
  · subst hzy
    by_cases hy : z = ket000 ∨ z = ket111
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun w _ => ?_) _
      by_cases hxw : x = w
      · subst hxw
        by_cases hx : x = ket000 ∨ x = ket111
        · by_cases hout : ∀ j : Fin 3, j ≠ 0 → x j = z j
          · have heq : x 0 = z 0 := by
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · rfl
              · have := hout 1 (by decide)
                simp [ket000, ket111] at this
              · have := hout 1 (by decide)
                simp [ket000, ket111] at this
              · rfl
            simp [heq]
          · simp [hout]
        · simp [hx]
      · simp [hxw]
    · simp [hy]
  · simp [hzy]

private theorem rep3Proj_Z0_not_scalar :
    ¬ ∃ c : ℂ, rep3Proj * oneLocalOp 0 pauliZ2 * rep3Proj = c • rep3Proj := by
  rintro ⟨c, hc⟩
  have h00 := congrFun (congrFun hc ket000) ket000
  have h11 := congrFun (congrFun hc ket111) ket111
  have heval (x : QuditConfig 3 2) (hx : x = ket000 ∨ x = ket111) :
      ((rep3Proj * oneLocalOp 0 pauliZ2 * rep3Proj : QuditOp 3 2) x x) = pauliZ2 (x 0) (x 0) := by
    simp only [Matrix.mul_apply, rep3Proj, diagonal_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp [hx, oneLocalOp]
      · intro w _ hwx
        simp [hwx.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro z _ hzx
      simp [hzx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heval ket000 (Or.inl rfl)] at h00
  rw [heval ket111 (Or.inr rfl)] at h11
  simp only [rep3Proj, diagonal_apply_eq, true_or, or_true, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul, mul_one, pauliZ2, ket000, ket111] at h00 h11
  norm_num at h00 h11
  have : (1 : ℂ) = -1 := h00.trans h11.symm
  norm_num at this

-- Rank-2 repetition code `|000⟩, |111⟩`: has distance `1` (positive), fails distance `2`
-- (negative), recovers single-qubit bit-flip `X₀` (positive KL + recovery), and fails to recover
-- single-qubit phase-flip `Z₀` (negative KL + recovery).
example :
    HasDistance rep3Proj 1 ∧
      ¬ HasDistance rep3Proj 2 ∧
      KnillLaflammeCondition rep3Proj bitFlip0Kraus ∧
      ExistsRecoveryChannel rep3Proj bitFlip0Kraus ∧
      ¬ KnillLaflammeCondition rep3Proj phaseFlip0Kraus ∧
      ¬ ExistsRecoveryChannel rep3Proj phaseFlip0Kraus := by
  have hd1 : HasDistance rep3Proj 1 :=
    HasDistance.one rep3Proj_isCodeProjector (by rw [rep3Proj_codeDim])
  have hnot_d2 : ¬ HasDistance rep3Proj 2 := by
    intro hd2
    exact rep3Proj_Z0_not_scalar (hd2.proj_mul_oneLocal_mul_proj le_rfl 0 pauliZ2)
  have hkl_bit : KnillLaflammeCondition rep3Proj bitFlip0Kraus := by
    refine ⟨fun a b => if a = b then (2⁻¹ : ℂ) else 0, fun a b => ?_⟩
    fin_cases a <;> fin_cases b
    · simp only [bitFlip0Kraus, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, Matrix.mul_one, rep3Proj_isCodeProjector.idempotent,
        invSqrt2_mul_self, ↓reduceIte]
    · simp only [bitFlip0Kraus, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, Matrix.mul_one, invSqrt2_mul_self,
        rep3Proj_mul_X0_mul_rep3Proj, smul_zero]
      simp
    · simp only [bitFlip0Kraus, conjTranspose_smul, oneLocalOp_conjTranspose, pauliX2_herm_unit.1,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, invSqrt2_mul_self,
        rep3Proj_mul_X0_mul_rep3Proj, smul_zero]
      simp
    · simp only [bitFlip0Kraus, conjTranspose_smul, oneLocalOp_conjTranspose, pauliX2_herm_unit.1,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, oneLocalOp_mul,
        pauliX2_herm_unit.2, oneLocalOp_one, Matrix.one_mul, rep3Proj_isCodeProjector.idempotent,
        invSqrt2_mul_self, ↓reduceIte]
  have hrec_bit : ExistsRecoveryChannel rep3Proj bitFlip0Kraus :=
    (knillLaflamme_iff_exists_recovery rep3Proj_isCodeProjector bitFlip0Kraus_isCPTP).mp hkl_bit
  have hnot_kl_phase : ¬ KnillLaflammeCondition rep3Proj phaseFlip0Kraus := by
    rintro ⟨c, hc⟩
    have h01 := hc 0 1
    simp only [phaseFlip0Kraus, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Matrix.mul_one, invSqrt2_mul_self] at h01
    refine rep3Proj_Z0_not_scalar ⟨2 * c 0 1, ?_⟩
    have hscaled := congrArg ((2 : ℂ) • ·) h01
    simp only [smul_smul] at hscaled
    norm_num at hscaled
    exact hscaled
  have hnot_rec_phase : ¬ ExistsRecoveryChannel rep3Proj phaseFlip0Kraus := fun hrec =>
    hnot_kl_phase
      ((knillLaflamme_iff_exists_recovery rep3Proj_isCodeProjector phaseFlip0Kraus_isCPTP).mpr hrec)
  exact ⟨hd1, hnot_d2, hkl_bit, hrec_bit, hnot_kl_phase, hnot_rec_phase⟩

/-! ### Rank-`≥ 2`, distance-`≥ 2` codes and downstream integration -/

-- `[[4, 2, 2]]` has `codeDim = 4 ≥ 2`, `HasDistance 2`, fails `HasDistance 3` (by the Quantum
-- Singleton bound `4 > 2^(4 - 4) = 1`), and directly invokes Eastin–Knill without a separate
-- `2 ≤ codeDim` hypothesis.
example :
    codeDim fourQubitProjector = 4 ∧
      HasDistance fourQubitProjector 2 ∧
      ¬ HasDistance fourQubitProjector 3 ∧
      ∃ L : unitaryGroup (QuditConfig 4 2) ℂ,
        L.val * fourQubitProjector = fourQubitProjector * L.val ∧
          ¬ ActsTriviallyOnCode fourQubitProjector L.val ∧
          L ∉ Subgroup.closure (connectedTransversalSet fourQubitProjector) := by
  have hnot3 : ¬ HasDistance fourQubitProjector 3 := by
    intro hd3
    have hle := quantum_singleton_bound hd3 (by omega)
    rw [fourQubitProjector_codeDim] at hle
    norm_num at hle
  exact ⟨fourQubitProjector_codeDim, fourQubitProjector_hasDistance, hnot3,
    exists_logical_not_mem_connectedTransversalSubgroup fourQubitProjector_hasDistance le_rfl⟩

-- `[[5, 1, 3]]` satisfies Shor-Laflamme weight-enumerator agreement `A_j = B_j` for `j < 3`, and
-- Quantum Singleton excludes any distance-2 code on a single qubit.
example (P : QuditOp 1 2) :
    (∀ j < 3, shorLaflammeA fiveQubitProjector j = shorLaflammeB fiveQubitProjector j) ∧
      ¬ HasDistance P 2 :=
  ⟨(hasDistance_iff_weightEnumerator_eq fiveQubitProjector_isCodeProjector
      (by rw [fiveQubitProjector_codeDim])).mp fiveQubitProjector_hasDistance,
    quantum_singleton_bound_lt (by omega) (by omega)⟩

/-! ### Unknown-site single-qubit recovery: positive `[[5, 1, 3]]` vs negative `[[4, 2, 2]]` -/

private noncomputable def fourQubitSingleSiteKraus (i : Fin 4) :
    Fin 2 × Fin 2 → QuditOp 4 2 :=
  fun p => ((2 : ℂ)⁻¹) • oneLocalOp i (hermPauli2 p.1 p.2)

private noncomputable def fourQubitAnySiteKraus :
    Fin 4 × (Fin 2 × Fin 2) → QuditOp 4 2 :=
  fun ⟨i, a, b⟩ => ((4 : ℂ)⁻¹) • oneLocalOp i (hermPauli2 a b)

private theorem fourQubitSingleSiteKraus_isCPTP (i : Fin 4) :
    IsCPTP (fourQubitSingleSiteKraus i) := by
  rw [IsCPTP]
  have hunit (a b : Fin 2) : (hermPauli2 a b)ᴴ * hermPauli2 a b = 1 := by
    ext x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp [hermPauli2, weylHeisenberg_zero_zero, weylHeisenberg_q2_one_zero,
        weylHeisenberg_q2_zero_one, weylHeisenberg_q2_one_one, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hterm (p : Fin 2 × Fin 2) :
      (fourQubitSingleSiteKraus i p)ᴴ * fourQubitSingleSiteKraus i p =
        ((4 : ℂ)⁻¹) • (1 : QuditOp 4 2) := by
    simp only [fourQubitSingleSiteKraus, conjTranspose_smul, oneLocalOp_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, oneLocalOp_mul, hunit, oneLocalOp_one]
    congr 1
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

private theorem oneLocalOp_X0_mul_X1_eq_fourQubitLogicalX :
    oneLocalOp (0 : Fin 4) (hermPauli2 1 0) * oneLocalOp (1 : Fin 4) (hermPauli2 1 0) =
      fourQubitLogicalX := by
  have h1loc (i : Fin 4) (A : Matrix (Fin 2) (Fin 2) ℂ) :
      oneLocalOp i A = transversalMatrix fun j => if j = i then A else 1 := by
    ext x y
    rw [oneLocalOp, transversalMatrix]
    split_ifs with hxy
    · rw [Finset.prod_eq_single i (fun j _ hji => by simp [hji, Matrix.one_apply, hxy j hji])
        (fun hi => (hi (Finset.mem_univ i)).elim)]
      simp
    · push Not at hxy
      obtain ⟨j, hji, hne⟩ := hxy
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hne])).symm
  rw [h1loc, h1loc, transversalMatrix_mul, fourQubitLogicalX, hermPauliN]
  congr 1
  funext i
  fin_cases i <;> simp [hermPauli2, weylHeisenberg_zero_zero]

private theorem fourQubitProjector_not_anySite_recovery :
    ¬ ExistsRecoveryChannel fourQubitProjector fourQubitAnySiteKraus := by
  intro hrec
  obtain ⟨c, hc⟩ := knillLaflamme_of_exists_recovery hrec
  have h01 := hc (0, (1, 0)) (1, (1, 0))
  have hX0H : (oneLocalOp (0 : Fin 4) (hermPauli2 1 0))ᴴ =
      oneLocalOp (0 : Fin 4) (hermPauli2 1 0) := by
    rw [oneLocalOp_conjTranspose]
    congr 1
    ext x y
    fin_cases x <;> fin_cases y <;> simp [hermPauli2, weylHeisenberg_q2_one_zero]
  simp only [fourQubitAnySiteKraus, conjTranspose_smul, hX0H, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc] at h01
  rw [← Matrix.mul_assoc (oneLocalOp (0 : Fin 4) (hermPauli2 1 0)),
    oneLocalOp_X0_mul_X1_eq_fourQubitLogicalX, ← Matrix.mul_assoc] at h01
  have hscaled := congrArg ((16 : ℂ) • ·) h01
  simp only [smul_smul] at hscaled
  norm_num at hscaled
  set d : ℂ := 16 * c (0, (1, 0)) (1, (1, 0))
  have hXP : fourQubitLogicalX * fourQubitProjector = d • fourQubitProjector := by
    calc fourQubitLogicalX * fourQubitProjector
        = fourQubitLogicalX * (fourQubitProjector * fourQubitProjector) := by
            rw [fourQubitProjector_isCodeProjector.idempotent]
      _ = fourQubitProjector * fourQubitLogicalX * fourQubitProjector := by
            rw [← Matrix.mul_assoc, fourQubitLogicalX_preserves]
      _ = d • fourQubitProjector := hscaled
  have hP0 : fourQubitProjector ≠ 0 :=
    fourQubitProjector_isCodeProjector.ne_zero_iff_codeDim_pos.mpr
      (fourQubitProjector_codeDim.symm ▸ by decide)
  have hPZ_ne : fourQubitProjector * fourQubitLogicalZ ≠ 0 := fun h0 => by
    have hZZ : fourQubitLogicalZ * fourQubitLogicalZᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff.mp fourQubitLogicalZ_mem_unitaryGroup
    exact hP0 (by
      rw [← Matrix.mul_one fourQubitProjector, ← hZZ, ← Matrix.mul_assoc, h0, Matrix.zero_mul])
  have hanti : (-d) • (fourQubitProjector * fourQubitLogicalZ) =
      d • (fourQubitProjector * fourQubitLogicalZ) := by
    calc (-d) • (fourQubitProjector * fourQubitLogicalZ)
        = -(fourQubitLogicalZ * (d • fourQubitProjector)) := by
            rw [Matrix.mul_smul, ← neg_smul, fourQubitLogicalZ_preserves]
      _ = -(fourQubitLogicalZ * (fourQubitLogicalX * fourQubitProjector)) := by rw [hXP]
      _ = (-(fourQubitLogicalZ * fourQubitLogicalX)) * fourQubitProjector := by
            rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = (fourQubitLogicalX * fourQubitLogicalZ) * fourQubitProjector := by
            rw [fourQubitLogicalX_anticomm_logicalZ]
      _ = (fourQubitLogicalX * fourQubitProjector) * fourQubitLogicalZ := by
            rw [Matrix.mul_assoc, fourQubitLogicalZ_preserves, ← Matrix.mul_assoc]
      _ = d • (fourQubitProjector * fourQubitLogicalZ) := by rw [hXP, Matrix.smul_mul]
  have hd0 : d = 0 := by
    have h2d : ((2 : ℂ) * d) • (fourQubitProjector * fourQubitLogicalZ) = 0 := by
      rw [show (2 : ℂ) * d = d - (-d) by ring, sub_smul, hanti, sub_self]
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h2d).resolve_right hPZ_ne)).resolve_left two_ne_zero
  rw [hd0, zero_smul] at hXP
  have hXX : fourQubitLogicalXᴴ * fourQubitLogicalX = 1 := by
    simpa only [star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp fourQubitLogicalX_mem_unitaryGroup
  exact hP0 (by
    rw [← Matrix.one_mul fourQubitProjector, ← hXX, Matrix.mul_assoc, hXP, Matrix.mul_zero])

-- Positive unknown-site recovery on `[[5, 1, 3]]` contrasted with `[[4, 2, 2]]`: `[[4, 2, 2]]`
-- admits per-site known-site recovery for every `i : Fin 4`, yet admits no unknown-site recovery
-- channel for `fourQubitAnySiteKraus` and no single site-independent channel recovering every
-- `fourQubitSingleSiteKraus i`.
example :
    IsCPTP anySiteDepolarizingKraus ∧
      (∀ i : Fin 5, IsCPTP (singleQubitDepolarizingKraus i)) ∧
      ExistsRecoveryChannel fiveQubitProjector anySiteDepolarizingKraus ∧
      (∃ (β : Type) (_ : Fintype β) (R : β → QuditOp 5 2),
        IsCPTP R ∧ ∀ (i : Fin 5) (ρ : QuditOp 5 2),
          IsCodeState fiveQubitProjector ρ →
          krausApply R (krausApply (singleQubitDepolarizingKraus i) ρ) = ρ) ∧
      (∀ i : Fin 4, ExistsRecoveryChannel fourQubitProjector (fourQubitSingleSiteKraus i)) ∧
      ¬ ExistsRecoveryChannel fourQubitProjector fourQubitAnySiteKraus ∧
      ¬ ∃ (β : Type) (_ : Fintype β) (R : β → QuditOp 4 2),
        IsCPTP R ∧ ∀ (i : Fin 4) (ρ : QuditOp 4 2),
          IsCodeState fourQubitProjector ρ →
          krausApply R (krausApply (fourQubitSingleSiteKraus i) ρ) = ρ := by
  refine ⟨anySiteDepolarizingKraus_isCPTP, singleQubitDepolarizingKraus_isCPTP,
    fiveQubitProjector_anySiteDepolarizing_recovery, fiveQubitProjector_singleQubit_recovery,
    ?_, fourQubitProjector_not_anySite_recovery, ?_⟩
  · intro i
    refine (knillLaflamme_iff_exists_recovery fourQubitProjector_isCodeProjector
      (fourQubitSingleSiteKraus_isCPTP i)).mp ?_
    exact fourQubitProjector_hasDistance.knillLaflamme_of_support_union_lt (fun _ => {i}) _
      (fun p => by
        obtain ⟨A, hA⟩ := oneLocalOp_isSupportedOn i (hermPauli2 p.1 p.2)
        exact ⟨_, by rw [fourQubitSingleSiteKraus, hA, liftOp_smul]⟩)
      (fun _ _ => by simp)
  · rintro ⟨β, hβ, R, hR_cptp, hR_rec⟩
    apply fourQubitProjector_not_anySite_recovery
    refine ⟨fourQubitProjector_isCodeProjector, β, hβ, R, hR_cptp, fun ρ hρ => ?_⟩
    have hmix : krausApply fourQubitAnySiteKraus ρ =
        ((4 : ℂ)⁻¹) • ∑ i : Fin 4, krausApply (fourQubitSingleSiteKraus i) ρ := by
      rw [krausApply, Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [krausApply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [fourQubitAnySiteKraus, fourQubitSingleSiteKraus, conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      norm_num
    have hkraus_sum : krausApply R (∑ i : Fin 4, krausApply (fourQubitSingleSiteKraus i) ρ) =
        ∑ i : Fin 4, krausApply R (krausApply (fourQubitSingleSiteKraus i) ρ) := by
      simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    rw [hmix, krausApply_smul, hkraus_sum]
    simp only [hR_rec _ ρ hρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.KnillLaflamme
