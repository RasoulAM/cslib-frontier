/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import Mathlib.Tactic.Ring

/-!
# Exponent transfer for reductions with width-three size bounds

A polynomial-time reduction from 3SAT only needs its parameter bound on width-three inputs.
The transfer first maps any wider formula to the unsatisfiable empty clause. This preserves
3SAT membership and the width-guarded count, and the clause count does not increase.

## Main definitions

* `Cslib.Complexity.widthGuard`: preserve width-three formulas and replace wider ones with
  the unsatisfiable empty clause.

## Main results

* `Cslib.Complexity.numVars_widthGuard_le`: the guarded formula has at most three variables
  per original listed clause.
* `Cslib.Complexity.SH.not_decidable_of_widthGuard` and
  `Cslib.Complexity.rSH.not_solves_of_widthGuard`: deterministic and bounded-error decision.
* `Cslib.Complexity.SharpSH.not_computable_of_widthGuard` and
  `Cslib.Complexity.rSharpSH.not_computes_of_widthGuard`: deterministic and bounded-error
  exact counting.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-- Keep formulas of width at most three. Replace wider ones by the empty clause. -/
@[expose] def widthGuard (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun c => decide (c.length ≤ 3)) then φ else [[]]

/-- The width guard is polynomial-time under the ordinary CNF encoding. -/
theorem computableInPolyTime_widthGuard :
    ComputableInPolyTime widthGuard encCNF encCNF :=
  ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3) ComputableInPolyTime.id'
    (ComputableInPolyTime.const _)

/-- The guard acts as the identity on formulas of width at most three. -/
theorem widthGuard_eq_self {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) : widthGuard φ = φ := by
  unfold widthGuard
  exact ite_eq_left (List.all_eq_true.mpr fun c hc => decide_eq_true (hφ c hc))

private theorem width_widthGuard (φ : CNF ℕ) : ∀ c ∈ widthGuard φ, c.length ≤ 3 := by
  unfold widthGuard
  split_ifs with hw
  · simpa using hw
  · simp

private theorem length_widthGuard_le (φ : CNF ℕ) : (widthGuard φ).length ≤ φ.length := by
  unfold widthGuard
  split_ifs with hw
  · exact le_rfl
  · rcases φ with _ | ⟨c, φ⟩
    · simp at hw
    · simp

/-- The number of distinct variables after guarding is at most three times the original
clause count, including for inputs wider than three. -/
theorem numVars_widthGuard_le (φ : CNF ℕ) : (widthGuard φ).numVars ≤ 3 * φ.length :=
  (CNF.numVars_le_mul_length (width_widthGuard φ)).trans
    (Nat.mul_le_mul_left 3 (length_widthGuard_le φ))

private theorem not_mem_ThreeSAT_nil : ([[]] : CNF ℕ) ∉ ThreeSAT :=
  fun ⟨_, _, hσ⟩ => Bool.false_ne_true hσ

private theorem mem_ThreeSAT_widthGuard_iff (φ : CNF ℕ) :
    widthGuard φ ∈ ThreeSAT ↔ φ ∈ ThreeSAT := by
  unfold widthGuard
  split_ifs with hw
  · rfl
  · exact iff_of_false not_mem_ThreeSAT_nil
      fun h => hw (by simpa only [List.all_eq_true, decide_eq_true_eq] using h.1)

private theorem sharpThreeSAT_widthGuard (φ : CNF ℕ) :
    SharpThreeSAT (widthGuard φ) = SharpThreeSAT φ := by
  unfold widthGuard
  split_ifs with hw
  · rfl
  · have h0 : SharpThreeSAT ([[]] : CNF ℕ) = 0 :=
      Nat.eq_zero_of_not_pos (mt SharpThreeSAT.mem_ThreeSAT_iff.mpr not_mem_ThreeSAT_nil)
    rw [h0]
    simp [SharpThreeSAT, hw]

/-- A bound polynomial in the guarded clause count gives the real-power size bound of the
fixed-width formulations. -/
private theorem size_le_rpow {d K m : ℕ} (φ : CNF ℕ)
    (h : m ≤ K * ((widthGuard φ).length + 1) ^ d) :
    (m + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (d : ℝ) := by
  rw [Real.rpow_natCast]
  have hlen : (widthGuard φ).length + 1 ≤ φ.numVars + φ.length + 1 := by
    have := length_widthGuard_le φ
    omega
  have hpow : ((widthGuard φ).length + 1) ^ d ≤ (φ.numVars + φ.length + 1) ^ d :=
    Nat.pow_le_pow_left hlen d
  have hone : 1 ≤ (φ.numVars + φ.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hn : m + 1 ≤ (K + 1) * (φ.numVars + φ.length + 1) ^ d :=
    calc m + 1 ≤ K * (φ.numVars + φ.length + 1) ^ d + (φ.numVars + φ.length + 1) ^ d :=
          Nat.add_le_add (h.trans (Nat.mul_le_mul_left K hpow)) hone
      _ = _ := by ring
  exact_mod_cast hn

variable {β : Type} {enc : β ↪ List Bool} {μ : β → ℕ} {f : CNF ℕ → β} {d K : ℕ} {p : ℝ}

/-- Transfer deterministic SH through a polynomial-time 3SAT reduction with a degree-`d`
parameter bound on width-three inputs. Wider inputs are handled before the reduction. -/
theorem SH.not_decidable_of_widthGuard (h : SH) {B : Set β} (hd : 0 < d) (hp : 0 < p)
    (hdp : d * p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B)
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * (φ.length + 1) ^ d) :
    ¬DecidableInPowerExpTime B enc μ p := by
  intro solver
  apply (SH_iff_KSAT (k := 3) le_rfl).mp h (d * p) (mul_pos (Nat.cast_pos.mpr hd) hp) hdp
  rw [KSAT_three]
  exact solver.of_polyTime_reduction (hf.comp computableInPolyTime_widthGuard)
    (fun φ => (mem_ThreeSAT_widthGuard_iff φ).symm.trans (hmem _)) (K := K)
    (fun φ => size_le_rpow φ (hsize _ (width_widthGuard φ))) (Nat.cast_nonneg d) hp.le

/-- Transfer randomized SH through a polynomial-time 3SAT reduction with a degree-`d`
parameter bound on width-three inputs. The reduction preserves the solver's error bound. -/
theorem rSH.not_solves_of_widthGuard (h : rSH) {B : Set β} (hd : 0 < d) (hp : 0 < p)
    (hdp : d * p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B)
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * (φ.length + 1) ^ d) :
    ¬SolvesWithErrorInPowerExpTime (ofSet B) enc ErrorModel.bounded μ p := by
  intro solver
  apply (rSH_iff_KSAT (k := 3) le_rfl).mp h (d * p) (mul_pos (Nat.cast_pos.mpr hd) hp) hdp
  rw [KSAT_three]
  have hmem' (φ : CNF ℕ) : φ ∈ ThreeSAT ↔ f (widthGuard φ) ∈ B :=
    (mem_ThreeSAT_widthGuard_iff φ).symm.trans (hmem _)
  exact solver.of_polyTime_promiseReduction (A := ofSet ThreeSAT)
    (hf.comp computableInPolyTime_widthGuard) (fun φ hφ => (hmem' φ).mp hφ)
    (fun φ hφ => mt (hmem' φ).mpr hφ) (K := K)
    (fun φ => size_le_rpow φ (hsize _ (width_widthGuard φ))) (Nat.cast_nonneg d) hp.le

private theorem comp_widthGuard_eq {F : β → ℕ} (hcount : ∀ φ, F (f φ) = SharpThreeSAT φ) :
    F ∘ (f ∘ widthGuard) = SharpKSAT 3 :=
  funext fun φ => (hcount _).trans (sharpThreeSAT_widthGuard φ)

/-- Transfer counting SH through a parsimonious 3SAT reduction with a degree-`d` parameter
bound on width-three inputs. Wider inputs have count zero. -/
theorem SharpSH.not_computable_of_widthGuard (h : SharpSH) {F : β → ℕ} (hd : 0 < d)
    (hp : 0 < p) (hdp : d * p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hcount : ∀ φ, F (f φ) = SharpThreeSAT φ)
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * (φ.length + 1) ^ d) :
    ¬ComputableInPowerExpTime F enc encNat μ p := by
  intro solver
  apply (SharpSH_iff_SharpKSAT (k := 3) le_rfl).mp h (d * p)
    (mul_pos (Nat.cast_pos.mpr hd) hp) hdp
  rw [← comp_widthGuard_eq hcount]
  exact solver.comp_polyTime (hf.comp computableInPolyTime_widthGuard) (K := K)
    (fun φ => size_le_rpow φ (hsize _ (width_widthGuard φ))) (Nat.cast_nonneg d) hp.le

/-- Transfer randomized counting SH through a parsimonious 3SAT reduction with a degree-`d`
parameter bound on width-three inputs. The reduction preserves the exact count and error bound. -/
theorem rSharpSH.not_computes_of_widthGuard (h : rSharpSH) {F : β → ℕ} (hd : 0 < d)
    (hp : 0 < p) (hdp : d * p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hcount : ∀ φ, F (f φ) = SharpThreeSAT φ)
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * (φ.length + 1) ^ d) :
    ¬ComputesWithErrorInPowerExpTime F enc encNat (1 / 3) μ p := by
  intro solver
  apply (rSharpSH_iff_SharpKSAT (k := 3) le_rfl).mp h (d * p)
    (mul_pos (Nat.cast_pos.mpr hd) hp) hdp
  rw [← comp_widthGuard_eq hcount]
  exact solver.of_polyTime_reduction (hf.comp computableInPolyTime_widthGuard) (K := K)
    (fun φ => size_le_rpow φ (hsize _ (width_widthGuard φ))) (Nat.cast_nonneg d) hp.le

end Cslib.Complexity
