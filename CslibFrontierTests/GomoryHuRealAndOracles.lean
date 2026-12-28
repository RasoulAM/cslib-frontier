/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test file)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.GomoryHu.Real
import CslibFrontier.Algorithms.Lean.GomoryHu.Oracles
import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedOddCut
import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

set_option linter.privateModule false

namespace CslibFrontierTests.GomoryHuRealAndOracles

open Cslib.Algorithms.Lean.GomoryHu
open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-- Four-vertex multigraph whose Gomory–Hu tree rooted at `0` is non-star (`parent 3 = 1`)
with three distinct minimum cut weights (`3, 4, 5`). -/
def W4 : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 2
  | 1, 0 => 2
  | 0, 2 => 3
  | 2, 0 => 3
  | 1, 3 => 4
  | 3, 1 => 4
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 0

private theorem pushRelabelGomoryHu_W4 :
    pushRelabelGomoryHu W4 0 = ⟨#v[0, 0, 0, 1], #v[0, 3, 4, 5]⟩ := by
  decide

private theorem dinitzGomoryHu_W4 :
    dinitzGomoryHu W4 0 = ⟨#v[0, 0, 0, 1], #v[0, 3, 4, 5]⟩ := by
  decide

theorem isMultigraph_W4 : IsMultigraph W4 := by
  unfold IsMultigraph
  decide

-- The certified weights are minimum cut values `λ(u, parent u)`.
example : minCutBetween W4 3 1 = 5 := by
  have h := vget_dinitzGomoryHu_weight isMultigraph_W4 0 (u := 3) (by decide)
  rw [dinitzGomoryHu_W4] at h
  exact h.symm

example : minCutBetween W4 2 0 = 4 := by
  have h := vget_pushRelabelGomoryHu_weight isMultigraph_W4 0 (u := 2) (by decide)
  rw [pushRelabelGomoryHu_W4] at h
  exact h.symm

noncomputable def WReal : Fin 2 → Fin 2 → ℝ
  | 0, 1 => Real.sqrt 2
  | 1, 0 => Real.sqrt 2
  | _, _ => 0

theorem exists_real_tree : ∃ T, IsGomoryHuTree (Cslib.WeightedCut.cutWeight WReal) T :=
  exists_isGomoryHuTree_cutWeight_of_symm (by intro u v; fin_cases u <;> fin_cases v <;> rfl)
    (by intro u v; fin_cases u <;> fin_cases v <;> simp [WReal])

theorem WReal_nonneg (u v : Fin 2) : 0 ≤ WReal u v := by
  fin_cases u <;> fin_cases v <;> simp [WReal]

/-- The only cut separating `0` from `1` is `{0}`, of weight `√2`. -/
theorem minRealCutBetween_WReal : minRealCutBetween WReal 0 1 = ↑(Real.sqrt 2) := by
  have hcut : ∀ X : Finset (Fin 2), 0 ∈ X → 1 ∉ X → cutWeight WReal X = Real.sqrt 2 := by
    intro X h0 h1
    have hX : X = {0} := by
      ext x
      fin_cases x <;> simp [h0, h1]
    subst hX
    simp [cutWeight, WReal, Fin.sum_univ_two]
  obtain ⟨X, h0, h1, hX⟩ := exists_cutWeight_eq_minRealCutBetween WReal (s := 0) (t := 1)
    (by decide)
  rw [← hX, hcut X h0 h1]

/-- Max-flow min-cut with an irrational capacity: the maximum flow value is `√2`. -/
example : IsMaxRealFlow WReal 0 1 (Real.sqrt 2) :=
  (isMaxRealFlow_minRealCutBetween WReal_nonneg (by decide)).mpr minRealCutBetween_WReal.symm

-- Boundary witness: `s = t` gives `⊤`, distinct from a genuine zero-capacity separating cut,
-- and the triangle inequality holds unconditionally even when `u = w`.
example : minRealCutBetween WReal 0 0 = ⊤ :=
  minRealCutBetween_self WReal 0

example : minRealCutBetween (fun _ _ : Fin 2 => (0 : ℝ)) 0 1 = ↑(0 : ℝ) ∧
    minRealCutBetween (fun _ _ : Fin 2 => (0 : ℝ)) 0 0 = ⊤ := by
  refine ⟨?_, minRealCutBetween_self _ 0⟩
  obtain ⟨X, _, _, hX⟩ := exists_cutWeight_eq_minRealCutBetween
    (fun _ _ : Fin 2 => (0 : ℝ)) (s := 0) (t := 1) (by decide)
  rw [← hX]
  simp [cutWeight]

example : min (minRealCutBetween WReal 0 1) (minRealCutBetween WReal 1 0) ≤
    minRealCutBetween WReal 0 0 :=
  min_le_minRealCutBetween WReal 0 1 0

open Cslib.ForMathlib.SimpleGraph (edgeSide)

-- The empty vertex set admits no odd cut.
example (X : Finset (Fin 0)) : ¬ Odd X.card := by
  simp [Finset.eq_empty_of_isEmpty X]

private def negativeDiagonalWeights (u v : Fin 2) : ℤ :=
  if u = v then -1 else 1

-- A negative diagonal permits posimodularity and leaves the singleton cut saturated at one.
example : (∀ u, negativeDiagonalWeights u u < 0) ∧
    (let A : Finset (Fin 2) := {0}
     let B : Finset (Fin 2) := {0}
     cutWeight negativeDiagonalWeights (A \ B) + cutWeight negativeDiagonalWeights (B \ A) ≤
       cutWeight negativeDiagonalWeights A + cutWeight negativeDiagonalWeights B) ∧
    ∃ (T : SimpleGraph (Fin 2)) (d : T.Dart) (u : Fin 2),
      edgeSide T d.fst d.snd = {u} ∧
      cutWeight negativeDiagonalWeights (edgeSide T d.fst d.snd) = 1 ∧
      ¬ ∃ X : Finset (Fin 2), Odd X.card ∧ cutWeight negativeDiagonalWeights X < 1 := by
  refine ⟨fun u => by simp [negativeDiagonalWeights], ?_⟩
  have hsymm (u v : Fin 2) : negativeDiagonalWeights u v = negativeDiagonalWeights v u := by
    simp only [negativeDiagonalWeights, eq_comm (a := v) (b := u)]
  have hnonneg (u v : Fin 2) (huv : u ≠ v) : 0 ≤ negativeDiagonalWeights u v := by
    simp [negativeDiagonalWeights, huv]
  refine ⟨cutWeight_sdiff_add_cutWeight_sdiff_le_of_symm hsymm hnonneg {0} {0}, ?_⟩
  obtain ⟨T, d, _, hodd, _, hsep⟩ :=
    exists_min_odd_cutWeight_edgeSide hsymm hnonneg (U := Finset.univ) (by decide) (by decide)
  simp only [Finset.inter_univ] at hodd hsep
  have hcard : (edgeSide T d.fst d.snd).card = 1 := by
    have hle := Finset.card_le_univ (edgeSide T d.fst d.snd)
    rw [Fintype.card_fin] at hle
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hweight : cutWeight negativeDiagonalWeights (edgeSide T d.fst d.snd) = 1 := by
    rw [hu]
    fin_cases u <;> decide
  exact ⟨T, d, u, hu, hweight, fun h => ((hsep 1).mpr h).ne hweight⟩

private noncomputable def twoTriangleWeights (u v : Fin 6) : ℝ :=
  if u.val / 3 = v.val / 3 ∧ u ≠ v then 1 / 2 else 0

-- Two disjoint half-weight triangles have unit weighted degree and a zero-weight odd cut.
example : (∀ u, ∑ v, twoTriangleWeights u v = 1) ∧
    ∃ (T : SimpleGraph (Fin 6)) (d : T.Dart),
      IsGomoryHuTree (cutWeight twoTriangleWeights) T ∧
      Odd (edgeSide T d.fst d.snd).card ∧
      cutWeight twoTriangleWeights (edgeSide T d.fst d.snd) < 1 := by
  constructor
  · intro u
    fin_cases u <;> norm_num [Fin.sum_univ_succ, twoTriangleWeights]
  have hsymm (u v : Fin 6) : twoTriangleWeights u v = twoTriangleWeights v u := by
    simp only [twoTriangleWeights, eq_comm (a := v.val / 3) (b := u.val / 3),
      ne_comm (a := v) (b := u)]
  have hnonneg (u v : Fin 6) : 0 ≤ twoTriangleWeights u v := by
    unfold twoTriangleWeights
    split <;> norm_num
  obtain ⟨T, d, hT, hodd, _, hsep⟩ :=
    exists_min_odd_cutWeight_edgeSide hsymm (fun u v _ => hnonneg u v)
      (U := Finset.univ) (by decide) (by decide)
  simp only [Finset.inter_univ] at hodd hsep
  let X : Finset (Fin 6) := {0, 1, 2}
  have hzero : cutWeight twoTriangleWeights X = 0 := by
    unfold cutWeight
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    revert hu hv
    fin_cases u <;> fin_cases v <;> norm_num [X, Finset.mem_sdiff, twoTriangleWeights]
  have hlt : cutWeight twoTriangleWeights X < 1 := by
    rw [hzero]
    exact zero_lt_one
  exact ⟨T, d, hT, hodd, (hsep 1).mpr ⟨X, by decide, hlt⟩⟩

-- Two terminals of a unit-weight triangle give a minimum of two and separate at three.
example :
    let U : Finset (Fin 3) := {0, 1}
    let W : Fin 3 → Fin 3 → ℕ := fun _ _ => 1
    ∃ (T : SimpleGraph (Fin 3)) (d : T.Dart), IsGomoryHuTree (cutWeight W) T ∧
      Odd (edgeSide T d.fst d.snd ∩ U).card ∧
      2 ≤ cutWeight W (edgeSide T d.fst d.snd) ∧
      cutWeight W (edgeSide T d.fst d.snd) < 3 := by
  intro U W
  obtain ⟨T, d, hT, hodd, _, hsep⟩ := exists_min_odd_cutWeight_edgeSide
    (W := W) (fun _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (U := U) (by decide) (by decide)
  have hnone : ¬ ∃ X : Finset (Fin 3), Odd (X ∩ U).card ∧ cutWeight W X < 2 := by decide
  exact ⟨T, d, hT, hodd, le_of_not_gt fun h => hnone ((hsep 2).mp h),
    (hsep 3).mpr ⟨{0}, by decide, by decide⟩⟩

end CslibFrontierTests.GomoryHuRealAndOracles
