/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
import CslibFrontier.Computability.PCP.Approximation.KCenter
meta import CslibFrontier.Computability.PCP.Approximation.KCenter

/-!
# Hardness of approximating metric k-center: boundary and layout checks

Checks `domMatrix` and `domMatrixImpl` normalization (including compiled `#guard` regression
checks on boundary and `135`-vertex dense and duplicated-vertex path graphs), `IsInstance`
rejection cases, the `encKCenter` tuple-layout guard, `decideDominatingSet` boundaries (`k = 0`,
`k > |V|`, out-of-range centers, `ρ = 2` rejection), and non-vacuity of the hardness hypotheses via
`exactCenters` (`ρ = 1`) and `gonzalezCenters` (`ρ = 2`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.KCenterHardness

open Cslib.Complexity Cslib.Complexity.KCenter Cslib.Algorithms.Lean.KCenter Turing.MultiTapeTM

private def path3 : Graph := ⟨[10, 20, 10, 30], [(10, 20), (30, 20), (30, 40)]⟩

example :
    path3.distinctVertices = [10, 20, 30] ∧
    domMatrix path3 = [[0, 1, 2], [1, 0, 1], [2, 1, 0]] := by
  decide

example (G : Graph) : domMatrix G = domMatrixImpl G := congrFun domMatrix_eq_domMatrixImpl G

example : domMatrixImpl path3 = [[0, 1, 2], [1, 0, 1], [2, 1, 0]] := by
  rw [← domMatrix_eq_domMatrixImpl]
  decide

-- Non-contiguous duplicate vertices (`[40, 10, 30, 20]` in first-occurrence order), self-loop,
-- parallel opposite-direction edges, and an edge to an undeclared vertex.
private def messyGraph : Graph :=
  ⟨[40, 10, 40, 30, 10, 20, 30], [(20, 40), (40, 40), (10, 99), (40, 20), (30, 10)]⟩

example : domMatrix messyGraph =
    [[0, 2, 2, 1], [2, 0, 1, 2], [2, 1, 0, 2], [1, 2, 2, 0]] := by
  decide

#guard domMatrix ⟨[], [(0, 1), (1, 0)]⟩ == []
#guard domMatrixImpl ⟨[], [(0, 1), (1, 0)]⟩ == []
#guard domMatrix ⟨[7, 7], [(7, 7), (7, 9)]⟩ == [[0]]
#guard domMatrixImpl messyGraph == [[0, 2, 2, 1], [2, 0, 1, 2], [2, 1, 0, 2], [1, 2, 2, 0]]
#guard domMatrix messyGraph == domMatrixImpl messyGraph

private def completeGraph135 : Graph :=
  ⟨List.range 135,
    (List.range 135).flatMap fun i => (List.range (135 - i - 1)).map fun d => (i, i + 1 + d)⟩

private def dupPathGraph135 : Graph :=
  ⟨List.range 135 ++ (List.range 135).reverse, (List.range 134).map fun i => (i + 1, i)⟩

#guard (domMatrix completeGraph135).length == 135
#guard ((domMatrix completeGraph135).map List.sum).sum == 135 * 134
#guard (domMatrix dupPathGraph135).length == 135
#guard ((domMatrix dupPathGraph135).map List.sum).sum ==
  2 * 134 + 2 * (135 * 135 - 135 - 2 * 134)

-- Triangle-inequality failure, nonzero diagonal, and ragged matrix are rejected by `IsInstance`.
example : ¬ IsInstance [[0, 1, 5], [1, 0, 1], [5, 1, 0]] := fun h => by
  have := h.isMetric.triangle 0 (by decide) 1 (by decide) 2 (by decide)
  revert this; decide

example : ¬ IsInstance [[1, 1], [1, 0]] := fun h => by
  have := h.dist_self 0 (by decide)
  revert this; decide

example : ¬ IsInstance [[0, 1], [1]] := fun h => by
  have := h.length_row [1] (by decide)
  revert this; decide

/-- `encKCenter` preserves the former pair encoding `(dist, k)` word-for-word. -/
example (x : KCenterInstance) :
    encKCenter x = encProd encDistMatrix encNat (x.dist, x.k) := rfl

private def middle : KCenterInstance → List ℕ := fun _ => [1, 7]
private def endpoint : KCenterInstance → List ℕ := fun _ => [0]

-- Out-of-range filtering, acceptance of middle center, rejection of 2-approx endpoint, `k > |V|`,
-- and `k = 0` (accepted only on the empty graph).
example :
    centerLabels middle path3 1 = [20] ∧
    decideDominatingSet middle ⟨path3, 1⟩ = true ∧
    decideDominatingSet endpoint ⟨path3, 1⟩ = false ∧
    decideDominatingSet middle ⟨path3, 4⟩ = false ∧
    decideDominatingSet middle ⟨path3, 0⟩ = false ∧
    decideDominatingSet middle ⟨⟨[], []⟩, 0⟩ = true := by
  decide

open Classical in
private noncomputable def exactCenters (x : KCenterInstance) : List ℕ :=
  if h : x.dist.length = 0 then []
  else
    haveI : NeZero x.dist.length := ⟨h⟩
    ((exists_radius_eq_optRadius (fun i j => (TSP.finDist x.dist i j : ℝ)) x.k).choose.toList.map
      Fin.val)

private theorem centers_map_val (D : List (List ℕ)) (S : Finset (Fin D.length)) :
    centers D (S.toList.map Fin.val) = S := by
  ext i
  simp only [mem_centers, List.mem_map, Finset.mem_toList]
  exact ⟨fun ⟨j, hj, hji⟩ => Fin.val_injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

-- Satisfiability of the approximation hypotheses with `ρ = 1` (exact) and `ρ = 2` (Gonzalez).
example :
    (∀ x : KCenterInstance, IsInstance x.dist → 0 < x.k → x.k ≤ x.dist.length →
      (centers x.dist (exactCenters x)).card ≤ x.k) ∧
    ∀ (x : KCenterInstance) [NeZero x.dist.length], IsInstance x.dist → 0 < x.k →
      x.k ≤ x.dist.length → ∀ r : ℝ,
      optRadius (fun i j => (TSP.finDist x.dist i j : ℝ)) x.k ≤ r →
        radius (fun i j => (TSP.finDist x.dist i j : ℝ)) (centers x.dist (exactCenters x)) ≤
          ((1 * r : ℝ) : WithTop ℝ) := by
  have hspec : ∀ (x : KCenterInstance) [NeZero x.dist.length],
      (centers x.dist (exactCenters x)).card ≤ x.k ∧
      radius (fun i j => (TSP.finDist x.dist i j : ℝ)) (centers x.dist (exactCenters x)) =
        optRadius (fun i j => (TSP.finDist x.dist i j : ℝ)) x.k := by
    intro x hD
    have h0 : x.dist.length ≠ 0 := NeZero.ne _
    simp only [exactCenters, h0, ↓reduceDIte, centers_map_val]
    exact (exists_radius_eq_optRadius _ x.k).choose_spec
  refine ⟨fun x _ _ _ => ?_, fun x _ _ _ _ r hr => ?_⟩
  · rcases Nat.eq_zero_or_pos x.dist.length with h0 | h0
    · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le x.k)
      exact Finset.eq_empty_of_forall_notMem fun i _ => absurd i.isLt (by omega)
    · have : NeZero x.dist.length := ⟨by omega⟩
      exact (hspec x).1
  · rw [one_mul, (hspec x).2]; exact hr

open Classical in
private noncomputable def gonzalezCenters (x : KCenterInstance) : List ℕ :=
  (gonzalez (fun i j => (TSP.finDist x.dist i j : ℝ)) (List.finRange x.dist.length) x.k).map
    Fin.val

private theorem centers_gonzalezCenters (x : KCenterInstance) :
    centers x.dist (gonzalezCenters x) =
      (gonzalez (fun i j => (TSP.finDist x.dist i j : ℝ)) (List.finRange x.dist.length)
        x.k).toFinset := by
  ext i
  simp only [mem_centers, gonzalezCenters, List.mem_map, List.mem_toFinset]
  exact ⟨fun ⟨j, hj, hji⟩ => Fin.val_injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

example :
    (∀ x : KCenterInstance, IsInstance x.dist → 0 < x.k → x.k ≤ x.dist.length →
      (centers x.dist (gonzalezCenters x)).card ≤ x.k) ∧
    ∀ (x : KCenterInstance) [NeZero x.dist.length], IsInstance x.dist → 0 < x.k →
      x.k ≤ x.dist.length → ∀ r : ℝ,
      optRadius (fun i j => (TSP.finDist x.dist i j : ℝ)) x.k ≤ r →
        radius (fun i j => (TSP.finDist x.dist i j : ℝ)) (centers x.dist (gonzalezCenters x)) ≤
          ((2 * r : ℝ) : WithTop ℝ) := by
  refine ⟨fun x _ _ _ => ?_, fun x _ hD _ _ r hr => ?_⟩
  · rw [centers_gonzalezCenters]; exact card_toFinset_gonzalez_le _ _ x.k
  · rw [centers_gonzalezCenters]
    refine radius_gonzalez_le_two_mul (fun i j => ?_) (fun i j l => ?_) (List.mem_finRange) hr
    · exact_mod_cast hD.isMetric.symm i i.isLt j j.isLt
    · exact_mod_cast hD.isMetric.triangle i i.isLt j j.isLt l l.isLt

end CslibFrontierTests.KCenterHardness
