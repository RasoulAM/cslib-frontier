/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SetCover

/-!
# Minimum Set Cover gap promises

Both thresholds apply to coverable set systems. The ratio may be constant or depend on the
input system.

## Main definitions

* `Cslib.Complexity.GapSetCoverFn`: Set Cover with an instance-dependent gap ratio.
* `Cslib.Complexity.GapSetCover`: Set Cover with a constant gap ratio.
-/

public section

namespace Cslib.Complexity

/-- Unweighted Set Cover gap problem with instance-dependent threshold ratio `r : SetSystem → ℝ`,
restricted to coverable set systems: yes-instances satisfy `optCoverSize x.system ≤ x.budget`,
while no-instances satisfy `x.budget < r x.system * x.budget ≤ optCoverSize x.system`. -/
@[expose] noncomputable def GapSetCoverFn (r : SetSystem → ℝ) : PromiseProblem SetCoverInstance :=
  (PromiseProblem.gapMin (fun x : SetCoverInstance => (x.system.optCoverSize : ℝ))
    (fun x => (x.budget : ℝ))
    (fun x => r x.system * x.budget)).restrict {x | x.system.Coverable}

/-- Unweighted Set Cover gap problem at constant ratio `r`. -/
@[expose] noncomputable def GapSetCover (r : ℝ) : PromiseProblem SetCoverInstance :=
  GapSetCoverFn (fun _ => r)

theorem mem_yes_GapSetCoverFn {r : SetSystem → ℝ} {x : SetCoverInstance} :
    x ∈ (GapSetCoverFn r).yes ↔ x.system.Coverable ∧ x.system.optCoverSize ≤ x.budget := by
  simp only [GapSetCoverFn, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMin, Set.mem_ofPred_eq, Nat.cast_le, and_comm]

theorem mem_no_GapSetCoverFn {r : SetSystem → ℝ} {x : SetCoverInstance} :
    x ∈ (GapSetCoverFn r).no ↔
      x.system.Coverable ∧ r x.system * x.budget ≤ x.system.optCoverSize ∧
        (x.budget : ℝ) < r x.system * x.budget := by
  simp only [GapSetCoverFn, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMin, Set.mem_ofPred_eq, and_comm, and_left_comm]

end Cslib.Complexity
