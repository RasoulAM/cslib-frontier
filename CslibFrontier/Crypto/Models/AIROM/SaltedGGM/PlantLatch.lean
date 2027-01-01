/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Two-Point Oracle Planting and Latch Hit-Sum Bounds

Helper lemmas for `CslibFrontier.Crypto.Models.AIROM.SaltedGGM`: overwriting the two branch
coordinates `(a, false, u)` and `(a, true, u)` of a salted PRG oracle preserves `BitFixingOracle`
distributions when unfixed, differs from the original oracle by at most the sticky-latch hit
probability (`ProbOracleComp.identicalUntilBad_latchHandler`), and sums over `u : Seed` to at most
the program's query budget.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt Seed : Type}

/-- Overwrite `(a, false, u) |-> v0` and `(a, true, u) |-> v1` in oracle `H`. -/
@[expose] public def plant2 [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    Salt × Bool × Seed → Seed :=
  Function.update (Function.update H (a, false, u) v0) (a, true, u) v1

/-- `plant2` reads `v0` at `(a, false, u)`. -/
@[simp] public theorem plant2_false [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, false, u) = v0 := by
  simp [plant2]

/-- `plant2` reads `v1` at `(a, true, u)`. -/
@[simp] public theorem plant2_true [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, true, u) = v1 := by
  simp [plant2]

private theorem plant2_of_not_hit [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed)
    {q : Salt × Bool × Seed} (hq : ¬ (q.1 = a ∧ q.2.2 = u)) :
    plant2 a u H v0 v1 q = H q := by
  have h1 : q ≠ (a, true, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  have h0 : q ≠ (a, false, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  simp [plant2, Function.update_of_ne h1, Function.update_of_ne h0]

/-- Planting independent uniform values at unfixed `(a, false, u)` and `(a, true, u)` preserves
`O.toPMF`. -/
public theorem toPMF_bind_plant2
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {P : ℕ} (O : BitFixingOracle (Salt × Bool × Seed) Seed P) (a : Salt) (u : Seed)
    (h0 : (a, false, u) ∉ O.fixed) (h1 : (a, true, u) ∉ O.fixed) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
      (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1) = O.toPMF := by
  calc (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
          (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1)
      = ((O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).map fun v0 =>
          Function.update H (a, false, u) v0).bind fun H =>
            (PMF.uniformOfFintype Seed).map fun v1 => Function.update H (a, true, u) v1) := by
          simp only [plant2, pmf_norm, Function.comp_def]
    _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform h0, O.toPMF_bind_update_uniform h1]

/-- Probability that `p` run against `H` ever queries `(a, _, u)`. -/
@[expose] public noncomputable def latchHitProb [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) : ℝ :=
  predHitProb H (fun (a', _, u') => decide (a' = a ∧ u' = u)) p

/-- Difference bound for `plant2` via `ProbOracleComp.abs_run_agree_sub_le`. -/
public theorem abs_prob_plant2_sub_le [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u v0 v1 : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    |Pr[p.run fun q => pure (plant2 a u H v0 v1 q)] - Pr[p.run fun q => pure (H q)]| ≤
      latchHitProb H a u p :=
  abs_run_agree_sub_le (plant2 a u H v0 v1) H (fun (a', _, u') => decide (a' = a ∧ u' = u))
    (fun ⟨_, _, _⟩ hq => plant2_of_not_hit a u H v0 v1 (by simpa using hq)) p

/-- Summing `latchHitProb H a u p` over all seeds `u : Seed` is bounded by `p`'s query count. -/
public theorem sum_latchHitProb_le [Fintype Seed] [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool} {n : ℕ}
    (hp : p.IsQueryBounded n) :
    ∑ u : Seed, latchHitProb H a u p ≤ (n : ℝ) := by
  have heq (u : Seed) :
      latchHitProb H a u p =
        predHitProb H (fun (a', _, u') => decide ((if a' = a then some u' else none) = some u))
          p := by
    refine congrArg (fun pred => predHitProb H pred p) (funext fun ⟨a', _, u'⟩ => ?_)
    by_cases ha : a' = a <;> simp [ha]
  simp_rw [heq]
  exact sum_predHitProb_le H (fun (a', _, u') => if a' = a then some u' else none) hp

end Cslib.Crypto.AIROM.SaltedGGM
