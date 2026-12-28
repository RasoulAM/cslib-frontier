/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear-equation characterization of additive subgroups over prime fields

For a finite index type `ι` and a prime `q`, every additive subgroup `W : AddSubgroup (ι → ZMod q)`
is a `ZMod q`-subspace via `AddSubgroup.toZModSubmodule`, so every vector outside `W` is separated
from `W` by a `ZMod q`-linear functional (`Submodule.exists_le_ker_of_notMem`). Expressing each
such functional on the standard basis `Pi.single i 1` exhibits `W` as the exact solution set of
finitely many homogeneous linear equations `∑ i, c i * v i = 0`.

## Main results

* `Cslib.ForMathlib.ZMod.addSubgroup_zmod_prime_eq_inter_dot_zero`: every additive subgroup of
  `ι → ZMod q` (finite `ι`, prime `q`) equals `{v | ∀ c ∈ s, ∑ i, c i * v i = 0}` for some
  `s : Finset (ι → ZMod q)`.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- Every additive subgroup `W` of `ι → ZMod q` (for finite `ι` and prime `q`) is the solution set
of finitely many homogeneous linear equations `∑ i, c i * v i = 0`. -/
theorem addSubgroup_zmod_prime_eq_inter_dot_zero {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : q.Prime) (W : AddSubgroup (ι → ZMod q)) :
    ∃ s : Finset (ι → ZMod q), ∀ v : ι → ZMod q, v ∈ W ↔ ∀ c ∈ s, ∑ i : ι, c i * v i = 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let S : Submodule (ZMod q) (ι → ZMod q) := AddSubgroup.toZModSubmodule q W
  refine ⟨Finset.univ.filter fun c => ∀ w ∈ W, ∑ i : ι, c i * w i = 0, fun v =>
    ⟨fun hv c hc => (Finset.mem_filter.mp hc).2 v hv, fun hv => by_contra fun hvW => ?_⟩⟩
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem (p := S) hvW
  have hdot (w : ι → ZMod q) : ∑ i : ι, f (Pi.single i 1) * w i = f w := by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  exact hfv <| (hdot v).symm.trans <| hv _ <| Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun w hw => (hdot w).trans (LinearMap.mem_ker.mp (hker hw))⟩

end Cslib.ForMathlib.ZMod

end
