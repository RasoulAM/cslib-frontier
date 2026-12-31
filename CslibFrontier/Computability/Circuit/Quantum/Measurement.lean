/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Input

/-!
# Final measurement after register extension and classical gates

Two ways to change a circuit leave its measurement law determined by the original circuit:
adding untouched wires fixes their output bits, and appending reversible classical gates permutes
the basis outcomes.

## Main results

* `Cslib.Quantum.measure_ofCodes_of_width_le`: widening preserves the prefix measurement and
  appends the untouched input bits.
* `Cslib.Quantum.measure_run_append_classical`: classical postprocessing pushes forward the full
  measurement law.

## References

Original circuit-model infrastructure factored out of `DeferredRounds` and
`DeferredRoundsHadamard`.
-/

public section

namespace Cslib.Quantum

open GateCode

/-- Widening a circuit's register preserves `Circuit.measure` on the prefix `0 .. w₁ - 1` and
leaves wires `w₁ .. w₂ - 1` fixed at their initial basis bits. -/
theorem measure_ofCodes_of_width_le {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₁) (x : Fin w₂ → Bool) :
    Circuit.measure (Circuit.ofCodes w₂ gs) x =
      (Circuit.measure (Circuit.ofCodes w₁ gs)
        (x ∘ blockEmb 0 (by omega : 0 + w₁ ≤ w₂))).map
        fun z => glue (blockEmb 0 (by omega : 0 + w₁ ≤ w₂)) z x := by
  have h0 : 0 + w₁ ≤ w₂ := by omega
  set e := blockEmb 0 h0
  have hmap : Circuit.ofCodes w₂ gs = Circuit.mapWires e (Circuit.ofCodes w₁ gs) := by
    have h := Circuit.ofCodes_map_shift h0 hgs
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  have hrun : (Circuit.ofCodes w₂ gs).run x =
      embedState e x ((Circuit.ofCodes w₁ gs).run (x ∘ e)) := by
    rw [Circuit.run, Circuit.run, hmap]
    conv_lhs => rw [← glue_self e x]
    rw [← embedState_ket, Circuit.eval_mapWires_embedState]
  ext y
  rw [Circuit.measure_apply, hrun, embedState_apply, PMF.map_apply, tsum_fintype]
  by_cases hA : AgreeOff e y x
  · rw [ite_eq_left hA, Finset.sum_eq_single (y ∘ e)
      (fun z _ hne => by rw [ite_eq_right fun h => hne (by rw [h, glue_comp])])
      (fun h => (h (Finset.mem_univ _)).elim),
      ite_eq_left (glue_comp_of_agreeOff hA).symm, Circuit.measure_apply]
  · rw [ite_eq_right hA, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun z _ => by
      rw [ite_eq_right fun h => hA fun j hj => by rw [h, glue_of_not e z x hj]]

/-- Appending a classical reversible gate list pushes forward `Circuit.measure` by
`classicalRun`. -/
theorem measure_run_append_classical {W : ℕ} (gs post : List GateCode)
    (hpost : IsClassical W post) (x : Fin W → Bool) :
    Circuit.measure (Circuit.ofCodes W (gs ++ post)) x =
      (Circuit.measure (Circuit.ofCodes W gs) x).map (classicalRun post) := by
  ext y
  rw [Circuit.measure_apply, PMF.map_apply, tsum_fintype, Circuit.run, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_ofCodes_apply hpost,
    Finset.sum_eq_single (classicalUnrun post y)]
  · simp [classicalRun_classicalUnrun hpost, Circuit.measure_apply, Circuit.run]
  · intro z _ hne
    exact ite_eq_right fun h => hne (by rw [h, classicalUnrun_classicalRun hpost])
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Cslib.Quantum
