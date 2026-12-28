/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionSearch
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Reduction
import Mathlib.Tactic.Linarith

/-!
# Uniform SAT queries for OCT compression

Search a valid family of deletion regions in any order, padding all formulas to the
same arity. The query count includes witness recovery. The size measure adds the
arity, the number of clauses and two. Neither bound measures machine running time.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.run_valid` certifies the answer and bounds the
  number and size of the SAT queries made on the actual search branch.

## References

Adapted from SiliconRaven's
[OCT/Solver.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Solver.lean)
and [OCT/Premises.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Premises.lean).
-/

public section

namespace Cslib.Complexity.OCT.RegionSearch

variable {W H : Type*} [DecidableEq W] [DecidableEq H]

/-- On a list of distinct regions forming a valid reduction, search succeeds exactly when
the compression is feasible. Every returned assignment is valid and every query meets
the SAT promise at the same arity. Only the promoted interior vertices must occur
without repetitions in the input list. -/
theorem run_valid (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h)
    (k r : ℕ) (hr : 0 < r) (hwlen : G.w.length ≤ k + 1)
    (rs : List (Finset H)) (hn : rs.Nodup) (nd : ∀ J ∈ rs, (G.h.filter (· ∈ J)).Nodup)
    (h : Reduction.Valid G k ((k + 1) ⌈/⌉ r) rs.toFinset)
    (dec : SatSearch.SAT) (ok : SatSearch.Spec dec) :
    let n := Reduction.paddingFactor * (k + 1) * r
    let t := run dec G hw hh k n rs
    (t.answer.isSome = true ↔ Solves G k) ∧
      (∀ a, t.answer = some a → Iterative.Good G k a) ∧
      t.queries.length ≤ maxRegions (k + 1) ((k + 1) ⌈/⌉ r) * (n + 1) ∧
      ∀ q ∈ t.queries, q.arity = n ∧ Counter.Width3 q.formula ∧ SatSearch.Covers q.formula ∧
        q.formula.length ≤ clauseCap n ∧ n + q.formula.length + 2 ≤ (n + 2) ^ 9 := by
  let n := Reduction.paddingFactor * (k + 1) * r
  obtain ⟨hit, good⟩ := run_spec dec G hw hh k n ok rs
  obtain ⟨len, queries⟩ := run_bounds dec G hw hh k n rs
  have size (J : Finset H) (hj : J ∈ rs) :
      max (CNF.labels (CNF.region G J)).length n = n := by
    rw [CNF.labels_length, CNF.region_length G J (fun v _ => hh v) (nd J hj)]
    exact max_eq_right ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hwlen _)).trans
      (h.padded hr (List.mem_toFinset.mpr hj)))
  refine ⟨hit.trans ?_, good, len.trans ?_, fun q hq => ?_⟩
  · simpa only [List.mem_toFinset] using h.correct.symm
  · have he : rs.map (fun J => max (CNF.labels (CNF.region G J)).length n + 1) =
        rs.map (fun _ => n + 1) := List.map_congr_left fun J hJ => by rw [size J hJ]
    have count := h.count
    rw [List.toFinset_card_of_nodup hn] at count
    rw [he]
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Nat.mul_le_mul_right (n + 1) count
  · obtain ⟨w, c, l, J, hJ, e⟩ := queries q hq
    have ha := e.trans (size J hJ)
    have cap := l.trans_eq (congrArg clauseCap ha)
    refine ⟨ha, w, c, cap, ?_⟩
    calc
      n + q.formula.length + 2 ≤ 128 * (n + 2) ^ 2 := by
        unfold clauseCap at cap
        nlinarith only [cap, Nat.zero_le n]
      _ ≤ (n + 2) ^ 7 * (n + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 7)
      _ = _ := (pow_add (n + 2) 7 2).symm

end Cslib.Complexity.OCT.RegionSearch
