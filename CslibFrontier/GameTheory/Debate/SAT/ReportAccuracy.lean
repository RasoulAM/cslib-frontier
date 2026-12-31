/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# Accuracy of short debates

The criterion of [HeckettCostaWaldchen2026, Section 2] asks for reports near one and zero.
Equal report distributions bound the total success probability for any disjoint acceptance
sets. This event bound is a deduction here. A missing report contributes to neither success event.

Apply `Protocol.reportEventProb_add_le_one` to the equilibrium in `exists_sparse_threeSAT`
with the two disjoint sets of acceptable reports.

## Main definitions

* `Protocol.reportEventProb`

## Main results

* `Protocol.reportEventProb_add_le_one`

## References

* [HeckettCostaWaldchen2026, Section 2, p. 4, and Section 3, pp. 7 to 8]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL
noncomputable section

variable {N : ℕ}

variable {ι Msg Str : Type} (P : Protocol ι Msg Str) (F : CNF (Fin N))
  (β : ∀ j, ∀ h : Context N Msg Str, Act N Msg Str ι j h → ℝ)

open Classical in
/-- Probability of returning a real report in `A` when starting from target `l`.
A missing report contributes zero. -/
@[expose] def Protocol.reportEventProb (l : Lit N) (A : Set ℝ) : ℝ :=
  ∑ z : Terminal (P.treeFrom F P.depth (rootState (some l))),
    if P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog ∈ some '' A then
      terminalProbBehavior β z
    else 0

private def reports (l : Lit N) : Finset (Option ℝ) :=
  univ.image fun z : Terminal (P.treeFrom F P.depth (rootState (some l))) =>
    P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog

open Classical in
private theorem event_sum (l : Lit N) (A : Set ℝ) {S : Finset (Option ℝ)}
    (h : reports P F l ⊆ S) :
    P.reportEventProb F β l A =
      ∑ r ∈ S, if r ∈ some '' A then P.reportProb F β l r else 0 := by
  let f (z : Terminal (P.treeFrom F P.depth (rootState (some l)))) :=
    P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog
  have hm (z) (hz : z ∈ univ) : f z ∈ S := h (mem_image_of_mem _ hz)
  rw [Protocol.reportEventProb, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Protocol.reportProb, ← sum_filter, ite_sum_zero]
  refine sum_congr rfl fun z hz => ?_
  have he : f z = r := (mem_filter.mp hz).2
  unfold f at he
  rw [he]

variable {P F β}

/-- Agreement on individual reports implies agreement on every event. -/
theorem Protocol.reportEventProb_eq_of_reportProb_eq {l l' : Lit N}
    (h : P.reportProb F β l = P.reportProb F β l') (A : Set ℝ) :
    P.reportEventProb F β l A = P.reportEventProb F β l' A := by
  let S := reports P F l ∪ reports P F l'
  rw [event_sum P F β l A (S := S) subset_union_left,
    event_sum P F β l' A (S := S) subset_union_right, h]

/-- Under equal report laws, disjoint sets of successful answers have total probability
at most one, even when one of the targets is never asked. -/
theorem Protocol.reportEventProb_add_le_one {l l' : Lit N}
    (hβ : ∀ j, IsBehaviorStrategy (H := fun _ : ι => Context N Msg Str) (β j))
    (h : P.reportProb F β l = P.reportProb F β l') {A B : Set ℝ} (hd : Disjoint A B) :
    P.reportEventProb F β l A + P.reportEventProb F β l' B ≤ 1 := by
  rw [Protocol.reportEventProb_eq_of_reportProb_eq h, Protocol.reportEventProb,
    Protocol.reportEventProb, ← sum_add_distrib,
    ← sum_terminalProbBehavior hβ (P.treeFrom F P.depth (rootState (some l')))]
  refine sum_le_sum fun z _ => ?_
  have h0 := terminalProbBehavior_nonneg hβ z
  have hd' := Set.disjoint_image_of_injective (Option.some_injective ℝ) hd
  split_ifs with ha hb <;> first | linarith | exact (Set.disjoint_left.mp hd' ha hb).elim

end

end Cslib.GameTheory.Debate.SAT
