/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.IID
public import Mathlib.Data.List.Forall2
import CslibFrontier.Languages.Probabilistic.Vector
import Mathlib.Data.List.FinRange
import Cslib.Foundations.Control.Monad.IsMonadHom.List

/-!
# Probabilistic list traversal

The support of ordinary `List.mapM` consists exactly of the lists whose entries are supported
by the corresponding calls. The relation also records the exact output length. These are
semantic laws; computational efficiency is provided separately in `Computability.Probabilistic`.

## Main results

* `Cslib.ProbComp.mem_support_mapM_iff`: pointwise support characterizes list traversal.
* `Cslib.ProbComp.mem_support_mapM_range_getD`: every in-bounds entry of a traversed range list lies
  in the support of its corresponding step.
* `Cslib.ProbComp.eval_mapM_splice`: sample a designated coordinate before its surrounding
  traversal without changing the joint distribution.
* `Cslib.ProbComp.eval_mapM_range`: traversing `List.range k` equals pushing `PMF.piFin` through
  `List.ofFn`.
* `Cslib.ProbComp.eval_mapM_range_map`: traversing `List.range k` when each step pushes forward
  an independent finite-type draw `μ i` equals mapping `List.ofFn` over `PMF.pi μ`.
-/

public section

namespace Cslib.ProbComp

/-- The support of list traversal is exactly the pointwise support of the individual calls. -/
theorem mem_support_mapM_iff {α β : Type} (program : α → ProbComp β)
    (inputs : List α) (outputs : List β) :
    outputs ∈ (eval (inputs.mapM program)).support ↔
      List.Forall₂ (fun a b => b ∈ (eval (program a)).support) inputs outputs := by
  induction inputs generalizing outputs with
  | nil => cases outputs <;> simp
  | cons a inputs ih =>
    cases outputs with
    | nil => simp [List.mapM_cons]
    | cons b outputs =>
      simp only [PMF.mem_support_iff] at ih
      simp [List.mapM_cons, ih, and_comm]

/-- Every in-bounds entry `xs.getD i d` of a list in the support of `(List.range k).mapM f` lies
in the support of `f i`. -/
theorem mem_support_mapM_range_getD {β : Type} {k : ℕ} {f : ℕ → ProbComp β}
    {xs : List β} (hxs : xs ∈ (eval ((List.range k).mapM f)).support)
    (d : β) {i : ℕ} (hi : i < k) :
    xs.getD i d ∈ (eval (f i)).support := by
  have hfa := (mem_support_mapM_iff f (List.range k) xs).mp hxs
  have hi1 : i < (List.range k).length := by simpa using hi
  have hi2 : i < xs.length := hfa.length_eq ▸ hi1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  simpa only [List.get_eq_getElem, List.getElem_range] using
    (List.forall₂_iff_get.mp hfa).2 i hi1 hi2

/-- Sampling a designated coordinate before its prefix and suffix preserves the full traversal
law. The three computations use independent randomness, and the returned order is unchanged. -/
theorem eval_mapM_splice {α β : Type} (program : α → ProbComp β)
    (before : List α) (middle : α) (after : List α) :
    eval (do
      let challenge ← program middle
      let front ← before.mapM program
      let back ← after.mapM program
      pure (front ++ challenge :: back)) =
        eval ((before ++ middle :: after).mapM program) := by
  simp only [List.mapM_append, List.mapM_cons, eval_bind, eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm _ _ _

/-- Evaluation commutes with list traversal. -/
theorem eval_mapM {α β : Type} (xs : List α) (program : α → ProbComp β) :
    eval (xs.mapM program) = xs.mapM (eval ∘ program) := by
  exact isMonadHom_eval.map_listMapM program xs

/-- Evaluation commutes with a monadic left fold. -/
theorem eval_foldlM {α β : Type} (xs : List α) (step : β → α → ProbComp β) (init : β) :
    eval (xs.foldlM step init) = xs.foldlM (fun acc a => eval (step acc a)) init := by
  exact isMonadHom_eval.map_listFoldlM step init xs

/-- Traversing `List.range k` draws independent coordinates and returns them in order. -/
theorem eval_mapM_range {β : Type} (k : ℕ) (f : ℕ → ProbComp β) :
    eval ((List.range k).mapM f) =
      (Cslib.Probability.PMF.piFin fun i : Fin k => eval (f i.val)).map List.ofFn := by
  rw [← List.map_coe_finRange_eq_range, List.mapM_map, ← eval_pi_eq_piFin,
    eval_pi_map_ofFn]
  rfl

/-- Traversing `List.range k` where each step `h i` has law `(μ i).map (mapf i)` equals drawing
from `PMF.pi μ` and collecting `List.ofFn fun i => mapf i (X i)`. -/
theorem eval_mapM_range_map {γ δ : Type} [Finite γ] (k : ℕ) (μ : Fin k → PMF γ)
    (h : ℕ → ProbComp δ) (mapf : Fin k → γ → δ)
    (hh : ∀ i : Fin k, eval (h i.val) = (μ i).map (mapf i)) :
    eval ((List.range k).mapM h) =
      (Probability.PMF.pi μ).map fun X => List.ofFn fun i : Fin k => mapf i (X i) := by
  rw [eval_mapM_range, show (fun i : Fin k => eval (h i.val)) = fun i => (μ i).map (mapf i) from
    funext hh, Probability.PMF.piFin_map, PMF.map_comp, Probability.PMF.piFin_eq_pi]
  rfl

end Cslib.ProbComp
