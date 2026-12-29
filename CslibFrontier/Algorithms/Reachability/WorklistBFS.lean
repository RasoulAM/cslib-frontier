/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Worklist breadth-first search with early stopping

Computable multi-source layer-by-layer breadth-first search over finite graphs represented by a
successor list `step : V → List V`.

Unlike `Cslib.Reachability.search` (`CslibFrontier/Algorithms/Reachability/BreadthFirst.lean`,
fixed oblivious round count for polytime certificates) and `Cslib.Reachability.findWalk`
(`CslibFrontier/Algorithms/Reachability/ShortestWalk.lean`, dense enumeration over the full vertex
list), `worklistBFS` tracks the frontier over sparse successor lists and exits as soon as
`frontier` becomes empty. This keeps kernel evaluation (`by decide`) fast when instantiated with
coarse or exponential state-space upper bounds `fuel`.

## Main definitions

* `Cslib.Reachability.worklistBFS`: fuel-bounded multi-source worklist BFS with empty-frontier
  early termination.

## Main results

* `Cslib.Reachability.prefix_worklistBFS`: `visited` is a prefix of the returned list, preserving
  initial vertex order (including index `0`).
* `Cslib.Reachability.subset_worklistBFS`: initially visited vertices remain in the result.
* `Cslib.Reachability.nodup_worklistBFS`: `worklistBFS` preserves duplicate-freeness of `visited`.
* `Cslib.Reachability.worklistBFS_subset_reachable`: every returned vertex is reachable from some
  start vertex.
* `Cslib.Reachability.mem_worklistBFS_iff`: when `Fintype.card V ≤ fuel`,
  `worklistBFS step fuel starts.dedup starts.dedup` computes the exact set of vertices reachable
  from `starts`.
-/

public section

namespace Cslib.Reachability

/-- Computable layer-by-layer worklist BFS over `List` states with structural recursion on `fuel`.
Stops immediately once `frontier` becomes empty, visiting only vertices reachable from `starts`. -/
@[expose] def worklistBFS {V : Type*} [DecidableEq V]
    (step : V → List V) : ℕ → List V → List V → List V
  | 0, visited, _ => visited
  | _ + 1, visited, [] => visited
  | n + 1, visited, frontier =>
    let next := ((frontier.flatMap step).filter fun v => !decide (v ∈ visited)).dedup
    worklistBFS step n (visited ++ next) next

/-- `visited` is a prefix of `worklistBFS step fuel visited frontier`, so initially visited
vertices preserve their positions (including index `0` when `visited` is nonempty). -/
theorem prefix_worklistBFS {V : Type*} [DecidableEq V]
    (step : V → List V) :
    ∀ (fuel : ℕ) (visited frontier : List V),
      visited <+: worklistBFS step fuel visited frontier
  | 0, visited, _ => List.prefix_refl visited
  | _ + 1, visited, [] => List.prefix_refl visited
  | n + 1, visited, _ :: _ =>
    (List.prefix_append visited _).trans (prefix_worklistBFS step n (visited ++ _) _)

/-- Every vertex already in `visited` remains in `worklistBFS step fuel visited frontier`. -/
theorem subset_worklistBFS {V : Type*} [DecidableEq V]
    (step : V → List V) (fuel : ℕ) (visited frontier : List V) {x : V}
    (hx : x ∈ visited) : x ∈ worklistBFS step fuel visited frontier :=
  (prefix_worklistBFS step fuel visited frontier).subset hx

private theorem nodup_visited_append_next {V : Type*} [DecidableEq V]
    (step : V → List V) {visited frontier : List V} (hnd : visited.Nodup) :
    (visited ++ ((frontier.flatMap step).filter fun v => !decide (v ∈ visited)).dedup).Nodup := by
  refine List.nodup_append.mpr ⟨hnd, List.nodup_dedup _, fun x hx y hy heq => ?_⟩
  subst heq
  have hfilt := (List.mem_filter.mp (List.mem_dedup.mp hy)).2
  simp [hx] at hfilt

/-- `worklistBFS` preserves duplicate-freeness of `visited`. -/
theorem nodup_worklistBFS {V : Type*} [DecidableEq V]
    (step : V → List V) :
    ∀ (fuel : ℕ) {visited : List V} (frontier : List V),
      visited.Nodup → (worklistBFS step fuel visited frontier).Nodup
  | 0, _, _, hnd => hnd
  | _ + 1, _, [], hnd => hnd
  | n + 1, _, _ :: _, hnd =>
    nodup_worklistBFS step n _ (nodup_visited_append_next step hnd)

/-- Every vertex returned by `worklistBFS` is reachable from `starts` when both `visited` and
`frontier` contain only vertices reachable from `starts`. -/
theorem worklistBFS_subset_reachable {V : Type*} [DecidableEq V]
    (step : V → List V) (starts : List V) :
    ∀ (fuel : ℕ) (visited frontier : List V),
      (∀ u ∈ visited, ∃ s ∈ starts, Relation.ReflTransGen (fun a b => b ∈ step a) s u) →
      (∀ u ∈ frontier, ∃ s ∈ starts, Relation.ReflTransGen (fun a b => b ∈ step a) s u) →
      ∀ t ∈ worklistBFS step fuel visited frontier,
        ∃ s ∈ starts, Relation.ReflTransGen (fun a b => b ∈ step a) s t
  | 0, _, _, hvis, _, t, ht => hvis t ht
  | _ + 1, _, [], hvis, _, t, ht => hvis t ht
  | n + 1, visited, u :: rest, hvis, hfr, t, ht => by
    dsimp only [worklistBFS] at ht
    have hnext : ∀ v ∈ (((u :: rest).flatMap step).filter fun v => !decide (v ∈ visited)).dedup,
        ∃ s ∈ starts, Relation.ReflTransGen (fun a b => b ∈ step a) s v := by
      intro v hv
      rw [List.mem_dedup, List.mem_filter, List.mem_flatMap] at hv
      obtain ⟨⟨x, hx, hstep⟩, _⟩ := hv
      obtain ⟨s, hs, hpath⟩ := hfr x hx
      exact ⟨s, hs, Relation.ReflTransGen.tail hpath hstep⟩
    refine worklistBFS_subset_reachable step starts n _ _ (fun x hx => ?_) hnext t ht
    rcases List.mem_append.mp hx with h | h
    · exact hvis x h
    · exact hnext x h

private theorem worklistBFS_nil {V : Type*} [DecidableEq V]
    (step : V → List V) (fuel : ℕ) (visited : List V) :
    worklistBFS step fuel visited [] = visited := by
  cases fuel <;> rfl

private theorem worklistBFS_closed {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → List V) :
    ∀ (fuel : ℕ) (visited frontier : List V),
      visited.Nodup →
      Fintype.card V ≤ fuel + visited.length →
      (∀ u ∈ visited, u ∉ frontier → ∀ v ∈ step u, v ∈ visited) →
      ∀ u ∈ worklistBFS step fuel visited frontier,
        ∀ v ∈ step u, v ∈ worklistBFS step fuel visited frontier
  | 0, visited, _, hnd, hcard, _, _, _, v, _ => by
    dsimp only [worklistBFS]
    have hlen : Fintype.card V ≤ visited.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd]
      omega
    have huniv : visited.toFinset = Finset.univ :=
      Finset.eq_univ_of_card visited.toFinset (le_antisymm (Finset.card_le_univ _) hlen)
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  | _ + 1, visited, [], _, _, hclosed, u, hu, v, hv =>
    hclosed u hu (by simp) v hv
  | n + 1, visited, a :: rest, hnd, hcard, hclosed, u, hu, v, hv => by
    dsimp only [worklistBFS] at hu ⊢
    set next := (((a :: rest).flatMap step).filter fun w => !decide (w ∈ visited)).dedup
    have hnd' : (visited ++ next).Nodup := nodup_visited_append_next step hnd
    have hclosed' : ∀ x ∈ visited ++ next, x ∉ next → ∀ y ∈ step x, y ∈ visited ++ next := by
      intro x hx hx_not y hy
      have hx_vis : x ∈ visited := by
        rcases List.mem_append.mp hx with h | h
        · exact h
        · exact absurd h hx_not
      by_cases hx_fr : x ∈ a :: rest
      · by_cases hy_vis : y ∈ visited
        · exact List.mem_append_left _ hy_vis
        · refine List.mem_append_right _ ?_
          rw [List.mem_dedup, List.mem_filter, List.mem_flatMap]
          exact ⟨⟨x, hx_fr, hy⟩, by simp [hy_vis]⟩
      · exact List.mem_append_left _ (hclosed x hx_vis hx_fr y hy)
    cases hne : next with
    | nil =>
      rw [hne, List.append_nil, worklistBFS_nil] at hu
      rw [List.append_nil, worklistBFS_nil]
      have := hclosed' u (by simp [hu]) (by simp [hne]) v hv
      simpa [hne] using this
    | cons b bs =>
      have hlen_next : 1 ≤ next.length := by rw [hne]; simp
      have hcard' : Fintype.card V ≤ n + (visited ++ next).length := by
        rw [List.length_append]
        omega
      rw [← hne]
      exact worklistBFS_closed step n (visited ++ next) next hnd' hcard' hclosed' u hu v hv

/-- When `Fintype.card V ≤ fuel`, `worklistBFS step fuel starts.dedup starts.dedup` contains
exactly the vertices reachable from `starts` along `step`. -/
theorem mem_worklistBFS_iff {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → List V) (starts : List V) {fuel : ℕ}
    (hfuel : Fintype.card V ≤ fuel) (t : V) :
    t ∈ worklistBFS step fuel starts.dedup starts.dedup ↔
      ∃ s ∈ starts, Relation.ReflTransGen (fun a b => b ∈ step a) s t := by
  constructor
  · intro ht
    exact worklistBFS_subset_reachable step starts fuel starts.dedup starts.dedup
      (fun u hu => ⟨u, List.mem_dedup.mp hu, Relation.ReflTransGen.refl⟩)
      (fun u hu => ⟨u, List.mem_dedup.mp hu, Relation.ReflTransGen.refl⟩) t ht
  · rintro ⟨s, hs, hpath⟩
    have hstarts : s ∈ worklistBFS step fuel starts.dedup starts.dedup :=
      subset_worklistBFS step fuel starts.dedup starts.dedup (List.mem_dedup.mpr hs)
    have hclosed := worklistBFS_closed step fuel starts.dedup starts.dedup
      (List.nodup_dedup _) (le_trans hfuel (Nat.le_add_right _ _))
      (fun u hu hnot => absurd hu hnot)
    induction hpath with
    | refl => exact hstarts
    | tail _ hstep ih => exact hclosed _ ih _ hstep

end Cslib.Reachability
