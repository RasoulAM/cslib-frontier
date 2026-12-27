/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseReduction
import CslibFrontier.Algorithms.ShortestPaths.BoundedSearch
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Range

/-!
# Dynamic controllability by reducing away upper-case edges

The rules of Cairo, Hunsberger and Rizzi (called RUL⁻ in the source) generate ordinary edges
(`STNU.ReductionEdge`). A network is dynamically controllable with instantaneous reaction exactly
when the generated edges and the lower-case edges have no negative loop.

`UpperCaseReduction` proves that a potential suffices for a matrix of ordinary edges that is closed
under the rules. The rules can generate infinitely many edges between two time-points, so it remains
to find such a matrix among the generated edges. This file does it by rounds like those of the
source's algorithm.

## Main definitions

* `STNU.LowerOrdinaryEdge`: the generated edges and the lower-case edges, the LO-graph of the
  closure in the source.
* `STNU.IsLowerConsistent`: they have no negative loop.
* `STNU.Generated`: every finite entry of a matrix is the length of a generated edge.
* `STNU.closingArc`: the arcs of the search for a link.
* `STNU.shorten`: one round for a link, with the distances that its search has found
  (`STNU.IsClosing`).
* `STNU.ReducedAt`, `STNU.Finished`: the rules for one link are closed, and stay so.

## Main results

* `STNU.isDynamicallyControllable_iff_isLowerConsistent`: the characterization.
* `STNU.IsLowerConsistent.exists_isReduced`: without negative loops, some matrix of generated edges
  is closed under the rules.
* `STNU.IsClosing.reducedAt_shorten`: after a round for a link, its rules are closed.
* `STNU.IsDynamicallyControllable.exists_isLowerPotential`: in a controllable network, a matrix of
  generated edges has a potential.

## Proof

A round for a link `k` finds the shortest edges into its end that the rules give, by Dijkstra's
algorithm with a potential (`ShortestPaths.exists_boundedDistance`): a time-point is only passed if
its distance is less than `upper k - lower k`. Then it shortens the edges into the activation
(`exists_round`). Later rounds can undo this only if the activation of an unfinished link `j` is at
such a distance. Then `j` comes first (`exists_finish`). There is now a negative edge from the
activation of `j` to that of `k`, so the potential of the activation increases with each link
reached, and none is reached twice.

## Relation to the source

* One direction of the equivalence is the source's Theorem 1. The other follows from its
  Propositions 1 to 3, which are `STNU.IsDynamic.le_of_reductionEdge`.
* The source assumes that activations are executable: see `UpperCaseReduction` for why this is
  needed. Times lie in any linearly ordered commutative group.
* The rounds follow the idea of the source's Algorithm 1: a link that blocks another is finished
  first. The source then returns to the blocked link. Here the search starts again from any
  unfinished link. This is an existence proof and not a program; `Uncertainty.UpperCaseChecker` has
  the program. There is no claim about running time.

## References

* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Table 3, Propositions 1 to 3, Theorem 1 and
  Section 3.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- The ordinary edges that the rules generate, and the lower-case edges. -/
inductive LowerOrdinaryEdge (N : STNU V K G) : Edge V K G → Prop
  | ordinary {p q : V} {w : G} (h : N.ReductionEdge p q w) :
      N.LowerOrdinaryEdge ⟨p, .ordinary, w, q⟩
  | lower (k : K) : N.LowerOrdinaryEdge ⟨N.act k, .lower k, N.lower k, N.tgt k⟩

/-- The generated ordinary edges and the lower-case edges have no negative loop. -/
@[expose] def IsLowerConsistent (N : STNU V K G) : Prop :=
  ∀ u es, (edgeGraph V K G).IsWalk N.LowerOrdinaryEdge u u es → 0 ≤ (edgeGraph V K G).walkWeight es

variable [IsOrderedAddMonoid G]

variable {N : STNU V K G} {O O' : V → V → WithTop G} {k : K}

/-- Every finite entry is the length of a generated edge. -/
@[expose] def Generated (N : STNU V K G) (O : V → V → WithTop G) : Prop :=
  ∀ {p q w}, O p q = (w : G) → N.ReductionEdge p q w

/-- Closed under the rules for the link `k`. -/
structure ReducedAt (N : STNU V K G) (O : V → V → WithTop G) (k : K) : Prop where
  relax {p q : V} : ¬ N.IsContingent q → p ≠ N.tgt k →
    O q (N.tgt k) < (N.upper k - N.lower k : G) → O p (N.tgt k) ≤ O p q + O q (N.tgt k)
  lower {j : K} : j ≠ k → O (N.tgt j) (N.tgt k) < (N.upper k - N.lower k : G) →
    O (N.act j) (N.tgt k) ≤ N.lower j + O (N.tgt j) (N.tgt k)
  upper {p : V} {v : G} : O p (N.tgt k) ≤ v →
    O p (N.act k) ≤ (max (v - N.upper k) (-N.lower k) : G)

/-- A matrix that is closed under the rules for every link is reduced. -/
theorem IsReduced.of_reducedAt (h : ∀ k, N.ReducedAt O k) : N.IsReduced O where
  relax hq hp hv hw hg := ((h _).relax hq hp (hw.trans_lt (WithTop.coe_lt_coe.mpr hg))).trans
    (add_le_add hv hw)
  lower {_ k _} hj hw hg := ((h k).lower hj (hw.trans_lt (WithTop.coe_lt_coe.mpr hg))).trans
    (add_le_add_right hw _)
  upper hv := (h _).upper hv

/-- A link that blocks `k` starts later than `k` in every potential. -/
theorem ReducedAt.act_lt (hr : N.ReducedAt O k) (hN : N.WellFormed) {h : V → G}
    (hh : N.IsLowerPotential O h) {j : K}
    (hg : O (N.act j) (N.tgt k) < (N.upper k - N.lower k : G)) : h (N.act k) < h (N.act j) := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hg.ne_top
  rw [← hu, WithTop.coe_lt_coe] at hg
  have := (hh.ordinary (N.act j) (N.act k)).trans (add_le_add_right (hr.upper hu.symm.le) _)
  have : h (N.act k) ≤ h (N.act j) + max (u - N.upper k) (-N.lower k) := by exact_mod_cast this
  have := hN.lower_pos k
  grind

/-- In a controllable network, generated edges have a potential together with the lower-case
edges. -/
theorem IsDynamicallyControllable.exists_isLowerPotential [Finite V]
    (hdc : N.IsDynamicallyControllable .instantaneous) (hN : N.WellFormed) (hO : N.Generated O) :
    ∃ h, N.IsLowerPotential O h := by
  obtain ⟨h, h₁, h₂⟩ := hdc.exists_potential hN
  refine ⟨h, fun p q => ?_, fun k => (h₂ k).le⟩
  cases e : O p q with
  | top => simp
  | coe w => exact_mod_cast h₁ (hO e)

/-- A matrix of generated edges has a potential together with the lower-case edges. -/
private theorem IsLowerConsistent.exists_isLowerPotential [Finite V] [Finite K]
    (hc : N.IsLowerConsistent) (hO : N.Generated O) : ∃ h, N.IsLowerPotential O h := by
  let p : Edge V K G → Prop := fun e =>
    (∃ p q w, O p q = (w : G) ∧ e = ⟨p, .ordinary, w, q⟩) ∨
      ∃ k, e = ⟨N.act k, .lower k, N.lower k, N.tgt k⟩
  have hp : {e | p e}.Finite :=
    ((Set.finite_range fun x : V × V =>
        (⟨x.1, .ordinary, (O x.1 x.2).untopD 0, x.2⟩ : Edge V K G)).union
      (Set.finite_range fun k =>
        (⟨N.act k, .lower k, N.lower k, N.tgt k⟩ : Edge V K G))).subset <| by
    rintro _ (⟨p, q, w, h, rfl⟩ | ⟨k, rfl⟩)
    exacts [.inl ⟨(p, q), by simp [h]⟩, .inr ⟨k, rfl⟩]
  classical
  have := Fintype.ofFinite V
  obtain ⟨h, hh⟩ := (ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle
    (G := edgeGraph V K G) (p := p) (vs := Finset.univ.toList) (arcs := hp.toFinset.toList)
    (by simp) (by simp) (by simp)).mpr fun ⟨es, hes, hw⟩ => by
      cases es with
      | nil => exact hes
      | cons e es =>
        refine (hc _ _ (hes.1.mono fun e he => ?_)).not_gt hw
        rcases hes.1.mem e he with ⟨p, q, w, h, rfl⟩ | ⟨k, rfl⟩
        exacts [.ordinary (hO h), .lower k]
  refine ⟨h, fun p q => ?_, fun k => hh ⟨N.act k, .lower k, N.lower k, N.tgt k⟩ (.inr ⟨k, rfl⟩)⟩
  cases e : O p q with
  | top => simp
  | coe w => exact_mod_cast hh ⟨p, .ordinary, w, q⟩ (.inl ⟨p, q, w, e, rfl⟩)

/-- The arcs along which the edges into the end of `k` are extended backwards: the lower-case edges
of the other links, and the ordinary edges into an executable time-point, except those from the end
of `k`. -/
@[expose] def closingArc [Fintype K] [DecidableEq K] [DecidableEq V] (N : STNU V K G)
    (O : V → V → WithTop G) (k : K) (p q : V) : WithTop G :=
  if ∃ j, N.tgt j = q then N.linkArc (fun j => if j = k then ⊤ else N.lower j) p q
  else if p = N.tgt k then ⊤ else O p q

/-- `d` has the lengths of generated edges into the end of `k`, closed under *relax* and *lower*. -/
structure IsClosing [Fintype K] [DecidableEq K] [DecidableEq V] (N : STNU V K G)
    (O : V → V → WithTop G) (k : K) (d : V → WithTop G) : Prop where
  le (p : V) : d p ≤ O p (N.tgt k)
  generated {p : V} {w : G} : d p = w → N.ReductionEdge p (N.tgt k) w
  closed (p q : V) : d q < (N.upper k - N.lower k : G) → d p ≤ N.closingArc O k p q + d q

/-- Shorten the edges into the end of `k` to `d`, and those into its activation by *upper*. -/
@[expose] def shorten [DecidableEq V] (N : STNU V K G) (O : V → V → WithTop G) (k : K)
    (d : V → WithTop G) (p q : V) : WithTop G :=
  if q = N.tgt k then d p
  else if q = N.act k then min (O p q) ((d p).map fun v => max (v - N.upper k) (-N.lower k))
  else O p q

section Shorten

variable [DecidableEq V]

omit [IsOrderedAddMonoid G] in
theorem shorten_of_ne {d : V → WithTop G} {p q : V} (h₁ : q ≠ N.tgt k) (h₂ : q ≠ N.act k) :
    N.shorten O k d p q = O p q := by simp [shorten, h₁, h₂]

omit [IsOrderedAddMonoid G] in
theorem shorten_tgt {d : V → WithTop G} (p : V) :
    N.shorten O k d p (N.tgt k) = d p := by
  simp [shorten]

variable [Fintype K] [DecidableEq K]

omit [IsOrderedAddMonoid G] in
/-- A potential of the ordinary and the lower-case edges is one of the arcs of the search. -/
theorem IsLowerPotential.le_closingArc {h : V → G} (hh : N.IsLowerPotential O h) (k : K)
    (p q : V) : (h q : WithTop G) ≤ h p + N.closingArc O k p q := by
  unfold closingArc
  split_ifs with h₁ h₂
  · cases e : N.linkArc (fun j => if j = k then ⊤ else N.lower j) p q with
    | top => simp
    | coe w =>
      obtain ⟨j, rfl, rfl, hj⟩ := exists_of_linkArc_eq e
      rw [← hj]
      split_ifs
      exacts [by simp, by exact_mod_cast hh.lower j]
  · simp
  · exact hh.ordinary p q

omit [IsOrderedAddMonoid G] in
/-- Going backwards along an arc of the search is *relax* or *lower*. -/
theorem Generated.closingArc (hO : N.Generated O) {p q : V} {v w : G}
    (hv : N.closingArc O k p q = v) (hw : N.ReductionEdge q (N.tgt k) w)
    (hg : w < N.upper k - N.lower k) : N.ReductionEdge p (N.tgt k) (v + w) := by
  unfold STNU.closingArc at hv
  split_ifs at hv with h₁ h₂
  · obtain ⟨j, rfl, rfl, hj⟩ := exists_of_linkArc_eq hv
    split_ifs at hj with hjk
    · exact absurd hj WithTop.top_ne_coe
    · obtain rfl := WithTop.coe_injective hj
      exact .lower hjk hw hg
  · exact absurd hv WithTop.top_ne_coe
  · exact .relax h₁ (hO hv) hw hg

omit [IsOrderedAddMonoid G] in
theorem IsClosing.shorten_le {d : V → WithTop G} (hd : N.IsClosing O k d) (p q : V) :
    N.shorten O k d p q ≤ O p q := by
  unfold shorten
  split_ifs with h₁ h₂
  exacts [h₁ ▸ hd.le p, min_le_left _ _, le_rfl]

omit [IsOrderedAddMonoid G] in
theorem IsClosing.generated_shorten {d : V → WithTop G} (hd : N.IsClosing O k d)
    (hO : N.Generated O) : N.Generated (N.shorten O k d) := by
  intro p q w hw
  unfold shorten at hw
  split_ifs at hw with h₁ h₂
  · exact h₁ ▸ hd.generated hw
  · rcases min_choice (O p q) ((d p).map fun v => max (v - N.upper k) (-N.lower k)) with e | e <;>
      rw [e] at hw
    · exact hO hw
    · obtain ⟨v, hv, rfl⟩ := WithTop.map_eq_some_iff.mp hw
      exact h₂ ▸ .upper (hd.generated hv)
  · exact hO hw

/-- The shortened edges are closed under the rules for `k`, if they have a potential. -/
theorem IsClosing.reducedAt_shorten {d : V → WithTop G} (hd : N.IsClosing O k d)
    (hN : N.WellFormed) (hne : N.act k ≠ N.tgt k) {h : V → G}
    (hh : N.IsLowerPotential (N.shorten O k d) h) : N.ReducedAt (N.shorten O k d) k := by
  have hlk := hN.lower_pos k
  have upper {p : V} {v : G} (hv : N.shorten O k d p (N.tgt k) ≤ v) :
      N.shorten O k d p (N.act k) ≤ (max (v - N.upper k) (-N.lower k) : G) := by
    rw [shorten_tgt] at hv
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hv)
    rw [← hu] at hv
    simp only [shorten, ite_eq_right hne, ite_true, ← hu]
    refine (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ?_)
    exact max_le_max (sub_le_sub_right (WithTop.coe_le_coe.mp hv) _) le_rfl
  refine ⟨fun {p q} hq hp hg => ?_, fun {j} hj hg => ?_, upper⟩
  · by_cases hqa : q = N.act k
    · subst hqa
      exfalso
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hg.ne_top
      rw [← hu, WithTop.coe_lt_coe] at hg
      have := (hh.ordinary (N.act k) (N.act k)).trans (add_le_add_right (upper hu.symm.le) _)
      have : h (N.act k) ≤ h (N.act k) + max (u - N.upper k) (-N.lower k) := by
        exact_mod_cast this
      grind
    · rw [shorten_tgt] at hg ⊢
      rw [shorten_tgt, shorten_of_ne (fun e => hq ⟨k, e.symm⟩) hqa]
      have := hd.closed p q hg
      rwa [closingArc, ite_eq_right (show ¬ ∃ j, N.tgt j = q from hq), ite_eq_right hp] at this
  · rw [shorten_tgt] at hg ⊢
    rw [shorten_tgt]
    refine (hd.closed (N.act j) (N.tgt j) hg).trans (add_le_add_left ?_ _)
    rw [closingArc, ite_eq_left ⟨j, rfl⟩]
    exact (N.linkArc_le _ j).trans (by simp [hj])

end Shorten

/-- **One round.** The edges into the end of a link `k` and into its activation can be shortened so
that they are closed under the rules for `k`. -/
private theorem exists_round [Finite V] [Finite K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hc : N.IsLowerConsistent) (hO : N.Generated O) (k : K) :
    ∃ O' : V → V → WithTop G, N.Generated O' ∧ (∀ p q, O' p q ≤ O p q) ∧ N.ReducedAt O' k ∧
      ∀ p q, q ≠ N.tgt k → q ≠ N.act k → O' p q = O p q := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨h, hh⟩ := hc.exists_isLowerPotential hO
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_boundedDistance (hh.le_closingArc k)
    (Δ := fun _ => N.upper k - N.lower k) (R := fun p w => N.ReductionEdge p (N.tgt k) w)
    hO.closingArc (d₀ := fun p => O p (N.tgt k)) hO
  have hd : N.IsClosing O k d := ⟨h₁, h₂, h₃⟩
  obtain ⟨h', hh'⟩ := hc.exists_isLowerPotential (hd.generated_shorten hO)
  exact ⟨_, hd.generated_shorten hO, hd.shorten_le,
    hd.reducedAt_shorten hN (fun e => hA k ⟨k, e.symm⟩) hh',
    fun _ _ => shorten_of_ne⟩

/-- The links in `P` are finished: their rules are closed, and no other link can change that. -/
@[expose] def Finished (N : STNU V K G) (O : V → V → WithTop G) (P : Finset K) : Prop :=
  ∀ k ∈ P, N.ReducedAt O k ∧ ∀ j ∉ P, ¬ O (N.act j) (N.tgt k) < (N.upper k - N.lower k : G)

omit [IsOrderedAddMonoid G] in
/-- A round for an unfinished link leaves the finished ones finished. -/
theorem Finished.of_round (hN : N.WellFormed) (hA : ¬ N.IsContingent (N.act k))
    {P : Finset K} (hP : N.Finished O P) (hk : k ∉ P) (hle : ∀ p q, O' p q ≤ O p q)
    (heq : ∀ p q, q ≠ N.tgt k → q ≠ N.act k → O' p q = O p q) : N.Finished O' P := by
  intro i hi
  have hik : N.tgt i ≠ N.tgt k := fun e => hk (hN.tgt_injective e ▸ hi)
  have e (p : V) : O' p (N.tgt i) = O p (N.tgt i) :=
    heq p _ hik fun e => hA ⟨i, e⟩
  obtain ⟨h, h'⟩ := hP i hi
  refine ⟨⟨fun {p q} hq hp hg => ?_, fun hj hg => ?_, fun hv => ?_⟩, fun j hj => ?_⟩
  · rw [e] at hg ⊢
    rw [e, heq p q (fun e => hq ⟨k, e.symm⟩) fun e => h' k hk (e ▸ hg)]
    exact h.relax hq hp hg
  · rw [e] at hg ⊢
    rw [e]
    exact h.lower hj hg
  · rw [e] at hv
    exact (hle _ _).trans (h.upper hv)
  · rw [e]
    exact h' j hj

/-- **Finishing one more link.** The links in `S` are under way, and `k` was reached last. In every
potential its activation is the highest, so a link that blocks `k` is not in `S`. -/
private theorem exists_finish [Finite V] [Fintype K] [DecidableEq K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hc : N.IsLowerConsistent) {P : Finset K} (n : ℕ) :
    ∀ (O : V → V → WithTop G) (S : Finset K) (k : K), Sᶜ.card = n → N.Generated O →
      N.Finished O P → k ∈ S → k ∉ P →
      (∀ h, N.IsLowerPotential O h → ∀ i ∈ S, h (N.act i) ≤ h (N.act k)) →
      ∃ O' : V → V → WithTop G, ∃ i ∉ P, N.Generated O' ∧ (∀ p q, O' p q ≤ O p q) ∧
        N.Finished O' (insert i P) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro O S k hS hO hP hkS hkP hord
  obtain ⟨O', hO', hle, hred, heq⟩ := exists_round hN hA hc hO k
  have hP' := hP.of_round hN (hA k) hkP hle heq
  by_cases hb : ∃ j ∉ P, O' (N.act j) (N.tgt k) < (N.upper k - N.lower k : G)
  · obtain ⟨j, hj, hg⟩ := hb
    have hlt {h : V → G} (hh : N.IsLowerPotential O' h) : h (N.act k) < h (N.act j) :=
      hred.act_lt hN hh hg
    have hord' {h : V → G} (hh : N.IsLowerPotential O' h) : ∀ i ∈ S, h (N.act i) ≤ h (N.act k) :=
      hord h (hh.anti hle)
    obtain ⟨h, hh⟩ := hc.exists_isLowerPotential hO'
    have hjS : j ∉ S := fun h' => ((hord' hh j h').trans_lt (hlt hh)).false
    obtain ⟨O'', i, hi, h₁, h₂, h₃⟩ := ih (insert j S)ᶜ.card (by
        rw [← hS, Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem hjS]
        have := Finset.card_lt_univ_of_notMem hjS
        omega) O' (insert j S) j rfl hO' hP' (Finset.mem_insert_self j S) hj fun h hh i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      exacts [le_rfl, (hord' hh i hi).trans (hlt hh).le]
    exact ⟨O'', i, hi, h₁, fun p q => (h₂ p q).trans (hle p q), h₃⟩
  · push Not at hb
    refine ⟨O', k, hkP, hO', hle, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hred, fun j hj => (hb j fun h => hj (Finset.mem_insert_of_mem h)).not_gt⟩
    · exact ⟨(hP' i hi).1, fun j hj => (hP' i hi).2 j fun h => hj (Finset.mem_insert_of_mem h)⟩

/-- **The generated edges contain a closed matrix**, if they have no negative loop together with the
lower-case edges. -/
theorem IsLowerConsistent.exists_isReduced [Finite V] (hc : N.IsLowerConsistent)
    (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k)) :
    ∃ O : V → V → WithTop G, N.IsReduced O ∧ (∀ p q, O p q ≤ N.req p q) ∧
      (∀ p q w, O p q = (w : G) → N.ReductionEdge p q w) ∧ ∃ h, N.IsLowerPotential O h := by
  classical
  have := Finite.of_injective N.tgt hN.tgt_injective
  have := Fintype.ofFinite K
  suffices ∀ n (P : Finset K) (O : V → V → WithTop G), Pᶜ.card = n → N.Generated O →
      (∀ p q, O p q ≤ N.req p q) → N.Finished O P → ∃ O : V → V → WithTop G,
        N.Generated O ∧ (∀ p q, O p q ≤ N.req p q) ∧ ∀ k, N.ReducedAt O k by
    obtain ⟨O, h₁, h₂, h₃⟩ := this _ ∅ N.req rfl .requirement (fun _ _ => le_rfl)
      (by simp [Finished])
    exact ⟨O, .of_reducedAt h₃, h₂, fun _ _ _ => h₁, hc.exists_isLowerPotential h₁⟩
  intro n
  induction n with
  | zero =>
    intro P O hP h₁ h₂ h₃
    obtain rfl : P = Finset.univ := by simpa using hP
    exact ⟨O, h₁, h₂, fun k => (h₃ k (Finset.mem_univ k)).1⟩
  | succ n ih =>
    intro P O hP h₁ h₂ h₃
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < Pᶜ.card by omega)
    obtain ⟨O', i, hi, h₁', hle, h₃'⟩ := exists_finish hN hA hc _ O {k} k rfl h₁ h₃
      (Finset.mem_singleton_self k) (Finset.mem_compl.mp hk) (by simp)
    exact ih (insert i P) O' (by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hi]
      rw [Finset.card_compl] at hP
      omega) h₁' (fun p q => (hle p q).trans (h₂ p q)) h₃'

/-- **The reduction rules decide dynamic controllability**
(after [CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018]): a network with executable activations
is dynamically controllable with instantaneous reaction if and only if the ordinary edges that the
rules generate and the lower-case edges have no negative loop. The condition suffices by Theorem 1
of the source, and it is necessary because the rules are sound. -/
theorem isDynamicallyControllable_iff_isLowerConsistent [Finite V] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) :
    N.IsDynamicallyControllable .instantaneous ↔ N.IsLowerConsistent := by
  refine ⟨fun h u es hw => ?_, fun hc => ?_⟩
  · obtain ⟨s, h₁, h₂⟩ := h.exists_potential hN
    have hs : (edgeGraph V K G).IsFeasiblePotential N.LowerOrdinaryEdge s := by
      rintro _ (h | k)
      exacts [h₁ h, (h₂ k).le]
    exact hs.walkWeight_nonneg hw
  · obtain ⟨O, h₁, h₂, -, h, hh⟩ := hc.exists_isReduced hN hA
    exact h₁.isDynamicallyControllable hN hA h₂ hh

end Cslib.Algorithms.TemporalNetworks.STNU
