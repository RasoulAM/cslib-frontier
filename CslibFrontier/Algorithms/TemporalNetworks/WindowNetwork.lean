/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.DecouplingWindows
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Algebra.Order.Group.Int -- shake: keep (`IsOrderedAddMonoid ℤ`, by instance search)
import Mathlib.Basic.Finite.Sum

/-!
# Endpoint networks for temporal windows

An endpoint network represents the lower and upper endpoints of each event as separate vertices
with a shared reference. Local constraints act on both endpoint schedules, and cross-owner
constraints bound the gap from a lower endpoint to an upper endpoint.

## Main definitions

* `windowNetwork`: the distance-constraint matrix on the endpoint vertices.

## Main results

* `exists_isDecoupling_hasTimeWindows_iff_windowNetwork`: feasible endpoint potentials describe
  exactly the attained windows of decouplings.
* `exists_isDecoupling_hasTimeWindows_midpoints`: attained integer windows are closed under
  rounding the midpoint of every endpoint down, and under rounding every endpoint up.
* `exists_isShortestDistanceMatrix_windowNetwork`: on a finite event set, shortest distances
  exist when they do in the original network. The original distances through the reference bound
  each lower-to-upper distance.

## References

This is an independent formulation using the window characterization in
`CslibFrontier.Algorithms.TemporalNetworks.DecouplingWindows` and the closed-walk criterion in
`CslibFrontier.Algorithms.ShortestPaths.Closure`.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

variable {V ι G : Type*} [DecidableEq V] [DecidableEq ι]

/-- Duplicate the ordinary vertices into lower and upper endpoints with one shared reference.
Keep local bounds on each side, cross-owner bounds from lower to upper, and the zero bound
from each upper endpoint to its lower endpoint. -/
@[expose] def windowNetwork [Zero G] (owner : Option V → ι) (D : Option V → Option V → WithTop G) :
    Option (V ⊕ V) → Option (V ⊕ V) → WithTop G
  | none, none => D none none
  | none, some (.inl j) | none, some (.inr j) => D none (some j)
  | some (.inl i), none | some (.inr i), none => D (some i) none
  | some (.inl i), some (.inl j) | some (.inr i), some (.inr j) =>
    if owner (some i) = owner (some j) then D (some i) (some j) else ⊤
  | some (.inl i), some (.inr j) =>
    if owner (some i) = owner (some j) then ⊤ else D (some i) (some j)
  | some (.inr i), some (.inl j) => if i = j then 0 else ⊤

/-- The attained windows of a decoupling are exactly the endpoint potentials of the window
network after subtracting the reference value. -/
theorem exists_isDecoupling_hasTimeWindows_iff_windowNetwork
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (owner : Option V → ι)
    (D : Option V → Option V → WithTop G) (L U : Option V → G) :
    (∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C L U) ↔
      ∃ h, (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h ∧
        (∀ i, L i = h (i.map Sum.inl) - h none) ∧
        (∀ i, U i = h (i.map Sum.inr) - h none) := by
  simp only [exists_isDecoupling_hasTimeWindows_iff, isFeasiblePotential_distanceGraph_iff,
    coe_le_coe_add_iff]
  constructor
  · rintro ⟨hL, hU, hord, hlocal, hcross⟩
    let h : Option (V ⊕ V) → G
      | none => 0
      | some (.inl i) => L (some i)
      | some (.inr i) => U (some i)
    refine ⟨h, ?_, ?_, ?_⟩
    · rintro (_ | (i | i)) (_ | (j | j))
      · simpa only [h, windowNetwork, hL] using (hlocal none none (Or.inl rfl)).1
      · simpa only [h, windowNetwork, hL] using (hlocal none (some j) (Or.inl rfl)).1
      · simpa only [h, windowNetwork, hU] using (hlocal none (some j) (Or.inl rfl)).2
      · simpa only [h, windowNetwork, hL] using (hlocal (some i) none (Or.inr (Or.inl rfl))).1
      · by_cases he : owner (some i) = owner (some j)
        · simpa only [h, windowNetwork, ite_eq_left he] using (hlocal _ _ (Or.inr (Or.inr he))).1
        · simp [windowNetwork, he]
      · by_cases he : owner (some i) = owner (some j)
        · simp [windowNetwork, he]
        · simpa only [h, windowNetwork, ite_eq_right he] using
            hcross (some i) (some j) (by simpa only [IsLocalPair, Option.some_ne_none,
              false_or] using he)
      · simpa only [h, windowNetwork, hU] using (hlocal (some i) none (Or.inr (Or.inl rfl))).2
      · by_cases he : i = j
        · subst j
          simpa only [h, windowNetwork, ite_true, ← WithTop.coe_zero, WithTop.coe_le_coe,
            sub_nonpos] using hord (some i)
        · simp [windowNetwork, he]
      · by_cases he : owner (some i) = owner (some j)
        · simpa only [h, windowNetwork, ite_eq_left he] using (hlocal _ _ (Or.inr (Or.inr he))).2
        · simp [windowNetwork, he]
    · rintro (_ | i) <;> simp [h, hL]
    · rintro (_ | i) <;> simp [h, hU]
  · rintro ⟨h, hh, hL, hU⟩
    refine ⟨by simpa only [Option.map, sub_self] using hL none,
      by simpa only [Option.map, sub_self] using hU none, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · simp only [hL, hU, Option.map, sub_self, le_refl]
      · rw [hL, hU, sub_le_sub_iff_right]
        simpa only [Option.map, windowNetwork, ite_true, ← WithTop.coe_zero, WithTop.coe_le_coe,
          sub_nonpos] using hh (some (.inr i)) (some (.inl i))
    · intro i j hij
      simp only [hL, hU, sub_sub_sub_cancel_right]
      have hpair := And.intro (hh (i.map Sum.inl) (j.map Sum.inl))
        (hh (i.map Sum.inr) (j.map Sum.inr))
      rcases hij with rfl | rfl | he
      · cases j <;> exact hpair
      · cases i <;> exact hpair
      · cases i <;> cases j <;>
          simpa only [Option.map, windowNetwork, ite_eq_left he] using hpair
    · rintro (_ | i) (_ | j) hij
      · exact (hij (Or.inl rfl)).elim
      · exact (hij (Or.inl rfl)).elim
      · exact (hij (Or.inr (Or.inl rfl))).elim
      · have he : owner (some i) ≠ owner (some j) := fun he => hij (Or.inr (Or.inr he))
        rw [hL, hU, sub_sub_sub_cancel_right]
        simpa only [Option.map, windowNetwork, ite_eq_right he] using
          hh (some (.inl i)) (some (.inr j))

omit [DecidableEq V] [DecidableEq ι] in
/-- For the same owner map and integer network, two attained window pairs give two more attained
pairs by averaging corresponding endpoints. Round all endpoints down in one pair and all
endpoints up in the other. Both pairs use the original reference. -/
theorem exists_isDecoupling_hasTimeWindows_midpoints {owner : Option V → ι}
    {D : Option V → Option V → WithTop ℤ} {L₁ U₁ L₂ U₂ : Option V → ℤ}
    (h₁ : ∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C L₁ U₁)
    (h₂ : ∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C L₂ U₂) :
    (∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C
      (fun i => (L₁ i + L₂ i) / 2) (fun i => (U₁ i + U₂ i) / 2)) ∧
    (∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C
      (fun i => (L₁ i + L₂ i + 1) / 2) (fun i => (U₁ i + U₂ i + 1) / 2)) := by
  classical
  let G := distanceGraph (windowNetwork owner D)
  obtain ⟨s, hs, hsL, hsU⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D _ _).mp h₁
  obtain ⟨t, ht, htL, htU⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D _ _).mp h₂
  let a (v : Option (V ⊕ V)) := s v - s none
  let b (v : Option (V ⊕ V)) := t v - t none
  have ha : G.IsFeasiblePotential (fun _ => True) a :=
    (ArcGraph.isFeasiblePotential_add_const_iff (-s none)).mpr hs
  have hb : G.IsFeasiblePotential (fun _ => True) b :=
    (ArcGraph.isFeasiblePotential_add_const_iff (-t none)).mpr ht
  have attain (round : ℤ → ℤ → ℤ) (hzero : round 0 0 = 0)
      (hr : G.IsFeasiblePotential (fun _ => True) (fun v => round (a v) (b v))) :
      ∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C
        (fun i => round (L₁ i) (L₂ i)) (fun i => round (U₁ i) (U₂ i)) := by
    have href : round (a none) (b none) = 0 := by
      simpa only [a, b, sub_self] using hzero
    have endpoints (f : V → V ⊕ V) {A B : Option V → ℤ}
        (hA : ∀ i, A i = a (i.map f)) (hB : ∀ i, B i = b (i.map f)) (i : Option V) :
        round (A i) (B i) = round (a (i.map f)) (b (i.map f)) - round (a none) (b none) := by
      rw [hA, hB, href, sub_zero]
    exact (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D _ _).mpr
      ⟨_, hr, endpoints Sum.inl hsL htL, endpoints Sum.inr hsU htU⟩
  exact ⟨attain (fun x y => (x + y) / 2) rfl (ha.floorMidpoint hb),
    attain (fun x y => (x + y + 1) / 2) rfl (ha.ceilMidpoint hb)⟩

/-- Shortest distances in the original network give shortest distances in the window network.
Each lower-to-upper distance is at most the original distance to the reference plus the
original distance from the reference. -/
theorem exists_isShortestDistanceMatrix_windowNetwork [Finite V]
    [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] (owner : Option V → ι)
    {D d : Option V → Option V → WithTop G} (hd : IsShortestDistanceMatrix D d) :
    ∃ e, IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      ∀ i j, e (some (.inl i)) (some (.inr j)) ≤ d (some i) none + d none (some j) := by
  -- Forgetting the endpoint labels sends every zero step to a diagonal entry.
  let proj (i : Option (V ⊕ V)) := i.map (Sum.elim id id)
  have hp : IsDistanceMatrix (fun i j => d (proj i) (proj j)) :=
    ⟨fun _ => hd.self _, fun _ _ _ => hd.tri _ _ _⟩
  have hle (i j) : d (proj i) (proj j) ≤ windowNetwork owner D i j := by
    rcases i with _ | (i | i) <;> rcases j with _ | (j | j) <;>
      simp only [proj, Option.map, Sum.elim_inl, Sum.elim_inr, id_eq, windowNetwork, hd.le]
    all_goals split_ifs <;> simp_all only [hd.le, hd.self, le_refl, le_top]
  obtain ⟨e, he⟩ := (exists_isShortestDistanceMatrix_iff_walkWeight_nonneg
    (D := windowNetwork owner D)).mpr (fun v _ hw => by
      have h := hp.le_walkWeight hle hw
      rw [hd.self] at h
      exact_mod_cast h)
  -- On either copy, a cross-owner arc can be completed by one zero step.
  let l (i : Option V) : Option (V ⊕ V) := i.map Sum.inl
  let u (i : Option V) : Option (V ⊕ V) := i.map Sum.inr
  have hedge (i j : Option V) : e (l i) (l j) ≤ D i j ∧ e (u i) (u j) ≤ D i j := by
    rcases i with _ | i
    · cases j <;> exact ⟨he.le _ _, he.le _ _⟩
    rcases j with _ | j
    · exact ⟨he.le _ _, he.le _ _⟩
    by_cases hij : owner (some i) = owner (some j)
    · simpa only [l, u, Option.map, windowNetwork, ite_eq_left hij] using
        And.intro (he.le (some (.inl i)) (some (.inl j))) (he.le (some (.inr i)) (some (.inr j)))
    have hzero (k : V) : e (u (some k)) (l (some k)) ≤ 0 := by
      simpa only [l, u, Option.map, windowNetwork, ite_true] using
        he.le (some (.inr k)) (some (.inl k))
    have hcross : e (l (some i)) (u (some j)) ≤ D (some i) (some j) := by
      simpa only [l, u, Option.map, windowNetwork, ite_eq_right hij] using
        he.le (some (.inl i)) (some (.inr j))
    exact ⟨(he.tri _ _ (u (some j))).trans ((add_le_of_nonpos_right (hzero j)).trans hcross),
      (he.tri _ _ (l (some i))).trans ((add_le_of_nonpos_left (hzero i)).trans hcross)⟩
  have restrict (f : Option V → Option (V ⊕ V)) :
      IsDistanceMatrix (fun i j => e (f i) (f j)) :=
    ⟨fun i => he.self _, fun i j k => he.tri _ _ _⟩
  have hl := (restrict l).le_of_isRealizedByWalks (fun i j => (hedge i j).1) hd.walk
  have hu := (restrict u).le_of_isRealizedByWalks (fun i j => (hedge i j).2) hd.walk
  refine ⟨e, he, fun i j => ?_⟩
  exact (he.tri _ _ none).trans (add_le_add (hl (some i) none) (hu none (some j)))

-- A cross-owner constraint appears only from the lower source to the upper destination.
private example :
    let owner : Option Bool → Bool := fun i => i.getD false
    let D : Option Bool → Option Bool → WithTop ℤ := fun _ _ => 3
    windowNetwork owner D (some (.inl false)) (some (.inr true)) = 3 ∧
      windowNetwork owner D (some (.inl false)) (some (.inl true)) = ⊤ ∧
      windowNetwork owner D (some (.inr false)) (some (.inl true)) = ⊤ := by
  decide

-- Even with no ordinary events, a negative reference loop prevents feasibility.
private example : ¬ ∃ h, (distanceGraph
    (windowNetwork (G := ℤ) (V := Empty) (fun _ => ()) (fun _ _ => ↑(-1 : ℤ)))).IsFeasiblePotential
      (fun _ => True) h := by
  rintro ⟨h, hh⟩
  have hloop := coe_le_coe_add_iff.mp (isFeasiblePotential_distanceGraph_iff.mp hh none none)
  exact (by decide : ¬ (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(-1 : ℤ))
    (by simpa only [windowNetwork, sub_self] using hloop)

-- One event has no path to the reference. The other still has a finite width bound.
private example :
    let D : Option Bool → Option Bool → WithTop ℕ := fun i j =>
      if i = some true ∨ j = some true then ⊤ else 2
    ∃ e, IsShortestDistanceMatrix (windowNetwork (fun _ => ()) D) e ∧
      e (some (.inl false)) (some (.inr false)) ≤ 4 := by
  intro D
  have hd : IsShortestDistanceMatrix D (zeroDiag D) :=
    isShortestDistanceMatrix_zeroDiag_of_close_eq_inr
      (ks := [none, some false, some true]) (by decide) (close_eq_inr_self (by decide +kernel) _)
  obtain ⟨e, he, hb⟩ := exists_isShortestDistanceMatrix_windowNetwork (fun _ => ()) hd
  exact ⟨e, he, (hb false false).trans (by decide)⟩

end Cslib.Algorithms.TemporalNetworks
