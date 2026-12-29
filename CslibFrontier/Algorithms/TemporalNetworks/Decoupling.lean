/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.TightenArc
public import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
public import CslibFrontier.Algorithms.TemporalNetworks.Store
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Foundations.Algebra.Order.WithTop
-- The order on `ℤ` in the examples is found by instance search only.
import Mathlib.Algebra.Order.Group.Int -- shake: keep
import Mathlib.Tactic.Abel

/-!
# Temporal decoupling

Several agents share a simple temporal network `D`: each time-point has an owner, and `z` is a
reference time-point that all agents know. A temporal decoupling replaces `D` by constraints that
each belong to one agent, such that whatever schedules the agents choose for their own time-points,
independently of each other, together form a schedule of `D` ([Hunsberger2002]).

A constraint between time-points `i` and `j` belongs to one agent when `i` and `j` have the same
owner or one of them is `z` (`IsLocalPair`). So a decoupling is one matrix `C` with the entry `⊤`
for all other pairs (`IsDecoupling`). `isDecoupling_iff_merge` shows that this says the same as the
source's definition with one network per agent. This file proves:

* a network has a decoupling exactly when it has a schedule (`exists_isDecoupling_iff`);
* `C` is a decoupling exactly when its shortest distances are at most the entries of `D` for each
  agent, and, for `i` and `j` with different owners, so is the distance from `i` to `z` plus the
  distance from `z` to `j` (`isDecoupling_iff_of_close_eq_inr`);
* a greedy program finds a decoupling whenever there is one (`isDecoupling_of_decouple_eq_some`,
  `isSome_decouple_iff`);
* with suitable choices the program reaches any decoupling or a looser one
  (`IsDecoupling.exists_decouple_eq_some`).

The program `decouple` goes once through the pairs `(i, j)` with different owners and a finite entry
`w` in `D`. If the current distances from `i` to `z` and from `z` to `j` add up to more than `w`, it
lowers them to `a` and `w - a`, closes the matrix again and stores it. The choice of `a` is free
within the current distances: `pick i j` is the preferred value, moved into that range.

## Differences from the source

* The program and the theorems about it are for time-points numbered from `0` to `n - 1`.
* There may be any number of agents. The source treats two and calls the general case analogous.
* Times lie in any linearly ordered commutative group rather than the reals, so integer bounds have
  integer decouplings. The characterization by distances needs a nontrivial group.
* Theorems 10 and 11 compare the distance matrix of each agent's network with that of the whole
  network. Here the distances are those of the combined matrix `C`, and they are compared with the
  entries of `D`. `isDecoupling_iff_of_isShortestDistanceMatrix` has the source's form.
* The source fixes `z` at time `0`. Here a schedule may put `z` at any time, and
  `isDecoupling_iff_merge` merges schedules that put it at `0`.
* The source's Step 2 processes only tight edges, those equal to the current distance, and Lemma 14
  shows that this suffices. The program also processes an edge that is not tight, if `z` does not
  yet account for it. It needs no lemma for the edges left out, but it can lower more entries than
  the source's algorithm would.
* The source's Step 3 also bounds the two new entries from below by `-D(z, i)` and `-D(j, z)`. These
  bounds follow from the others by the triangle inequality, so the program does not check them.
* The program uses the greedy strategy of Theorem 21, which removes the whole shortfall of an edge
  at once. `LessGreedyDecoupling.lean` covers the less greedy strategy of Theorem 22. The source's
  measure of rigidity and its rule for choosing an edge are in `Rigidity.lean`.
* The program closes the whole matrix after each step. It takes one step for each pair in a list
  fixed in advance, so it stops. `LessGreedyDecoupling.lean` has the source's bounds on the number
  of iterations. There is no claim about running time.
* That every decoupling lies within an output of the program is not in the source.

`MinimalDecoupling.lean` loosens a decoupling until it cannot be loosened further.

## Main results

* `Cslib.Algorithms.TemporalNetworks.IsDecoupling`: temporal decouplings.
* `Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_merge`: independently chosen schedules merge.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.sub_le_of_owner_ne`: times chosen independently
  by different owners obey the original bound after normalization at the reference time-point.
* `Cslib.Algorithms.TemporalNetworks.exists_isDecoupling_iff`: when a decoupling exists.
* `Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_of_close_eq_inr`: decouplings in terms of
  distances.
* `Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_of_isShortestDistanceMatrix`: the same with
  the distances of each agent's own network and those of `D`.
* `Cslib.Algorithms.TemporalNetworks.decouple`: the greedy program.
* `Cslib.Algorithms.TemporalNetworks.decoupleImpl`,
  `Cslib.Algorithms.TemporalNetworks.decouple_eq_decoupleImpl`: flat-array compiler backend for
  `decouple` and its unconditional `@[csimp]` equivalence.
* `Cslib.Algorithms.TemporalNetworks.isDecoupling_of_decouple_eq_some`,
  `Cslib.Algorithms.TemporalNetworks.isSome_decouple_iff`: it is sound and complete.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_decouple_eq_some`: every decoupling is
  within an output.

## References

* [Hunsberger, *Algorithms for a temporal decoupling problem in multi-agent
  planning*][Hunsberger2002]: Definitions 8 to 10, Results 8 and 9, Theorems 10, 11, 19 and 21,
  Corollary 23.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

variable {V ι G : Type*}

/-- An entry between `i` and `j` belongs to one agent: `i` or `j` is the reference time-point `z`,
or both have the same owner. The owner given to `z` does not matter. -/
@[expose] def IsLocalPair (z : V) (owner : V → ι) (i j : V) : Prop :=
  i = z ∨ j = z ∨ owner i = owner j

instance [DecidableEq V] [DecidableEq ι] (z : V) (owner : V → ι) (i j : V) :
    Decidable (IsLocalPair z owner i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- `C` is a **temporal decoupling** of `D` ([Hunsberger2002], Definition 9, p. 470): each of its
entries belongs to one agent, it has a schedule, and all its schedules are schedules of `D`.

The source has a network for each agent, on the agent's time-points and `z`. Here `C` holds the
entries of all of them; `isDecoupling_iff_merge` gives the source's form. -/
structure IsDecoupling [AddCommMonoid G] [LinearOrder G] (z : V) (owner : V → ι)
    (D C : V → V → WithTop G) : Prop where
  /-- Every finite entry belongs to one agent. -/
  isLocalPair : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j
  /-- `C` has a schedule. -/
  consistent : ∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s
  /-- Every schedule of `C` is a schedule of `D`. -/
  isFeasiblePotential : ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s

/-- `t` is a schedule for agent `a`: it meets the entries of `C` among `z` and the time-points that
`a` owns. The other values of `t` are ignored. -/
@[expose] def MeetsOwn [AddCommMonoid G] [LinearOrder G] (z : V) (owner : V → ι)
    (C : V → V → WithTop G) (a : ι) (t : V → G) : Prop :=
  ∀ i j, (i = z ∨ owner i = a) → (j = z ∨ owner j = a) → (t j : WithTop G) ≤ t i + C i j

/-- The decouplings of a network are those of its closed matrix. -/
theorem isDecoupling_close_iff [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] {z : V}
    {owner : V → ι} {D C D' : V → V → WithTop G} {ks : List V} (h : close D ks = .inr D') :
    IsDecoupling z owner D' C ↔ IsDecoupling z owner D C := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, fun s hs => ?_⟩
  · exact (isFeasiblePotential_iff_of_close_eq_inr h).mp (h₃ s hs)
  · exact (isFeasiblePotential_iff_of_close_eq_inr h).mpr (h₃ s hs)

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {z : V} {owner : V → ι}
  {D C C' : V → V → WithTop G} {ks : List V}

/-- A common shift preserves the entries on an agent's time-points and the reference. -/
private theorem MeetsOwn.add_const {a : ι} {t : V → G} (ht : MeetsOwn z owner C a t) (c : G) :
    MeetsOwn z owner C a (fun v => t v + c) := by
  let p (e : {ij : V × V // C ij.1 ij.2 ≠ ⊤}) :=
    (e.val.1 = z ∨ owner e.val.1 = a) ∧ (e.val.2 = z ∨ owner e.val.2 = a)
  have h : (distanceGraph C).IsFeasiblePotential p t := by
    intro e he
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, coe_distanceGraph_weight]
    exact ht e.val.1 e.val.2 he.1 he.2
  have h' := (ArcGraph.isFeasiblePotential_add_const_iff c).mpr h
  intro i j hi hj
  by_cases hC : C i j = ⊤
  · simp [hC]
  · let e : {ij : V × V // C ij.1 ij.2 ≠ ⊤} := ⟨(i, j), hC⟩
    have hw : ((distanceGraph C).weight e : WithTop G) = C i j :=
      coe_distanceGraph_weight C e
    rw [← hw, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (h' e ⟨hi, hj⟩)

/-- Times that agree on `z` and meet each agent's own entries merge to a schedule of `C`. -/
private theorem isFeasiblePotential_merge (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j)
    {t : ι → V → G} (ht : ∀ a, t a z = 0 ∧ MeetsOwn z owner C a (t a)) :
    (distanceGraph C).IsFeasiblePotential (fun _ => True) fun v => t (owner v) v := by
  rw [isFeasiblePotential_distanceGraph_iff]
  intro i j
  by_cases h : C i j = ⊤
  · simp [h]
  rcases hC i j h with rfl | rfl | h
  · have := (ht (owner j)).2 i j (.inl rfl) (.inr rfl)
    rwa [(ht (owner j)).1, ← (ht (owner i)).1] at this
  · have := (ht (owner i)).2 i j (.inr rfl) (.inl rfl)
    rwa [(ht (owner i)).1, ← (ht (owner j)).1] at this
  · simpa only [h] using (ht (owner j)).2 i j (.inr h) (.inr rfl)

/-- **Decouplings merge independent schedules** ([Hunsberger2002], Definition 9, p. 470): `C` is a
decoupling of `D` exactly when every agent has a schedule for its own part of `C`, and any choice of
one schedule per agent, each with `z` at time `0`, merges into a schedule of `D`. -/
theorem isDecoupling_iff_merge (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j) :
    IsDecoupling z owner D C ↔
      (∀ a, ∃ t, MeetsOwn z owner C a t) ∧
        ∀ t : ι → V → G, (∀ a, t a z = 0 ∧ MeetsOwn z owner C a (t a)) →
          (distanceGraph D).IsFeasiblePotential (fun _ => True) fun v => t (owner v) v := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.consistent
    exact ⟨fun a => ⟨s, fun i j _ _ => isFeasiblePotential_distanceGraph_iff.mp hs i j⟩,
      fun t ht => h.isFeasiblePotential _ (isFeasiblePotential_merge hC ht)⟩
  · rintro ⟨hne, hmerge⟩
    refine ⟨hC, ?_, fun s hs => ?_⟩
    · choose t ht using hne
      exact ⟨_, isFeasiblePotential_merge hC (t := fun a v => t a v + -t a z)
        fun a => ⟨add_neg_cancel _, (ht a).add_const _⟩⟩
    · have hs' := (ArcGraph.isFeasiblePotential_add_const_iff (-s z)).mpr hs
      exact (ArcGraph.isFeasiblePotential_add_const_iff (-s z)).mp
        (hmerge (fun _ v => s v + -s z) fun _ =>
          ⟨add_neg_cancel _, fun i j _ _ => isFeasiblePotential_distanceGraph_iff.mp hs' i j⟩)

/-- Across different owners, the gap between two independently chosen times, each measured from
its own schedule's reference time, satisfies the original bound. Each schedule need only meet
its owner's constraints. If `s` attains the lower endpoint at `i`, `t` attains the upper endpoint
at `j`, and `D i j` is finite with value `w`, then `Uⱼ - Lᵢ ≤ w`. -/
theorem IsDecoupling.sub_le_of_owner_ne (h : IsDecoupling z owner D C)
    {i j : V} (hne : owner i ≠ owner j) {s t : V → G}
    (hs : MeetsOwn z owner C (owner i) s) (ht : MeetsOwn z owner C (owner j) t) :
    (((t j - t z) - (s i - s z) : G) : WithTop G) ≤ D i j := by
  classical
  obtain ⟨hex, hmerge⟩ := (isDecoupling_iff_merge h.isLocalPair).mp h
  choose r hr using hex
  let u : ι → V → G := fun a => if a = owner i then s else if a = owner j then t else r a
  have hu : ∀ a, MeetsOwn z owner C a (u a) := by
    intro a
    by_cases hi : a = owner i
    · simpa only [u, hi, ite_true] using hs
    by_cases hj : a = owner j
    · simpa only [u, hi, ite_false, hj, hne.symm, ite_true] using ht
    simpa only [u, hi, hj, ite_false] using hr a
  have hm := hmerge (fun a v => u a v + -u a z) fun a =>
    ⟨add_neg_cancel _, (hu a).add_const _⟩
  simpa only [u, ite_true, hne.symm, ite_false, sub_eq_add_neg] using
    coe_le_coe_add_iff.mp (isFeasiblePotential_distanceGraph_iff.mp hm i j)

/-- The new distance to the reference time-point: `x`, raised to `w - e₂` if it is below, and then
lowered to `e₁` if it is above. When `w ≤ e₁ + e₂`, the result `a` has `a ≤ e₁` and `w - a ≤ e₂`. -/
@[expose] def boundToRef (e₁ e₂ : WithTop G) (w x : G) : G :=
  let y := if h : e₂ = ⊤ then x else max x (w - e₂.untop h)
  if h : e₁ = ⊤ then y else min y (e₁.untop h)

omit [IsOrderedAddMonoid G] in
private theorem boundToRef_le (e₁ e₂ : WithTop G) (w x : G) :
    ((boundToRef e₁ e₂ w x : G) : WithTop G) ≤ e₁ := by
  cases e₁ with
  | top => exact le_top
  | coe a => simp [boundToRef]

private theorem sub_boundToRef_le {e₁ e₂ : WithTop G} {w : G}
    (h : (w : WithTop G) ≤ e₁ + e₂) (x : G) :
    ((w - boundToRef e₁ e₂ w x : G) : WithTop G) ≤ e₂ := by
  cases e₂ with
  | top => exact le_top
  | coe b =>
    norm_cast
    rw [sub_le_comm]
    cases e₁ with
    | top => simp [boundToRef]
    | coe a =>
      norm_cast at h
      rw [sub_le_iff_le_add]
      simp only [boundToRef, WithTop.coe_ne_top, dite_false, WithTop.untop_coe]
      rw [← min_add_add_right]
      exact le_min (sub_le_iff_le_add.mp (le_max_right _ _)) h

/-- With enough room on either side of `z`, there is as much room across it. -/
private theorem add_le_of_forall_coe [Nontrivial G] {x y e : WithTop G}
    (h : ∀ a b : G, (a : WithTop G) ≤ x → (b : WithTop G) ≤ y → ((a + b : G) : WithTop G) ≤ e) :
    x + y ≤ e :=
  WithTop.forall_coe_le_iff_le.mp fun c hc => by
    simpa using h _ _ (boundToRef_le x y c 0) (sub_boundToRef_le hc 0)

/-- **Decouplings in terms of distances** ([Hunsberger2002], Theorems 10 and 11, p. 470): let `C'`
be the closed matrix of `C`. Then `C` is a decoupling of `D` exactly when `C'` is at most `D` on
each pair that belongs to one agent, and `C' i z + C' z j ≤ D i j` on each other pair.

The source compares with the shortest distances of the network rather than its entries. That is this
theorem for the closed matrix of `D`, which has the same decouplings (`isDecoupling_close_iff`). It
also uses one distance matrix per agent; `isDecoupling_iff_of_isShortestDistanceMatrix` has that
form.
The source assumes that `D` has a schedule; only its diagonal matters, since `C'` is not compared
there. The pivots must include every time-point, and make `V` finite. In the trivial group an entry
`⊤` allows no more than an entry `0`, so there the comparison can fail for a decoupling. -/
theorem isDecoupling_iff_of_close_eq_inr [Nontrivial G] (hD : ∀ i, 0 ≤ D i i)
    (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j) (hks : ∀ v, v ∈ ks)
    (h : close C ks = .inr C') :
    IsDecoupling z owner D C ↔
      (∀ i j, i ≠ j → IsLocalPair z owner i j → C' i j ≤ D i j) ∧
        ∀ i j, ¬ IsLocalPair z owner i j → C' i z + C' z j ≤ D i j := by
  constructor
  · intro hd
    refine ⟨fun i j hij _ =>
      le_of_forall_isFeasiblePotential_of_close_eq_inr hks h hd.isFeasiblePotential hij,
      fun i j hij => add_le_of_forall_coe fun a b ha hb => ?_⟩
    obtain ⟨hiz, hjz, hne⟩ : i ≠ z ∧ j ≠ z ∧ owner i ≠ owner j := by
      simpa [IsLocalPair, not_or] using hij
    obtain ⟨s, hs, hsi⟩ := exists_isFeasiblePotential_add_le_of_close_eq_inr hks h hiz ha
    obtain ⟨t, ht, htj⟩ := exists_isFeasiblePotential_add_le_of_close_eq_inr hks h hjz.symm hb
    have h₁ : a ≤ s z - s i := le_sub_iff_add_le'.mpr hsi
    have h₂ : b ≤ t j - t z := le_sub_iff_add_le'.mpr htj
    refine le_trans ?_ (hd.sub_le_of_owner_ne (s := s) (t := t) hne
      (fun x y _ _ => isFeasiblePotential_distanceGraph_iff.mp hs x y)
      (fun x y _ _ => isFeasiblePotential_distanceGraph_iff.mp ht x y))
    exact WithTop.coe_le_coe.mpr ((add_le_add h₁ h₂).trans_eq (by abel))
  · rintro ⟨h₁, h₂⟩
    refine ⟨hC, (exists_isFeasiblePotential_iff_close_eq_inr hks).mpr ⟨_, h⟩, fun s hs => ?_⟩
    rw [← isFeasiblePotential_iff_of_close_eq_inr h, isFeasiblePotential_distanceGraph_iff] at hs
    rw [isFeasiblePotential_distanceGraph_iff]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact le_add_of_nonneg_right (hD i)
    by_cases hl : IsLocalPair z owner i j
    · exact (hs i j).trans (add_le_add_right (h₁ i j hij hl) _)
    · refine (hs z j).trans ((add_le_add_left (hs i z) _).trans ?_)
      rw [add_assoc]
      exact add_le_add_right (h₂ i j hl) _

/-- The shortest distances `c` of a decoupling are at most those of the network, `d`. For
time-points of different agents this also holds for the distance through `z`. -/
theorem dist_le_of_isDecoupling [Finite V] [Nontrivial G] {d c : V → V → WithTop G}
    (hd : IsShortestDistanceMatrix D d) (hc : IsShortestDistanceMatrix C c)
    (h : IsDecoupling z owner D C) :
    (∀ i j, c i j ≤ d i j) ∧ ∀ i j, ¬ IsLocalPair z owner i j → c i z + c z j ≤ d i j := by
  classical
  have := Fintype.ofFinite V
  have h' : IsDecoupling z owner d C :=
    { h with isFeasiblePotential := fun s hs =>
      hd.isFeasiblePotential_iff.mp (h.isFeasiblePotential s hs) }
  refine ⟨hc.toIsDistanceMatrix.le_of_forall fun s hs =>
    h'.isFeasiblePotential s (hc.isFeasiblePotential_iff.mpr hs), fun i j hij => ?_⟩
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  obtain ⟨C', hC'⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp h.consistent
  obtain ⟨-, h₂⟩ := (isDecoupling_iff_of_close_eq_inr (fun i => (hd.self i).ge) h.isLocalPair hks
    hC').mp h'
  have := h₂ i j hij
  simp only [IsLocalPair, not_or] at hij
  rwa [hc.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hC'),
    zeroDiag_of_ne _ hij.1, zeroDiag_of_ne _ (Ne.symm hij.2.1)]

section OwnPart

variable {V ι G : Type*} [AddCommMonoid G] [LinearOrder G]

/-- The network of agent `a` in `C`: the entries among `z` and the time-points that `a` owns. -/
@[expose] def ownPart (z : V) (owner : V → ι) [DecidableEq V] [DecidableEq ι] (a : ι)
    (C : V → V → WithTop G) : V → V → WithTop G :=
  fun i j => if (i = z ∨ owner i = a) ∧ (j = z ∨ owner j = a) then C i j else ⊤

variable [IsOrderedAddMonoid G] {z : V} {owner : V → ι} [DecidableEq V] [DecidableEq ι]
  {C d e : V → V → WithTop G} {a : ι}

omit [AddCommMonoid G] [IsOrderedAddMonoid G] in
private theorem le_ownPart (i j : V) : C i j ≤ ownPart z owner a C i j := by
  unfold ownPart; split_ifs <;> simp

/-- A walk of `C` to a time-point of `a` is no shorter than one that stays in the part of `a`. If it
starts elsewhere, it enters that part at `z`. -/
private theorem ownPart_le_walkWeight (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j)
    (hd : IsShortestDistanceMatrix C d) (he : IsShortestDistanceMatrix (ownPart z owner a C) e)
    {y : V} (hy : y = z ∨ owner y = a) :
    ∀ {x : V} {p}, (distanceGraph C).IsWalk (fun _ => True) x y p →
      ((x = z ∨ owner x = a) → e x y ≤ ((distanceGraph C).walkWeight p : G)) ∧
      (¬ (x = z ∨ owner x = a) → e z y ≤ d z x + ((distanceGraph C).walkWeight p : G))
  | _, [], h => by
    obtain rfl : _ = y := h
    exact ⟨fun _ => by simp [he.self], fun h => absurd hy h⟩
  | _, ⟨⟨x, u⟩, hxu⟩ :: p, ⟨rfl, _, hp⟩ => by
    obtain ⟨h₁, h₂⟩ := ownPart_le_walkWeight hC hd he hy hp
    have hl := hC x u hxu
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    change ((x = z ∨ owner x = a) → e x y ≤ _) ∧ (¬ (x = z ∨ owner x = a) → e z y ≤ d z x + _)
    change (((u = z ∨ owner u = a)) → e u y ≤ _) at h₁
    change (¬ (u = z ∨ owner u = a) → e z y ≤ d z u + _) at h₂
    dsimp only
    by_cases hu : u = z ∨ owner u = a
    · refine ⟨fun hx => (he.tri x y u).trans (add_le_add ?_ (h₁ hu)), fun hx => ?_⟩
      · simpa [ownPart, hx, hu] using he.le x u
      · obtain rfl : u = z := by
          simp only [IsLocalPair] at hl; grind
        rw [← add_assoc]
        refine (h₁ hu).trans (le_add_of_nonneg_left ?_)
        exact (hd.self u).ge.trans ((hd.tri u u x).trans (add_le_add_right (hd.le x u) _))
    · refine ⟨fun hx => ?_, fun hx => (h₂ hu).trans ?_⟩
      · obtain rfl : x = z := by
          simp only [IsLocalPair] at hl; grind
        exact (h₂ hu).trans (add_le_add_left (hd.le x u) _)
      · rw [← add_assoc]
        exact add_le_add_left ((hd.tri z u x).trans (add_le_add_right (hd.le x u) _)) _

/-- **An agent's part of `C` determines the distances on its own pairs**, because the agents' parts
meet only at `z`. -/
private theorem dist_eq_ownPart (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j)
    (hd : IsShortestDistanceMatrix C d) (he : IsShortestDistanceMatrix (ownPart z owner a C) e)
    {i j : V} (hi : i = z ∨ owner i = a) (hj : j = z ∨ owner j = a) : d i j = e i j := by
  refine le_antisymm (hd.toIsDistanceMatrix.le_of_isRealizedByWalks
    (fun i j => (hd.le i j).trans (le_ownPart i j)) he.walk i j) ?_
  cases h : d i j with
  | top => exact le_top
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := hd.walk i j w h
    exact (ownPart_le_walkWeight hC hd he hj hp).1 hi

end OwnPart

/-- **Decouplings in terms of each agent's distances** ([Hunsberger2002], Theorems 10 and 11,
p. 470): let `d` be the shortest distances of `D`, and `e a` those of the network of agent `a` in
`C`. Then `C` is a decoupling of `D` exactly when `e a` is at most `d` on each agent's own
time-points and `z`, and for `i` and `j` of different agents, the distance from `i` to `z` in the
one network plus that from `z` to `j` in the other is at most `d i j`. That these distances exist
says that `D` and each agent's network have schedules. -/
theorem isDecoupling_iff_of_isShortestDistanceMatrix [Nontrivial G] [Finite V]
    [DecidableEq V] [DecidableEq ι] (hC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j)
    {d : V → V → WithTop G} (hd : IsShortestDistanceMatrix D d) {e : ι → V → V → WithTop G}
    (he : ∀ a, IsShortestDistanceMatrix (ownPart z owner a C) (e a)) :
    IsDecoupling z owner D C ↔
      (∀ a i j, (i = z ∨ owner i = a) → (j = z ∨ owner j = a) → e a i j ≤ d i j) ∧
        ∀ i j, ¬ IsLocalPair z owner i j → e (owner i) i z + e (owner j) z j ≤ d i j := by
  have := Fintype.ofFinite V
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  have hcons : ∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s := by
    refine ((isDecoupling_iff_merge (D := fun _ _ => ⊤) hC).mpr ⟨fun a => ?_, fun t _ =>
      isFeasiblePotential_distanceGraph_iff.mpr (by simp)⟩).consistent
    obtain ⟨t, ht⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨_, he a⟩
    refine ⟨t, fun i j hi hj => ?_⟩
    simpa [ownPart, hi, hj] using isFeasiblePotential_distanceGraph_iff.mp ht i j
  obtain ⟨C', h⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp hcons
  have hc := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  have key : ∀ a i j, (i = z ∨ owner i = a) → (j = z ∨ owner j = a) → i ≠ j → C' i j = e a i j :=
    fun a i j hi hj hij => by
      rw [← zeroDiag_of_ne C' hij, dist_eq_ownPart hC hc (he a) hi hj]
  have hD : IsDecoupling z owner D C ↔ IsDecoupling z owner d C :=
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun s hs => hd.isFeasiblePotential_iff.mp (h₃ s hs)⟩,
      fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun s hs => hd.isFeasiblePotential_iff.mpr (h₃ s hs)⟩⟩
  rw [hD, isDecoupling_iff_of_close_eq_inr (fun i => (hd.self i).ge) hC hks h]
  refine and_congr ⟨fun H a i j hi hj => ?_, fun H i j hij hl => ?_⟩
    (forall₂_congr fun i j => forall_congr' fun hij => ?_)
  · by_cases hij : i = j
    · subst hij; rw [(he a).self, hd.self]
    · rw [← key a i j hi hj hij]
      refine H i j hij ?_
      simp only [IsLocalPair]; grind
  · by_cases hi : i = z
    · rw [key (owner j) i j (.inl hi) (.inr rfl) hij]
      exact H _ _ _ (.inl hi) (.inr rfl)
    · have hj : j = z ∨ owner j = owner i := (hl.resolve_left hi).imp_right Eq.symm
      rw [key (owner i) i j (.inr rfl) hj hij]
      exact H _ _ _ (.inr rfl) hj
  · simp only [IsLocalPair, not_or] at hij
    rw [key _ i z (.inr rfl) (.inl rfl) hij.1, key _ z j (.inl rfl) (.inr rfl) (Ne.symm hij.2.1)]

/-- **A network has a decoupling exactly when it has a schedule** ([Hunsberger2002], Results 8 and
9, p. 470). As in the source, the decoupling for a schedule fixes every time-point at its time in
that schedule. The time-points may be infinitely many. -/
theorem exists_isDecoupling_iff :
    (∃ C, IsDecoupling z owner D C) ↔
      ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    exact hC.consistent.imp hC.isFeasiblePotential
  · rintro ⟨s, hs⟩
    refine ⟨fun i j => if i = z ∨ j = z then ((s j - s i : G) : WithTop G) else ⊤,
      fun i j h => ?_, ⟨s, isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_⟩, fun t ht => ?_⟩
    · by_contra hl
      exact h (ite_eq_right fun e => hl (e.imp_right .inl))
    · split_ifs
      · norm_cast
        rw [add_sub_cancel]
      · simp
    · rw [isFeasiblePotential_distanceGraph_iff] at ht
      have key : ∀ v, t v = s v + (t z - s z) := fun v => by
        have h₁ := ht z v
        have h₂ := ht v z
        simp only [true_or, or_true, ite_true] at h₁ h₂
        norm_cast at h₁ h₂
        refine le_antisymm (h₁.trans_eq (by abel)) ?_
        exact (add_le_add_right h₂ (s v - s z)).trans_eq' (by abel) |>.trans_eq (by abel)
      rw [funext key]
      exact (ArcGraph.isFeasiblePotential_add_const_iff (t z - s z)).mpr hs

/-! ### The program -/

/-- `boundToRef` does not go below a value `x` with `x ≤ e₁`, nor leave less than `d` when both
`x + d ≤ w` and `d ≤ e₂`. -/
private theorem boundToRef_spec {e₁ e₂ : WithTop G} {w x d : G} (h₁ : (x : WithTop G) ≤ e₁)
    (h₂ : (d : WithTop G) ≤ e₂) (h : x + d ≤ w) :
    x ≤ boundToRef e₁ e₂ w x ∧ d ≤ w - boundToRef e₁ e₂ w x := by
  have hy : ∀ y, x ≤ y → d ≤ w - y → x ≤ (if h : e₁ = ⊤ then y else min y (e₁.untop h)) ∧
      d ≤ w - (if h : e₁ = ⊤ then y else min y (e₁.untop h)) := by
    intro y hx hd
    split_ifs with he
    · exact ⟨hx, hd⟩
    · exact ⟨le_min hx ((WithTop.le_untop_iff he).mpr h₁),
        hd.trans (sub_le_sub_left (min_le_left _ _) _)⟩
  refine hy _ ?_ ?_
  · split_ifs
    exacts [le_rfl, le_max_left _ _]
  · split_ifs with he
    · exact le_sub_iff_add_le'.mpr h
    · rw [le_sub_comm]
      exact max_le (le_sub_iff_add_le.mpr h)
        (sub_le_sub_left ((WithTop.le_untop_iff he).mpr h₂) _)

variable [DecidableEq V]

/-- `E` with the entries from `i` to `z` and from `z` to `j` lowered to at most `a` and `b`. If `i`
and `j` are both `z`, this is one entry, and both bounds apply to it. -/
@[expose] def lowerRef (z : V) (E : V → V → WithTop G) (i j : V) (a b : G) : V → V → WithTop G :=
  tightenArc (tightenArc E i z a) z j b

/-- The matrix stored in `S`. -/
@[expose] def readMatrix {n : ℕ} (S : Vector (WithTop G) (n * n)) (i j : Fin n) : WithTop G :=
  fetch finProdFinEquiv S (i, j)

/-- The matrix `E` as an array. -/
@[expose] def storeMatrix {n : ℕ} (E : Fin n → Fin n → WithTop G) : Vector (WithTop G) (n * n) :=
  store finProdFinEquiv fun p => E p.1 p.2

/-- One step of `decouple`, on the matrix `E` stored in `S`, for the pair `p = (i, j)`: if `D i j`
is finite and less than `E i z + E z j`, lower these two entries to values that add up to `D i j`,
and close the matrix.

This is meant for the pairs that `decouple` uses (`crossPairs`): `i`, `j` and `z` are distinct then,
and the matrices always close, so the case `.inl` does not occur. In general, the step returns `S`
if the lowered matrix does not close. For `i = j = z` the two entries are one, and the matrix to be
closed has the smaller of both values there. If that is negative, the step returns `S`. -/
@[expose] def decoupleStep {n : ℕ} (z : Fin n) (D : Fin n → Fin n → WithTop G)
    (pick : Fin n → Fin n → G) (S : Vector (WithTop G) (n * n)) (p : Fin n × Fin n) :
    Vector (WithTop G) (n * n) :=
  if h : D p.1 p.2 = ⊤ then S
  else if readMatrix S p.1 z + readMatrix S z p.2 ≤ D p.1 p.2 then S
  else
    let w := (D p.1 p.2).untop h
    let a := boundToRef (readMatrix S p.1 z) (readMatrix S z p.2) w (pick p.1 p.2)
    match close (lowerRef z (readMatrix S) p.1 p.2 a (w - a)) (List.finRange n) with
    | .inl _ => S
    | .inr E => storeMatrix E

/-- The pairs of time-points that do not belong to one agent. -/
@[expose] def crossPairs {n : ℕ} [DecidableEq ι] (z : Fin n) (owner : Fin n → ι) :
    List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter fun p => ¬ IsLocalPair z owner p.1 p.2

/-- **Greedy decoupling** ([Hunsberger2002], Figure 2 with the strategy of Theorem 21, pp. 472, 474)
of a network with numbered time-points: close `D`, take a step for each pair that does not belong to
one agent, and keep the entries that do. The result is `none` when `D` does not close. `pick i j` is
the preferred new distance from `i` to `z`. -/
@[expose] def decouple {n : ℕ} [DecidableEq ι] (z : Fin n) (owner : Fin n → ι)
    (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G) :
    Option (Fin n → Fin n → WithTop G) :=
  match close D (List.finRange n) with
  | .inl _ => none
  | .inr E =>
    let S := (crossPairs z owner).foldl (decoupleStep z D pick) (storeMatrix E)
    some fun i j => if IsLocalPair z owner i j then readMatrix S i j else ⊤

private theorem isFeasiblePotential_lowerRef_iff {E : V → V → WithTop G} {i j : V} {a b : G}
    {s : V → G} :
    (distanceGraph (lowerRef z E i j a b)).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph E).IsFeasiblePotential (fun _ => True) s ∧ s z ≤ s i + a ∧ s j ≤ s z + b := by
  rw [lowerRef, isFeasiblePotential_tightenArc_iff, isFeasiblePotential_tightenArc_iff, and_assoc]

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- `lowerRef` lowers entries, sending `(i, z)` to at most `a` and `(z, j)` to at most `b`. -/
theorem lowerRef_le (E : V → V → WithTop G) (i j : V) (a b : G) :
    (∀ x y, lowerRef z E i j a b x y ≤ E x y) ∧ lowerRef z E i j a b i z ≤ a ∧
      lowerRef z E i j a b z j ≤ b :=
  ⟨fun x y => (tightenArc_le _ _ _ _ x y).trans (tightenArc_le _ _ _ _ x y),
    (tightenArc_le _ _ _ _ i z).trans (tightenArc_apply_le _ _ _ _), tightenArc_apply_le _ _ _ _⟩

/-- A closed matrix with a finite entry from `i` to `j` keeps a schedule when `z` is put at most `a`
after `i` and `j` at most `w - a` after `z`. -/
theorem exists_isFeasiblePotential_lowerRef (hks : ∀ v, v ∈ ks) {D₀ E : V → V → WithTop G}
    (hE : close D₀ ks = .inr E) {i j : V} (hi : i ≠ z) (hj : j ≠ z) (hij : i ≠ j) {a w : G}
    (hw : E i j ≤ w) (ha : (a : WithTop G) ≤ E i z) (hb : ((w - a : G) : WithTop G) ≤ E z j) :
    ∃ s, (distanceGraph (lowerRef z E i j a (w - a))).IsFeasiblePotential (fun _ => True) s := by
  have tri : ∀ i j k, E i j ≤ E i k + E k j := fun i j k => le_add_of_close_eq_inr hE (hks k) i j
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hw.trans_lt (WithTop.coe_lt_top w)).ne
  rw [← hm] at hw
  have hmw : m ≤ w := by exact_mod_cast hw
  obtain ⟨s, hs, hst⟩ := exists_isFeasiblePotential_eqOn_of_close_eq_inr hks hE (S := {z, i, j})
    (t := fun v => if v = z then 0 else if v = i then -a else m - a) (by
      have hzi : ((-a : G) : WithTop G) ≤ E z i := by
        have h := hb.trans (tri z j i)
        rw [← hm, add_comm, coe_le_coe_add_iff] at h
        exact le_trans (by exact_mod_cast (by grind : -a ≤ w - a - m)) h
      have hjz : ((a - m : G) : WithTop G) ≤ E j z :=
        coe_le_coe_add_iff.mp (hm ▸ ha.trans (tri i z j))
      have hji : ((0 - m : G) : WithTop G) ≤ E j i :=
        coe_le_coe_add_iff.mp (hm ▸ (zero_le_diag tri i).trans (tri i i j))
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
        simp only [hi, hj, hij.symm, ite_true, ite_false, ne_eq, not_true_eq_false] at hxy ⊢ <;>
        rw [coe_le_coe_add_iff]
      · simpa using hzi
      · exact le_trans (by exact_mod_cast (by grind : m - a - 0 ≤ w - a)) hb
      · simpa using ha
      · rw [← hm]
        exact_mod_cast (by grind : m - a - -a ≤ m)
      · rwa [show 0 - (m - a) = a - m by abel]
      · rwa [show -a - (m - a) = 0 - m by abel])
  have hz : s z = 0 := by simpa using hst (by simp : z ∈ ({z, i, j} : Set V))
  have hsi : s i = -a := by simpa [hi] using hst (by simp : i ∈ ({z, i, j} : Set V))
  have hsj : s j = m - a := by
    simpa [hj, hij.symm] using hst (by simp : j ∈ ({z, i, j} : Set V))
  refine ⟨s, isFeasiblePotential_lowerRef_iff.mpr
    ⟨(isFeasiblePotential_iff_of_close_eq_inr hE).mpr hs, ?_, ?_⟩⟩
  · rw [hz, hsi, neg_add_cancel]
  · rw [hz, hsj, zero_add]
    exact sub_le_sub_right hmw a

omit [DecidableEq V] in
/-- Two time-points of different agents are distinct, and neither is `z`. -/
theorem ne_of_not_isLocalPair {i j : V} (h : ¬ IsLocalPair z owner i j) :
    i ≠ z ∧ j ≠ z ∧ i ≠ j :=
  ⟨fun e => h (.inl e), fun e => h (.inr (.inl e)), fun e => h (.inr (.inr (e ▸ rfl)))⟩

/-- The entries of a closed matrix `E` below `D` that belong to one agent form a decoupling of `D`
if, for time-points of different agents, the distances to and from `z` add up to at most the entry
of `D`. -/
theorem isDecoupling_ite [DecidableEq ι] {D₀ E : V → V → WithTop G}
    (hks : ∀ v, v ∈ ks) (hE : close D₀ ks = .inr E) (hED : ∀ i j, E i j ≤ D i j)
    (h : ∀ i j, ¬ IsLocalPair z owner i j → E i z + E z j ≤ D i j) :
    IsDecoupling z owner D fun i j => if IsLocalPair z owner i j then E i j else ⊤ := by
  refine ⟨fun i j hij => by by_contra hl; simp [hl] at hij, ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mpr ⟨_, hE⟩
    rw [← isFeasiblePotential_iff_of_close_eq_inr hE, isFeasiblePotential_distanceGraph_iff] at hs
    refine ⟨s, isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_⟩
    split_ifs
    · exact hs i j
    · simp
  · rw [isFeasiblePotential_distanceGraph_iff] at hs ⊢
    intro i j
    by_cases hl : IsLocalPair z owner i j
    · have := hs i j
      rw [ite_eq_left hl] at this
      exact this.trans (add_le_add_right (hED i j) _)
    · have h₁ := hs i z
      have h₂ := hs z j
      rw [ite_eq_left (.inr (.inl rfl))] at h₁
      rw [ite_eq_left (.inl rfl)] at h₂
      refine h₂.trans ((add_le_add_left h₁ _).trans ?_)
      rw [add_assoc]
      exact add_le_add_right (h i j hl) _

section Program

variable {n : ℕ} {z : Fin n} {owner : Fin n → ι} {D C C' : Fin n → Fin n → WithTop G}

omit [LinearOrder G] [IsOrderedAddMonoid G] [AddCommGroup G] in
@[simp]
private theorem readMatrix_storeMatrix (E : Fin n → Fin n → WithTop G) :
    readMatrix (storeMatrix E) = E := by
  funext i j
  simp [readMatrix, storeMatrix]

/-- What a step does to a closed matrix below `D`: the result is closed, lies below it, meets the
requirement for the pair, and keeps the schedules that meet the two new entries. -/
private theorem decoupleStep_spec {D₀ : Fin n → Fin n → WithTop G}
    {S S' : Vector (WithTop G) (n * n)} {pick : Fin n → Fin n → G} {i j : Fin n}
    (hS : close D₀ (List.finRange n) = .inr (readMatrix S)) (hSD : ∀ i j, readMatrix S i j ≤ D i j)
    (hi : i ≠ z) (hj : j ≠ z) (hij : i ≠ j) (hS' : decoupleStep z D pick S (i, j) = S') :
    (∃ D₁, close D₁ (List.finRange n) = .inr (readMatrix S')) ∧
      (∀ x y, readMatrix S' x y ≤ readMatrix S x y) ∧
      readMatrix S' i z + readMatrix S' z j ≤ D i j ∧
      ∀ s, (distanceGraph (readMatrix S)).IsFeasiblePotential (fun _ => True) s →
        (∀ w : G, D i j = w →
          s z ≤ s i + boundToRef (readMatrix S i z) (readMatrix S z j) w (pick i j) ∧
          s j ≤ s z + (w - boundToRef (readMatrix S i z) (readMatrix S z j) w (pick i j))) →
        (distanceGraph (readMatrix S')).IsFeasiblePotential (fun _ => True) s := by
  cases hw : D i j with
  | top =>
    obtain rfl : S = S' := by simpa [decoupleStep, hw] using hS'
    exact ⟨⟨_, hS⟩, fun _ _ => le_rfl, le_top, fun s hs _ => hs⟩
  | coe w =>
    by_cases hle : readMatrix S i z + readMatrix S z j ≤ w
    · obtain rfl : S = S' := by simpa [decoupleStep, hw, hle] using hS'
      exact ⟨⟨_, hS⟩, fun _ _ => le_rfl, hle, fun s hs _ => hs⟩
    set a := boundToRef (readMatrix S i z) (readMatrix S z j) w (pick i j) with ha
    obtain ⟨E, hE⟩ := (exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange).mp
      (exists_isFeasiblePotential_lowerRef List.mem_finRange hS hi hj hij (a := a) (w := w)
        (hw ▸ hSD i j) (boundToRef_le _ _ _ _) (sub_boundToRef_le (le_of_not_ge hle) _))
    obtain rfl : storeMatrix E = S' := by simpa [decoupleStep, hw, hle, ← ha, hE] using hS'
    have hlow := le_of_close_eq_inr hE
    rw [readMatrix_storeMatrix]
    obtain ⟨h₀, h₁, h₂⟩ := lowerRef_le (z := z) (readMatrix S) i j a (w - a)
    refine ⟨⟨_, hE⟩, fun x y => (hlow x y).trans (h₀ x y), ?_, fun s hs h => ?_⟩
    · refine (add_le_add ((hlow i z).trans h₁) ((hlow z j).trans h₂)).trans ?_
      norm_cast
      rw [add_sub_cancel]
    · exact (isFeasiblePotential_iff_of_close_eq_inr hE).mpr
        (isFeasiblePotential_lowerRef_iff.mpr ⟨hs, h w rfl⟩)

/-- What all the steps do. -/
private theorem foldl_decoupleStep_spec (pick : Fin n → Fin n → G) {ps : List (Fin n × Fin n)}
    (hps : ∀ p ∈ ps, ¬ IsLocalPair z owner p.1 p.2) :
    ∀ {D₀ : Fin n → Fin n → WithTop G} {S S' : Vector (WithTop G) (n * n)},
      close D₀ (List.finRange n) = .inr (readMatrix S) → (∀ i j, readMatrix S i j ≤ D i j) →
      ps.foldl (decoupleStep z D pick) S = S' →
      (∃ D₁, close D₁ (List.finRange n) = .inr (readMatrix S')) ∧
        (∀ x y, readMatrix S' x y ≤ readMatrix S x y) ∧
        ∀ p ∈ ps, readMatrix S' p.1 z + readMatrix S' z p.2 ≤ D p.1 p.2 := by
  induction ps with
  | nil =>
    rintro D₀ S _ hS _ rfl
    exact ⟨⟨_, hS⟩, fun _ _ => le_rfl, by simp⟩
  | cons p ps ih =>
    intro D₀ S S' hS hSD hS'
    obtain ⟨hi, hj, hij⟩ := ne_of_not_isLocalPair (hps p (by simp))
    obtain ⟨⟨D₁, h₁⟩, hle, hp, -⟩ := decoupleStep_spec (pick := pick) hS hSD hi hj hij rfl
    obtain ⟨hF, hFle, hFp⟩ := ih (fun q hq => hps q (by simp [hq])) h₁
      (fun i j => (hle i j).trans (hSD i j)) hS'
    refine ⟨hF, fun x y => (hFle x y).trans (hle x y), fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (add_le_add (hFle _ _) (hFle _ _)).trans hp
    · exact hFp q hq

/-- Preferring the distances to `z` of a decoupling keeps its schedules. -/
private theorem isFeasiblePotential_foldl_decoupleStep [Nontrivial G]
    (h : close C (List.finRange n) = .inr C')
    (hC : ∀ i j, ¬ IsLocalPair z owner i j → C' i z + C' z j ≤ D i j)
    {ps : List (Fin n × Fin n)} (hps : ∀ p ∈ ps, ¬ IsLocalPair z owner p.1 p.2) :
    ∀ {D₀ : Fin n → Fin n → WithTop G} {S : Vector (WithTop G) (n * n)},
      close D₀ (List.finRange n) = .inr (readMatrix S) → (∀ i j, readMatrix S i j ≤ D i j) →
      (∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph (readMatrix S)).IsFeasiblePotential (fun _ => True) s) →
      ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph (readMatrix (ps.foldl
          (decoupleStep z D fun i _ => (C' i z).untopD 0) S))).IsFeasiblePotential
            (fun _ => True) s := by
  induction ps with
  | nil => exact fun _ _ hCS => hCS
  | cons p ps ih =>
    intro D₀ S hS hSD hCS
    have hp := hps p (by simp)
    obtain ⟨hi, hj, hij⟩ := ne_of_not_isLocalPair hp
    obtain ⟨⟨D₁, h₁⟩, hle, -, hkeep⟩ := decoupleStep_spec
      (pick := fun i _ => (C' i z).untopD 0) hS hSD hi hj hij rfl
    refine ih (fun q hq => hps q (by simp [hq])) h₁ (fun i j => (hle i j).trans (hSD i j))
      fun s hs => hkeep s (hCS s hs) fun w hw => ?_
    have hsum := hC _ _ hp
    have hle₁ := le_of_forall_isFeasiblePotential_of_close_eq_inr List.mem_finRange h hCS hi
    have hle₂ := le_of_forall_isFeasiblePotential_of_close_eq_inr List.mem_finRange h hCS hj.symm
    have hs' := isFeasiblePotential_distanceGraph_iff.mp
      ((isFeasiblePotential_iff_of_close_eq_inr h).mpr hs)
    have hs₁ := hs' p.1 z
    have hs₂ := hs' z p.2
    rw [hw] at hsum
    cases hc : C' p.1 z with
    | top => simp [hc] at hsum
    | coe c =>
      cases hd : C' z p.2 with
      | top => simp [hd] at hsum
      | coe d =>
        rw [hc] at hsum hle₁ hs₁
        rw [hd] at hsum hle₂ hs₂
        norm_cast at hsum hs₁ hs₂
        obtain ⟨h₁, h₂⟩ := boundToRef_spec hle₁ hle₂ hsum
        exact ⟨hs₁.trans (add_le_add_right h₁ _), hs₂.trans (add_le_add_right h₂ _)⟩

variable [DecidableEq ι]

private theorem mem_crossPairs {p : Fin n × Fin n} :
    p ∈ crossPairs z owner ↔ ¬ IsLocalPair z owner p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp [crossPairs, List.pair_mem_product]

/-- **The program is sound** ([Hunsberger2002], Theorem 19 for the strategy of Theorem 21, p. 473):
its output is a decoupling, whatever the choices `pick`. -/
theorem isDecoupling_of_decouple_eq_some {pick : Fin n → Fin n → G}
    (h : decouple z owner pick D = some C) : IsDecoupling z owner D C := by
  rw [decouple] at h
  cases hE : close D (List.finRange n) with
  | inl k => simp [hE] at h
  | inr E =>
    simp only [hE, Option.some.injEq] at h
    have hED := le_of_close_eq_inr hE
    rw [← readMatrix_storeMatrix E] at hE hED
    obtain ⟨⟨D₁, hF⟩, hle, hp⟩ := foldl_decoupleStep_spec (z := z) (owner := owner) pick
      (fun p hp => mem_crossPairs.mp hp) hE hED rfl
    subst h
    exact isDecoupling_ite List.mem_finRange hF (fun i j => (hle i j).trans (hED i j))
      fun i j hl => hp (i, j) (mem_crossPairs.mpr hl)

/-- **The program is complete** ([Hunsberger2002], Corollary 23 for the strategy of Theorem 21,
p. 474): it has an output exactly when the network has a schedule, and so
(`exists_isDecoupling_iff`) exactly when it has a decoupling. -/
theorem isSome_decouple_iff {pick : Fin n → Fin n → G} :
    (decouple z owner pick D).isSome ↔
      ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  rw [exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange, decouple]
  cases close D (List.finRange n) <;> simp

/-- **Every decoupling is within an output**: for each decoupling `C` there are choices for which
the output allows all schedules of `C`. So the greedy strategy excludes no decoupling, except in
favour of one that leaves the agents at least as much freedom. This is not in the source. -/
theorem IsDecoupling.exists_decouple_eq_some (hC : IsDecoupling z owner D C) :
    ∃ pick C₁, decouple z owner pick D = some C₁ ∧
      ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph C₁).IsFeasiblePotential (fun _ => True) s := by
  obtain ⟨s₀, hs₀⟩ := exists_isDecoupling_iff.mp ⟨C, hC⟩
  cases subsingleton_or_nontrivial G with
  | inl _ =>
    obtain ⟨C₁, h⟩ := Option.isSome_iff_exists.mp
      ((isSome_decouple_iff (z := z) (owner := owner) (pick := 0)).mpr ⟨s₀, hs₀⟩)
    exact ⟨_, C₁, h, fun _ _ _ _ => (Subsingleton.elim _ _).le⟩
  | inr _ =>
    obtain ⟨C', hC'⟩ :=
      (exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange).mp hC.consistent
    obtain ⟨E, hE⟩ := (exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange).mp ⟨s₀, hs₀⟩
    have hD : ∀ i, 0 ≤ D i i := fun i =>
      WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := s₀ i))
        (by simpa using isFeasiblePotential_distanceGraph_iff.mp hs₀ i i)
    have hsum :=
      ((isDecoupling_iff_of_close_eq_inr hD hC.isLocalPair List.mem_finRange hC').mp hC).2
    refine ⟨fun i _ => (C' i z).untopD 0, _, by simp only [decouple, hE]; rfl, fun s hs => ?_⟩
    rw [← readMatrix_storeMatrix E] at hE
    have hF := isFeasiblePotential_foldl_decoupleStep (owner := owner) hC' hsum
      (fun p hp => mem_crossPairs.mp hp) hE (le_of_close_eq_inr hE)
      (fun s hs => (isFeasiblePotential_iff_of_close_eq_inr hE).mpr (hC.isFeasiblePotential s hs))
      s hs
    rw [isFeasiblePotential_distanceGraph_iff] at hF ⊢
    intro i j
    split_ifs
    · exact hF i j
    · simp

end Program

/-! ### Flat-array compiler backend -/

section CompilerImpl

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq V]

private theorem readMatrix_flatIdx {n : ℕ} (arr : Vector (WithTop G) (n * n)) (i j : Fin n) :
    arr[n * i.val + j.val]'(Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt) =
      readMatrix arr i j := by
  simp only [readMatrix, fetch, finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm]

private theorem storeMatrix_readMatrix {n : ℕ} (S : Vector (WithTop G) (n * n)) :
    storeMatrix (readMatrix S) = S :=
  Vector.ext fun k hk => by simp [storeMatrix, readMatrix, store, fetch, Nat.mod_add_div]

/-- Lowers `arr[idx]` to `cand` in place (when unshared) if `arr[idx] = ⊤` or `cand < cur`. -/
@[inline]
private def setMinFlat {n : ℕ} (decLT : DecidableLT G) (arr : Vector (WithTop G) (n * n))
    (idx : ℕ) (hidx : idx < n * n) (cand : G) : Vector (WithTop G) (n * n) :=
  match arr[idx] with
  | ⊤ => arr.set idx (cand : WithTop G) hidx
  | (cur : G) => @ite _ (cand < cur) (decLT cand cur) (arr.set idx (cand : WithTop G) hidx) arr

/-- Relaxes row `x` of a flat `n × n` matrix in place (when unshared) against `cx + row[j]`
for columns `≥ j`. -/
private def relaxRowFlat {n : ℕ} (addG : G → G → G) (decLT : DecidableLT G)
    (cx : G) (row : Vector (WithTop G) n) (arr : Vector (WithTop G) (n * n))
    (x : Fin n) (rowOff : ℕ) (hrow : rowOff = n * x.val) (j : ℕ) :
    Vector (WithTop G) (n * n) :=
  if hj : j < n then
    let arr' := match row[j] with
      | ⊤ => arr
      | (ry : G) =>
        let hidx : rowOff + j < n * n := hrow.symm ▸ Nat.mul_add_lt_mul_of_lt_of_lt x.isLt hj
        setMinFlat decLT arr (rowOff + j) hidx (addG cx ry)
    relaxRowFlat addG decLT cx row arr' x rowOff hrow (j + 1)
  else arr
termination_by n - j

/-- Relaxes rows `≥ i` of a flat `n × n` matrix in place (when unshared) against
`col[i] + row[j]`. -/
private def relaxMatFlat {n : ℕ} (addG : G → G → G) (decLT : DecidableLT G)
    (col row : Vector (WithTop G) n) (arr : Vector (WithTop G) (n * n)) (i : ℕ) :
    Vector (WithTop G) (n * n) :=
  if hi : i < n then
    let arr' := match col[i] with
      | ⊤ => arr
      | (cx : G) => relaxRowFlat addG decLT cx row arr ⟨i, hi⟩ (n * i) rfl 0
    relaxMatFlat addG decLT col row arr' (i + 1)
  else arr
termination_by n - i

end CompilerImpl

section CompilerDecouple

omit [IsOrderedAddMonoid G] [DecidableEq V]

/-- Runs Floyd-Warshall pivot rounds over `List.finRange n` on a flat `n × n` matrix via
`closeWith`. -/
private def closeFlat {n : ℕ} (addG : G → G → G) (decLT : DecidableLT G)
    (arr : Vector (WithTop G) (n * n)) : Fin n ⊕ Vector (WithTop G) (n * n) :=
  closeWith (fun a i j => a[n * i.val + j.val]'(Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt))
    (fun a k =>
      let col : Vector (WithTop G) n := Vector.ofFn fun x =>
        a[n * x.val + k.val]'(Nat.mul_add_lt_mul_of_lt_of_lt x.isLt k.isLt)
      let row : Vector (WithTop G) n := Vector.ofFn fun y =>
        a[n * k.val + y.val]'(Nat.mul_add_lt_mul_of_lt_of_lt k.isLt y.isLt)
      relaxMatFlat addG decLT col row a 0)
    arr (List.finRange n)

/-- Processes cross-pairs `(i, j)` for fixed `i ≠ z` and `j ≥ j₀` on a flat `n × n` matrix. -/
private def decoupleRowFlat {n : ℕ} [DecidableEq ι] (addG : G → G → G) (decLT : DecidableLT G)
    (z : Fin n) (owner : Fin n → ι) (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G)
    (i : Fin n) (oi : ι) (arr : Vector (WithTop G) (n * n)) (j : ℕ) :
    Vector (WithTop G) (n * n) :=
  if hj : j < n then
    let jf : Fin n := ⟨j, hj⟩
    let arr' :=
      if jf = z ∨ oi = owner jf then arr
      else match D i jf with
        | ⊤ => arr
        | (w : G) =>
          let eiz := arr[n * i.val + z.val]'(Nat.mul_add_lt_mul_of_lt_of_lt i.isLt z.isLt)
          let ezj := arr[n * z.val + jf.val]'(Nat.mul_add_lt_mul_of_lt_of_lt z.isLt jf.isLt)
          let need : Bool := match eiz, ezj with
            | (a0 : G), (b0 : G) => @decide (w < addG a0 b0) (decLT w (addG a0 b0))
            | _, _ => true
          match need with
          | true =>
            let a := boundToRef eiz ezj w (pick i jf)
            let h1 := Nat.mul_add_lt_mul_of_lt_of_lt i.isLt z.isLt
            let h2 := Nat.mul_add_lt_mul_of_lt_of_lt z.isLt jf.isLt
            let tightened := setMinFlat decLT (setMinFlat decLT arr (n * i.val + z.val) h1 a)
              (n * z.val + jf.val) h2 (w - a)
            match closeFlat addG decLT tightened with
            | .inl _ => arr
            | .inr arr₂ => arr₂
          | false => arr
    decoupleRowFlat addG decLT z owner pick D i oi arr' (j + 1)
  else arr
termination_by n - j

/-- Processes cross-pairs `(i, j)` for rows `i ≥ i₀` on a flat `n × n` matrix. -/
private def decoupleRowsFlat {n : ℕ} [DecidableEq ι] (addG : G → G → G) (decLT : DecidableLT G)
    (z : Fin n) (owner : Fin n → ι) (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G)
    (arr : Vector (WithTop G) (n * n)) (i : ℕ) : Vector (WithTop G) (n * n) :=
  if hi : i < n then
    let r : Fin n := ⟨i, hi⟩
    let arr' := if r = z then arr
      else decoupleRowFlat addG decLT z owner pick D r (owner r) arr 0
    decoupleRowsFlat addG decLT z owner pick D arr' (i + 1)
  else arr
termination_by n - i

/-- Flat-array compiler backend for `decouple`.

Materializes `D` into one flat `n × n` vector, runs Floyd-Warshall rounds in place (`closeFlat`)
using transient length-`n` column/row vectors, and folds tightening cross-pairs directly without
allocating `crossPairs`, `lowerRef` closures, or per-step `PivotLookupTree`/`storeMatrix` tables.
Separate from caller-supplied `[DecidableEq ι]`, `[AddCommGroup G]`, `[LinearOrder G]`, `owner`,
`pick`, and `D` evaluation costs, it performs `O(n^3)` `WithTop G` operations for the initial
closure plus `O(n^3)` `WithTop G` operations per tightened cross-pair (`O(n^5)` worst-case across
at most `n^2` cross-pairs), with `O(n^2)` matrix storage and `O(1)` array lookup per output query.
An unconditional `@[csimp]` replacement cannot skip pivots without `[IsOrderedAddMonoid G]` in
`decouple`'s signature. -/
def decoupleImpl {n : ℕ} [DecidableEq ι] (z : Fin n) (owner : Fin n → ι)
    (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G) :
    Option (Fin n → Fin n → WithTop G) :=
  let addG : G → G → G := Add.add
  let decLT : DecidableLT G := inferInstance
  match closeFlat addG decLT (storeMatrix D) with
  | .inl _ => none
  | .inr arr =>
    let arr' := decoupleRowsFlat addG decLT z owner pick D arr 0
    some fun i j =>
      if i = z ∨ j = z ∨ owner i = owner j then
        arr'[n * i.val + j.val]'(Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt)
      else ⊤

omit [AddCommGroup G] in
private theorem setMinFlat_get {n : ℕ} (decLT : DecidableLT G) (arr : Vector (WithTop G) (n * n))
    (u v : Fin n) (cand : G) :
    readMatrix (setMinFlat decLT arr
        (n * u.val + v.val) (Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt) cand) =
      tightenArc (readMatrix arr) u v (cand : WithTop G) := funext₂ fun a b => by
  simp only [setMinFlat, tightenArc, ← readMatrix_flatIdx]
  by_cases h : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h
    cases hcur : arr[n * a.val + b.val]'(Nat.mul_add_lt_mul_of_lt_of_lt a.isLt b.isLt) <;>
      simp only [Vector.getElem_set_self, min_def, and_self, ↓reduceIte] <;>
      split_ifs <;> simp_all
  · have hne : n * u.val + v.val ≠ n * a.val + b.val := fun h' => h <| Prod.mk.inj <|
      finProdFinEquiv.injective <| Fin.ext <| by
        simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm] using h'.symm
    cases arr[n * u.val + v.val]'(Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt) with
    | top => simp [h, hne]
    | coe cur => by_cases hlt : cand < cur <;> simp [h, hne, hlt]

private theorem relaxRowFlat_get {n : ℕ} (decLT : DecidableLT G) (cx : G)
    (row : Vector (WithTop G) n) (arr : Vector (WithTop G) (n * n))
    (x : Fin n) (rowOff : ℕ) (hrow : rowOff = n * x.val) (j : ℕ) (a b : Fin n) :
    readMatrix (relaxRowFlat (· + ·) decLT cx row arr x rowOff hrow j) a b =
      if a = x ∧ j ≤ b.val then min (readMatrix arr a b) ((cx : WithTop G) + row[b.val])
      else readMatrix arr a b := by
  unfold relaxRowFlat
  by_cases hj : j < n
  · rw [dite_eq_left hj, relaxRowFlat_get decLT cx row _ x rowOff hrow (j + 1) a b]
    subst hrow
    cases hry : row[j] with
    | top => split_ifs <;> first | rfl | omega | simp [show b.val = j by omega, hry]
    | coe ry =>
      simp only [setMinFlat_get decLT arr x ⟨j, hj⟩ (cx + ry), tightenArc, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | simp [show b.val = j by omega, hry, ← WithTop.coe_add]
  · rw [dite_eq_right hj, ite_eq_right (by omega)]
termination_by n - j

private theorem relaxMatFlat_get {n : ℕ} (decLT : DecidableLT G)
    (col row : Vector (WithTop G) n) (arr : Vector (WithTop G) (n * n)) (i : ℕ) (a b : Fin n) :
    readMatrix (relaxMatFlat (· + ·) decLT col row arr i) a b =
      if i ≤ a.val then min (readMatrix arr a b) (col[a.val] + row[b.val])
      else readMatrix arr a b := by
  unfold relaxMatFlat
  by_cases hi : i < n
  · rw [dite_eq_left hi, relaxMatFlat_get decLT col row _ (i + 1) a b]
    cases hci : col[i] with
    | top => split_ifs <;> first | rfl | omega | simp [show a.val = i by omega, hci]
    | coe cx =>
      simp only [relaxRowFlat_get, Fin.ext_iff, Nat.zero_le, and_true]
      split_ifs <;> first | rfl | omega | simp [show a.val = i by omega, hci]
  · rw [dite_eq_right hi, ite_eq_right (by omega)]
termination_by n - i

private theorem closeFlat_spec {n : ℕ} (decLT : DecidableLT G) (arr : Vector (WithTop G) (n * n)) :
    (closeFlat (· + ·) decLT arr).map id readMatrix =
      close (readMatrix arr) (List.finRange n) := by
  rw [closeFlat, show (fun (a : Vector (WithTop G) (n * n)) (i j : Fin n) =>
      a[n * i.val + j.val]'_) = readMatrix from funext fun a => funext₂ (readMatrix_flatIdx a)]
  exact map_closeWith (fun a k => funext₂ fun x y => by
    simp [relaxMatFlat_get, readMatrix_flatIdx, relax]) arr (List.finRange n)

private theorem decoupleRowFlat_spec {n : ℕ} [DecidableEq ι] (decLT : DecidableLT G)
    (z : Fin n) (owner : Fin n → ι) (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G)
    (i : Fin n) (hiz : i ≠ z) (arr : Vector (WithTop G) (n * n)) (j : ℕ) :
    decoupleRowFlat (· + ·) decLT z owner pick D i (owner i) arr j =
      ((List.finRange n).drop j).foldl (fun S c =>
        if IsLocalPair z owner i c then S else decoupleStep z D pick S (i, c)) arr := by
  unfold decoupleRowFlat
  by_cases hj : j < n
  · rw [dite_eq_left hj, List.drop_eq_getElem_cons (by simpa using hj), List.getElem_finRange,
      Fin.cast_mk, List.foldl_cons, decoupleRowFlat_spec decLT z owner pick D i hiz _ (j + 1)]
    congr 1
    by_cases hl : (⟨j, hj⟩ : Fin n) = z ∨ owner i = owner ⟨j, hj⟩
    · simp [hl, IsLocalPair]
    simp only [hl, ite_false, IsLocalPair, hiz, false_or, decoupleStep]
    cases D i ⟨j, hj⟩ with
    | top => simp
    | coe w =>
      simp only [WithTop.coe_ne_top, dite_false, WithTop.untop_coe,
        readMatrix_flatIdx arr i z, readMatrix_flatIdx arr z ⟨j, hj⟩]
      rw [show ∀ x y : WithTop G, (match x, y with
            | (a0 : G), (b0 : G) => @decide (w < a0 + b0) (decLT w (a0 + b0)) | _, _ => true) =
          !decide (x + y ≤ w) from by
        rintro (_ | _) (_ | _) <;>
          simp [WithTop.none_eq_top, WithTop.optionSome_eq_some, ← WithTop.coe_add, ← not_le]]
      by_cases hle : readMatrix arr i z + readMatrix arr z ⟨j, hj⟩ ≤ w
      · simp [hle]
      simp only [hle, decide_false, Bool.not_false, ite_false]
      set a := boundToRef (readMatrix arr i z) (readMatrix arr z ⟨j, hj⟩) w (pick i ⟨j, hj⟩)
      have hcf := closeFlat_spec decLT (setMinFlat decLT
        (setMinFlat decLT arr _ (Nat.mul_add_lt_mul_of_lt_of_lt i.isLt z.isLt) a)
        _ (Nat.mul_add_lt_mul_of_lt_of_lt z.isLt hj) (w - a))
      rw [setMinFlat_get decLT _ z ⟨j, hj⟩, setMinFlat_get, ← lowerRef] at hcf
      cases hres : closeFlat (· + ·) decLT _ <;> simp [← hcf, hres, storeMatrix_readMatrix]
  · simp [hj, List.drop_eq_nil_of_le ((@List.length_finRange n).symm ▸ Nat.le_of_not_lt hj)]
termination_by n - j

private theorem decoupleRowsFlat_spec {n : ℕ} [DecidableEq ι] (decLT : DecidableLT G)
    (z : Fin n) (owner : Fin n → ι) (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G)
    (arr : Vector (WithTop G) (n * n)) (i : ℕ) :
    decoupleRowsFlat (· + ·) decLT z owner pick D arr i =
      ((List.finRange n).drop i).foldl (fun acc r => (List.finRange n).foldl (fun S c =>
        if IsLocalPair z owner r c then S else decoupleStep z D pick S (r, c)) acc) arr := by
  unfold decoupleRowsFlat
  by_cases hi : i < n
  · rw [dite_eq_left hi, List.drop_eq_getElem_cons (by simpa using hi),
      List.getElem_finRange, List.foldl_cons, decoupleRowsFlat_spec decLT z owner pick D _ (i + 1)]
    congr 1
    by_cases hrz : (⟨i, hi⟩ : Fin n) = z
    · simp [hrz, IsLocalPair]
    · simp [hrz, decoupleRowFlat_spec decLT z owner pick D ⟨i, hi⟩ hrz arr 0]
  · simp [hi, List.drop_eq_nil_of_le ((@List.length_finRange n).symm ▸ Nat.le_of_not_lt hi)]
termination_by n - i

end CompilerDecouple

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq V] in
/-- Unconditional compiler replacement of `decouple` by `decoupleImpl`. -/
@[csimp] theorem decouple_eq_decoupleImpl : @decouple = @decoupleImpl := by
  funext ι G _ _ n _ z owner pick D
  simp only [decouple, decoupleImpl, show (Add.add : G → G → G) = (· + ·) from rfl]
  conv_lhs => rw [← readMatrix_storeMatrix D, ← closeFlat_spec (inferInstance : DecidableLT G)]
  cases closeFlat (· + ·) (inferInstance : DecidableLT G) (storeMatrix D) with
  | inl k => rfl
  | inr arr =>
    simp only [Sum.map_inr, readMatrix_storeMatrix, storeMatrix_readMatrix, decoupleRowsFlat_spec,
      List.drop_zero, crossPairs, List.foldl_filter, List.product, List.foldl_flatMap,
      List.foldl_map, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, ite_not]
    exact congrArg some (funext₂ fun i j =>
      ite_congr rfl (fun _ => (readMatrix_flatIdx _ i j).symm) (fun _ => rfl))

/-! ### Examples

Agent `false` owns time-point `1` and agent `true` owns `2`. Both times are at least `0` and at most
`4` after the reference time-point `0`, and `t 1 ≤ t 2 ≤ t 1 + 1`. -/

private def pair : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, 4, 4], ![0, ⊤, 1], ![0, 0, ⊤]]

private def pairOwner : Fin 3 → Bool := ![false, false, true]

/-! With the preference `-2`, the program fixes `t 1` at `2` and allows
`2` or `3` for `t 2`. -/

private def pairDecoupled : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![0, 2, 3], ![((-2 : ℤ) : WithTop ℤ), 0, ⊤], ![((-2 : ℤ) : WithTop ℤ), ⊤, 1]]

private theorem decouple_pair :
    decouple 0 pairOwner (fun _ _ => -2) pair = some pairDecoupled := by
  decide +kernel

private example : IsDecoupling 0 pairOwner pair pairDecoupled :=
  isDecoupling_of_decouple_eq_some decouple_pair

/-- Each schedule violates the other owner's constraints. The raw gap is `6`, but the gap
measured from the two reference times is bounded by `1`. -/
private example :
    let s : Fin 3 → ℤ := ![0, 2, 4]
    let t : Fin 3 → ℤ := ![5, 5, 8]
    (t 2 - t 0) - (s 1 - s 0) ≤ 1 := by
  dsimp only
  have h := (isDecoupling_of_decouple_eq_some decouple_pair).sub_le_of_owner_ne
    (i := 1) (j := 2) (s := ![0, 2, 4]) (t := ![5, 5, 8]) (by decide)
    (by unfold MeetsOwn; decide) (by unfold MeetsOwn; decide)
  exact WithTop.coe_le_coe.mp h

/-- With one owner, two schedules of `pair` can have a mixed gap of `4` across the bound `1`. -/
private example :
    let s : Fin 3 → ℤ := ![0, 0, 0]
    let t : Fin 3 → ℤ := ![0, 4, 4]
    IsDecoupling 0 (fun _ => false) pair pair ∧
      (distanceGraph pair).IsFeasiblePotential (fun _ => True) s ∧
      (distanceGraph pair).IsFeasiblePotential (fun _ => True) t ∧
      pair 1 2 < (((t 2 - t 0) - (s 1 - s 0) : ℤ) : WithTop ℤ) := by
  dsimp only
  have hs : (distanceGraph pair).IsFeasiblePotential (fun _ => True) ![0, 0, 0] :=
    isFeasiblePotential_distanceGraph_iff.mpr (by decide)
  exact ⟨⟨fun _ _ _ => Or.inr (Or.inr rfl), ⟨_, hs⟩, fun _ h => h⟩, hs,
    isFeasiblePotential_distanceGraph_iff.mpr (by decide), by decide⟩

/-! Dropping the entries between the agents is not enough: `t 1 = 0` and `t 2 = 4` meet the rest. -/

private example : ¬ IsDecoupling 0 pairOwner pair
    fun i j => if IsLocalPair 0 pairOwner i j then pair i j else ⊤ := fun h => by
  have := h.isFeasiblePotential ![0, 0, 4] (isFeasiblePotential_distanceGraph_iff.mpr (by decide))
  exact absurd (isFeasiblePotential_distanceGraph_iff.mp this) (by decide)

/-! A network with no schedule has no output. -/

private example : decouple 0 pairOwner (fun _ _ => 0)
    ![![⊤, 1, ⊤], ![⊤, ⊤, ((-3 : ℤ) : WithTop ℤ)], ![1, ⊤, ⊤]] = none := by
  decide +kernel

/-! The characterization needs the diagonal of `D`: with a negative entry there, the network has no
schedule and so no decoupling, but the conditions do not see it. -/

private example : ∃ D C : Fin 1 → Fin 1 → WithTop ℤ, close C [0] = .inr C ∧
    (∀ i j, i ≠ j → C i j ≤ D i j) ∧ (∀ i j : Fin 1, IsLocalPair 0 id i j) ∧
    ¬ IsDecoupling 0 id D C := by
  refine ⟨fun _ _ => ((-1 : ℤ) : WithTop ℤ), fun _ _ => ⊤, ?_,
    fun i j h => absurd (Subsingleton.elim i j) h, by decide, fun h => ?_⟩
  · simp [close, closeWith, funext_iff, relax]
  · obtain ⟨s, hs⟩ := exists_isDecoupling_iff.mp ⟨_, h⟩
    have := isFeasiblePotential_distanceGraph_iff.mp hs 0 0
    norm_cast at this
    omega

/-! In the trivial group, the network with no constraints is a decoupling of one with an entry `0`
between the agents, but its distances are `⊤`. -/

private example [Subsingleton G] : ∃ D C : Fin 3 → Fin 3 → WithTop G,
    IsDecoupling 0 pairOwner D C ∧ close C [0, 1, 2] = .inr C ∧ ¬ C 1 0 + C 0 2 ≤ D 1 2 := by
  refine ⟨fun _ _ => 0, fun _ _ => ⊤, ⟨by simp, ⟨0, ?_⟩, fun s _ => ?_⟩, ?_, by simp⟩
  · exact isFeasiblePotential_distanceGraph_iff.mpr (by simp)
  · exact fun _ _ => (Subsingleton.elim _ _).le
  · simp [close, closeWith, funext_iff, relax]

/-- For `i = j = z`, a step with the values `2` and `0` lowers the one entry to `0`. It does not add
up to `D i j = 2` with itself. `decouple` does not use this pair. -/
private example : readMatrix (decoupleStep (0 : Fin 1) (fun _ _ => ((2 : ℤ) : WithTop ℤ))
    (fun _ _ => 2) (storeMatrix fun _ _ => ((2 : ℤ) : WithTop ℤ)) (0, 0)) 0 0 = 0 ∧
    crossPairs (0 : Fin 1) id = [] := by
  decide +kernel

/-- For `i = j = z`, `lowerRef` applies both bounds to the one entry. -/
private example : lowerRef () (fun _ _ => (⊤ : WithTop ℤ)) () () 1 0 () () = 0 ∧
    lowerRef () (fun _ _ => (⊤ : WithTop ℤ)) () () 0 1 () () = 0 := by
  decide

end Cslib.Algorithms.TemporalNetworks
