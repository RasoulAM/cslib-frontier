/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
public import Mathlib.Order.SupClosed
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Algebra.Order.Group.Int -- shake: keep (`IsOrderedAddMonoid ℤ`, by instance search)
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The minimal network of a simple temporal network

Closing the distance matrix `D` of a consistent simple temporal network under path consistency
(`close`) gives a matrix `D'` with the same schedules
(`isFeasiblePotential_iff_of_close_eq_inr`). This file proves that `D'` answers questions about
those schedules directly, when the pivots include every time-point:

* times for some of the time-points that meet the entries of `D'` among them extend to a whole
  schedule (`exists_isFeasiblePotential_eqOn_of_close_eq_inr`), so a schedule can be built one
  time-point at a time, in any order, without backtracking;
* for `i ≠ j`, the differences `s j - s i` over all schedules `s` are exactly the `d` with
  `-D' j i ≤ d ≤ D' i j` (`exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`), where an
  entry `⊤` leaves its side unbounded;
* so no off-diagonal entry can be lowered without losing a schedule: `D'` is the minimal network
  (`le_of_forall_isFeasiblePotential_of_close_eq_inr`).

These are Theorem 3.3 and Corollaries 3.4 and 3.5 of [DechterMeiriPearl1991]. The extension
step is the source's. The proofs are about shortest distances and feasible potentials in any
weighted graph, in `CslibFrontier.Algorithms.ShortestPaths.DistancePotential`.

Conversely, a nonempty family of integer schedules determines a canonical distance matrix by
taking the least upper bound of each target-minus-source difference. On finitely many
time-points, closure under pointwise min, pointwise max and uniform integer shifts suffices for
the feasible potentials of that matrix to recover the family.
This is Proposition 5.3 (1) and the integer membership consequence of (2) in [Murota2003].

## Differences from the temporal constraint networks source

* Times lie in any linearly ordered commutative group rather than the reals, so integer bounds
  have integer schedules. Subtraction is needed: over the nonpositive integers, the single
  constraint `t 0 ≤ t 1 - 1` does not let `t 0 = 0` extend to `t 1`. Equivalence needs only a
  linearly ordered commutative monoid, and holds for any list of pivots.
* The source starts from a consistent network and its shortest path lengths `d i j`. Here the
  hypothesis is that path consistency through every time-point returns `D'`, which holds for some
  `D'` exactly when the network is consistent (`exists_isFeasiblePotential_iff_close_eq_inr`).
  Off the diagonal the entries of `D'` are then shortest path lengths
  (`isShortestDistanceMatrix_zeroDiag_of_close_eq_inr`).
* Entries may be `⊤`, where there is no path and so no constraint.
* `close` does not reset the diagonal to `0`, so a diagonal entry of `D'` can be positive or `⊤`.
  With every time-point a pivot it is never negative, so it constrains nothing. Decomposability and
  equivalence allow for it, but tightness and minimality are false on the diagonal and are stated
  for `i ≠ j`.
* Minimality compares `D'` with every distance matrix that all schedules meet, not only with those
  that have the same schedules. A matrix gives each pair one interval, where the source's networks
  may give several.
* There is no reference time-point `X₀`, fixed at time `0`, and so no unary constraints. Fixing any
  one time-point `i` at any time `a` plays that role.
* The set of time-points already placed may be empty, and need not contain a reference point.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_iff_of_close_eq_inr`: a closed matrix has
  the schedules of the original.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eqOn_of_close_eq_inr`:
  decomposability.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`: the
  feasible differences between two time-points.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eq_add_of_close_eq_inr`,
  `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_add_le_of_close_eq_inr`: a finite
  entry is attained, and an entry `⊤` leaves the difference unbounded.
* `Cslib.Algorithms.TemporalNetworks.le_of_forall_isFeasiblePotential_of_close_eq_inr`: the closed
  matrix is the minimal network.

* `Cslib.Algorithms.TemporalNetworks.exists_isLUB_scheduleDifferences`: the canonical integer
  difference bounds have zero diagonal and satisfy the directed triangle inequality.
* `Cslib.Algorithms.TemporalNetworks.mem_iff_isFeasiblePotential_of_isLUB_scheduleDifferences`:
  the canonical bounds describe membership in a closed family of integer schedules.

## References

* [Dechter, Meiri and Pearl, *Temporal constraint networks*][DechterMeiriPearl1991], Section 3:
  Theorem 3.3 and Corollaries 3.4 and 3.5; Appendix A: proof of Corollary 3.5.
* [Murota, *Discrete Convex Analysis*][Murota2003], §5.3, Proposition 5.3 (1), equation (5.8),
  and the integer membership consequence of (2), p. 124.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-! ### Closing keeps the schedules -/

/-- **Closing keeps the schedules**: a closed matrix and the original have the same ones. The
pivots need not include every time-point. [DechterMeiriPearl1991] notes this for shortest path
lengths (pp. 69, 71). -/
theorem isFeasiblePotential_iff_of_close_eq_inr [AddCommMonoid G] [LinearOrder G]
    [IsOrderedAddMonoid G] {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {s : V → G} :
    (distanceGraph D').IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s :=
  (IsRealizedByWalks.isFeasiblePotential_iff
    (fun _ _ _ hw => exists_isWalk_walkWeight_eq_of_close_eq_inr h hw)
    (le_of_close_eq_inr h)).symm

/-! ### Extending partial schedules -/

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Decomposability** ([DechterMeiriPearl1991], Theorem 3.3, pp. 69-70): times `t` for a set `S`
of time-points that meet the closed entries within `S` extend to a schedule of the original
network.

The values of `t` outside `S` are ignored, and `S` may be empty. Diagonal entries need no check,
since a closed one is never negative. The pivots must include every
time-point: a path through one that is missing can rule out an extension that no entry within `S`
rules out. They make `V` finite. The source's times are real and its proof takes `S` nonempty; its
networks also fix a reference time-point at `0`, which here is one more member of `S`. -/
theorem exists_isFeasiblePotential_eqOn_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {S : Set V} {t : V → G}
    (ht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (t j : WithTop G) ≤ t i + D' i j) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t S := by
  classical
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  obtain ⟨s, hs, hst⟩ := hd.exists_isFeasiblePotential_eqOn (S := S) (t := t) fun i hi j hj => by
    rcases eq_or_ne i j with rfl | hij
    · simp [zeroDiag]
    · exact zeroDiag_of_ne D' hij ▸ ht i hi j hj hij
  exact ⟨s, hd.isFeasiblePotential_iff.mpr hs, hst⟩

/-! ### The entries are tight -/

/-- **Feasible differences** ([DechterMeiriPearl1991], Corollaries 3.4 and 3.5, p. 71 and
Appendix A): with `i` at any time `a`, some schedule puts `j` at `a + d` exactly when
`-D' j i ≤ d ≤ D' i j`. An entry `⊤` leaves its side unbounded.

With `i` the reference time-point and `a = 0`, this is Corollary 3.4: the feasible values of `X_j`
are `[-d_{j0}, d_{0j}]`. For arbitrary `i`, Appendix A proves that every such `d` is
feasible, which gives Corollary 3.5.

It fails for `i = j`, where only `d = 0` is feasible but the closed entry `D' i i` can be
positive. -/
theorem exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    (a d : G) :
    (∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s i = a ∧ s j = a + d) ↔
      (d : WithTop G) ≤ D' i j ∧ ((-d : G) : WithTop G) ≤ D' j i := by
  classical
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  simp only [hd.isFeasiblePotential_iff, hd.exists_isFeasiblePotential_apply_eq_iff,
    zeroDiag_of_ne D' hij, zeroDiag_of_ne D' hij.symm]

/-- Any `b` within an off-diagonal closed entry is reached: some schedule puts `j` at least `b`
after `i`. For an entry `⊤` that is every `b`, so the difference has no upper bound. -/
theorem exists_isFeasiblePotential_add_le_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    {b : G} (hb : (b : WithTop G) ≤ D' i j) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s i + b ≤ s j := by
  classical
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  simp only [hd.isFeasiblePotential_iff]
  exact hd.exists_isFeasiblePotential_add_le (by rwa [zeroDiag_of_ne D' hij])

/-- **Closed entries are tight**: a finite off-diagonal entry is attained with equality by some
schedule. This is the upper endpoint of the interval in [DechterMeiriPearl1991], Corollary 3.5
(p. 71). -/
theorem exists_isFeasiblePotential_eq_add_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    {w : G} (hw : D' i j = w) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s j = s i + w := by
  classical
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  simp only [hd.isFeasiblePotential_iff]
  exact hd.exists_isFeasiblePotential_eq_add (by rwa [zeroDiag_of_ne D' hij])

/-- **The closed matrix is the minimal network** ([DechterMeiriPearl1991], Corollary 3.5, p. 71):
off the diagonal, it lies below every matrix `M` that all schedules of the original network meet.

The source compares only networks with the same schedules, of which the closed matrix is one
(`isFeasiblePotential_iff_of_close_eq_inr`); there `M_{ij}` is the interval `[-d_{ji}, d_{ij}]`,
and one interval contains another exactly when both of its entries are at least the other's. The
source's networks may also allow several disjoint closed intervals for a pair of time-points; `M`
allows one. Over the reals that case follows from
`exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`: finitely many such intervals that cover
the interval of feasible differences have one that contains it. Over the integers it fails, since
`[1, 2]` and `[3, 4]` cover the integers from `1` to `4`.

On the diagonal the statement is false: every schedule meets a diagonal of `0`, but `close` can
leave a positive entry there. `G` must be nontrivial for an entry `⊤`: if `0` is the only time,
then a constraint `0` constrains no more than `⊤`. -/
theorem le_of_forall_isFeasiblePotential_of_close_eq_inr [Nontrivial G]
    {D D' M : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hM : ∀ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s)
    {i j : V} (hij : i ≠ j) : D' i j ≤ M i j := by
  classical
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  rw [← zeroDiag_of_ne D' hij]
  exact hd.le_of_forall (fun s hs => hM s (hd.isFeasiblePotential_iff.mpr hs)) i j

/-! ### Canonical bounds of an integer schedule family -/

/-- The canonical bounds (equation (5.8) of [Murota2003], §5.3, p. 124) of a nonempty integer
schedule family have zero diagonal and satisfy the directed triangle inequality
(Proposition 5.3 (1)). Each bound is the least upper bound of the differences from its source
to its target. The bounds and triangle inequality hold for arbitrary vertex types. -/
theorem exists_isLUB_scheduleDifferences {S : Set (V → ℤ)} (hS : S.Nonempty) :
    ∃ D : V → V → WithTop ℤ,
      (∀ i j, IsLUB ((fun s => ((s j - s i : ℤ) : WithTop ℤ)) '' S) (D i j)) ∧
      (∀ i, D i i = 0) ∧ (∀ i j k, D i k ≤ D i j + D j k) := by
  let D (i j : V) : WithTop ℤ := sSup ((fun s => ((s j - s i : ℤ) : WithTop ℤ)) '' S)
  have hD (i j : V) : IsLUB ((fun s => ((s j - s i : ℤ) : WithTop ℤ)) '' S) (D i j) :=
    WithTop.isLUB_sSup' (hS.image _)
  refine ⟨D, hD, ?_, ?_⟩
  · intro i
    obtain ⟨s, hs⟩ := hS
    refine le_antisymm ((hD i i).2 ?_) ?_
    · rintro _ ⟨t, _, rfl⟩
      simp
    · simpa only [sub_self, WithTop.coe_zero] using (hD i i).1 ⟨s, hs, rfl⟩
  · intro i j k
    apply (hD i k).2
    rintro _ ⟨s, hs, rfl⟩
    change ((s k - s i : ℤ) : WithTop ℤ) ≤ D i j + D j k
    have he : s k - s i = (s j - s i) + (s k - s j) := by omega
    rw [he, WithTop.coe_add]
    exact add_le_add ((hD i j).1 ⟨s, hs, rfl⟩) ((hD j k).1 ⟨s, hs, rfl⟩)

/-- The integer membership consequence of [Murota2003], §5.3, Proposition 5.3 (2), p. 124.
For a nonempty family closed under pointwise min, pointwise max and uniform integer shifts,
the canonical bounds (5.8) describe exactly the family's schedules as feasible potentials.
Finiteness is used to assemble a schedule using pointwise maxima and minima. -/
theorem mem_iff_isFeasiblePotential_of_isLUB_scheduleDifferences [Finite V]
    {S : Set (V → ℤ)} (hS : S.Nonempty) (hL : IsSublattice S)
    (hshift : ∀ s ∈ S, ∀ c : ℤ, (fun v => s v + c) ∈ S)
    {D : V → V → WithTop ℤ}
    (hD : ∀ i j, IsLUB ((fun s => ((s j - s i : ℤ) : WithTop ℤ)) '' S) (D i j))
    {q : V → ℤ} : q ∈ S ↔ (distanceGraph D).IsFeasiblePotential (fun _ => True) q := by
  classical
  simp only [isFeasiblePotential_distanceGraph_iff, ForMathlib.WithTop.coe_le_coe_add_iff]
  refine ⟨fun hq i j => (hD i j).1 ⟨q, hq, rfl⟩, fun hq => ?_⟩
  cases isEmpty_or_nonempty V with
  | inl h =>
    obtain ⟨s, hs⟩ := hS
    exact (funext fun i => (h.false i).elim : s = q) ▸ hs
  | inr h =>
    let := Fintype.ofFinite V
    -- Align each pair's witness at its source, so that it dominates the candidate at its target.
    have pair (i j : V) : ∃ s ∈ S, s i = q i ∧ q j ≤ s j := by
      have hlt : ((q j - q i - 1 : ℤ) : WithTop ℤ) < D i j :=
        (WithTop.coe_lt_coe.mpr (by omega)).trans_le (hq i j)
      obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := (lt_isLUB_iff (hD i j)).mp hlt
      have hdiff : q j - q i - 1 < s j - s i := WithTop.coe_lt_coe.mp hlt
      refine ⟨fun v => s v + (q i - s i), hshift s hs _, ?_, ?_⟩
      · change s i + (q i - s i) = q i
        omega
      · change q j ≤ s j + (q i - s i)
        omega
    choose s hs hsource htarget using pair
    let allVertices : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    let p (i : V) : V → ℤ := Finset.univ.sup' allVertices (s i)
    have hp i : p i ∈ S := hL.supClosed.finsetSup'_mem allVertices (fun j _ => hs i j)
    have hpSource i : p i i = q i := by
      change (Finset.univ.sup' allVertices (s i)) i = q i
      rw [Finset.sup'_apply]
      exact Finset.sup'_eq_of_forall allVertices _ fun j _ => hsource i j
    have hpTarget i j : q j ≤ p i j := by
      change q j ≤ (Finset.univ.sup' allVertices (s i)) j
      rw [Finset.sup'_apply]
      exact (htarget i j).trans (Finset.le_sup' (fun k => s i k j) (Finset.mem_univ j))
    have hmin := hL.infClosed.finsetInf'_mem allVertices (fun i _ => hp i)
    have hEq : Finset.univ.inf' allVertices p = q := by
      funext j
      rw [Finset.inf'_apply]
      exact le_antisymm
        ((Finset.inf'_le (fun i => p i j) (Finset.mem_univ j)).trans (hpSource j).le)
        ((Finset.le_inf'_iff allVertices (fun i => p i j)).mpr fun i _ => hpTarget i j)
    exact hEq ▸ hmin

/-! ### Boundary cases

The unique schedule on the empty vertex type belongs to the nonempty family. -/

private example (q : Empty → ℤ) : q ∈ ({0} : Set (Empty → ℤ)) := by
  obtain ⟨D, hD, _, _⟩ := exists_isLUB_scheduleDifferences (Set.singleton_nonempty (0 : Empty → ℤ))
  have hshift : ∀ s ∈ ({0} : Set (Empty → ℤ)), ∀ c : ℤ,
      (fun v => s v + c) ∈ ({0} : Set (Empty → ℤ)) := by
    intro s _ c
    exact Set.mem_singleton_iff.mpr (funext fun v => v.elim)
  exact (mem_iff_isFeasiblePotential_of_isLUB_scheduleDifferences
    (Set.singleton_nonempty _) isSublattice_singleton hshift hD).mpr
    (isFeasiblePotential_distanceGraph_iff.mpr fun i => i.elim)

/-! Requiring the `true` vertex to be at least two units later yields a tight negative bound
from `true` to `false` and an unbounded difference in the other direction. -/

private example :
    let S : Set (Bool → ℤ) := {s | s false + 2 ≤ s true}
    ∃ D : Bool → Bool → WithTop ℤ, D true false = (-2 : ℤ) ∧ D false true = ⊤ ∧
      ∀ q, q ∈ S ↔ (distanceGraph D).IsFeasiblePotential (fun _ => True) q := by
  intro S
  have witness (n : ℤ) (hn : 2 ≤ n) : (fun b : Bool => if b then n else 0) ∈ S := by
    simpa [S] using hn
  have hS : S.Nonempty := ⟨_, witness 2 le_rfl⟩
  have hL : IsSublattice S := by
    constructor
    · intro s hs t ht
      change s false + 2 ≤ s true at hs
      change t false + 2 ≤ t true at ht
      change max (s false) (t false) + 2 ≤ max (s true) (t true)
      omega
    · intro s hs t ht
      change s false + 2 ≤ s true at hs
      change t false + 2 ≤ t true at ht
      change min (s false) (t false) + 2 ≤ min (s true) (t true)
      omega
  have hshift : ∀ s ∈ S, ∀ c : ℤ, (fun v => s v + c) ∈ S := by
    intro s hs c
    change s false + 2 ≤ s true at hs
    change s false + c + 2 ≤ s true + c
    omega
  obtain ⟨D, hD, _, _⟩ := exists_isLUB_scheduleDifferences hS
  refine ⟨D, ?_, ?_, fun _ =>
    mem_iff_isFeasiblePotential_of_isLUB_scheduleDifferences hS hL hshift hD⟩
  · refine le_antisymm ((hD true false).2 ?_) ((hD true false).1 ⟨_, witness 2 le_rfl, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    change s false + 2 ≤ s true at hs
    exact WithTop.coe_le_coe.mpr (by omega)
  · apply (hD false true).unique
    refine WithTop.isLUB_top_iff.mpr (.inr (not_bddAbove_iff.mpr fun b => ?_))
    refine ⟨max 2 (b + 1), ⟨_, witness (max 2 (b + 1)) (le_max_left ..), ?_⟩, ?_⟩
    · simp
    · omega

/-!
Three time-points with `t 1 ≤ t 0 + 5` and `t 0 ≤ t 1 - 3`, the third unconstrained. Closing leaves
`2` on two diagonal entries and `⊤` on the last. -/

private def three : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, 5, ⊤], ![((-3 : ℤ) : WithTop ℤ), ⊤, ⊤], ![⊤, ⊤, ⊤]]

private def threeClosed : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![2, 5, ⊤], ![((-3 : ℤ) : WithTop ℤ), 2, ⊤], ![⊤, ⊤, ⊤]]

private theorem close_three : close three [0, 1, 2] = .inr threeClosed :=
  Sum.getRight?_eq_some_iff.mp (by decide)

/-! With no time placed yet, decomposability gives a schedule. -/

private example : ∃ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s :=
  (exists_isFeasiblePotential_eqOn_of_close_eq_inr (by decide) close_three (S := ∅) (t := 0)
    (by simp)).imp fun _ h => h.1

/-! An entry `⊤`: the third time-point can be as late as we like. -/

private example (b : ℤ) :
    ∃ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s ∧ s 0 + b ≤ s 2 :=
  exists_isFeasiblePotential_add_le_of_close_eq_inr (by decide) close_three (by decide) le_top

/-! On the diagonal, `d = 1` meets both bounds but is not a difference `s 0 - s 0`. -/

private example : ((1 : ℤ) : WithTop ℤ) ≤ threeClosed 0 0 ∧ ((-1 : ℤ) : WithTop ℤ) ≤ threeClosed 0 0
    ∧ ¬ ∃ s : Fin 3 → ℤ, s 0 = 0 ∧ s 0 = 0 + 1 :=
  ⟨by decide, by decide, by rintro ⟨s, h, h'⟩; omega⟩

/-! On the diagonal, the closed entry `2` is above the entry `0`, which every schedule meets. -/

private example : ∃ M, (∀ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s →
    (distanceGraph M).IsFeasiblePotential (fun _ => True) s) ∧ ¬ threeClosed 0 0 ≤ M 0 0 := by
  refine ⟨fun i j => if i = j then 0 else ⊤, fun s _ => ?_, by decide⟩
  rw [isFeasiblePotential_distanceGraph_iff]
  intro i j
  by_cases hij : i = j <;> simp [hij]

/-! In the trivial group, `⊤` is closed but not below the entry `0`, which every schedule meets. -/

private example [Subsingleton G] : ∃ D M : Fin 2 → Fin 2 → WithTop G,
    close D [0, 1] = .inr D ∧ (∀ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s) ∧ ¬ D 0 1 ≤ M 0 1 := by
  refine ⟨fun _ _ => ⊤, fun _ _ => 0, ?_, fun s _ => ?_, ?_⟩
  · simp [close, closeWith, funext_iff, relax]
  · exact fun _ _ => (Subsingleton.elim _ _).le
  · simp

/-! Without the middle time-point `1` among the pivots, `t 0 = 0` and `t 2 = 5` meet every entry
between them but do not extend, because the path through `1` has weight `2`. -/

private example : ∃ D : Fin 3 → Fin 3 → WithTop ℤ, ∃ t : Fin 3 → ℤ,
    close D [0, 2] = .inr D ∧ (∀ i ∈ ({0, 2} : Set (Fin 3)), ∀ j ∈ ({0, 2} : Set (Fin 3)),
      (t j : WithTop ℤ) ≤ t i + D i j) ∧
    ¬ ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t {0, 2} := by
  refine ⟨![![⊤, 1, ⊤], ![⊤, ⊤, 1], ![⊤, ⊤, ⊤]], ![0, 0, 5],
    Sum.getRight?_eq_some_iff.mp (by decide), ?_, ?_⟩
  · rintro i (rfl | rfl) j (rfl | rfl) <;> simp
  · rintro ⟨s, hs, hst⟩
    rw [isFeasiblePotential_distanceGraph_iff] at hs
    have h01 : (s 1 : WithTop ℤ) ≤ s 0 + ((1 : ℤ) : WithTop ℤ) := hs 0 1
    have h12 : (s 2 : WithTop ℤ) ≤ s 1 + ((1 : ℤ) : WithTop ℤ) := hs 1 2
    have h0 : s 0 = 0 := hst (by simp)
    have h2 : s 2 = 5 := hst (by simp)
    norm_cast at h01 h12
    omega

end Cslib.Algorithms.TemporalNetworks
