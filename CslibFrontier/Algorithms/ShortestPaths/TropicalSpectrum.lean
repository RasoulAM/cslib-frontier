/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Tropical eigenvectors and minimum cycle means

We use the sparse graph presentation of [MaclaganSturmfels2014], §5.1. Missing entries
have cost infinity. Parallel arcs contribute separate candidates to the same row minimum.

* `exists_unique_tropicalEigenvalue` identifies the eigenvalue with the minimum cycle mean.
* `IsMinCycleMean.isGreatest_potential` gives the maximum feasible shift of the arc costs.
* `IsMinCycleMean.exists_criticalColumns` describes all eigenvectors by shortest walks.
* `isTropicalEigenvector_distanceGraph_iff` translates the row conditions to matrix multiplication.

We require a nonempty return walk at every vertex. This excludes the isolated singleton,
whose only matrix entry is infinite and which has no finite eigenvalue.
-/

public section

namespace Cslib.Algorithms.ShortestPaths.ArcGraph

variable {V E K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : ArcGraph V E K} {μ : K} {x : V → K}

/-- Subtract the candidate eigenvalue from each finite entry. -/
@[expose] def normalizeCosts (G : ArcGraph V E K) (μ : K) : ArcGraph V E K :=
  { G with weight := fun e => G.weight e - μ }

/-- The mean weight per arc of a cycle. Used only on nonempty walks. -/
@[expose] def cycleMean (G : ArcGraph V E K) (l : List E) : K :=
  G.walkWeight l / l.length

/-- The row minimum of cost plus destination label equals the source label plus `μ`.
The second conjunct requires attainment, including at a singleton vertex. -/
@[expose] def IsTropicalEigenvector (G : ArcGraph V E K) (μ : K) (x : V → K) : Prop :=
  (∀ e, μ + x (G.src e) ≤ G.weight e + x (G.dst e)) ∧
  ∀ i, ∃ e, G.src e = i ∧ μ + x i = G.weight e + x (G.dst e)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem walk_reweight {w : E → K} {p : E → Prop} {i j : V} {l : List E} :
    ({ G with weight := w } : ArcGraph V E K).IsWalk p i j l ↔ G.IsWalk p i j l := by
  simpa only [List.map_id, id_eq] using G.isWalk_map_iff ({ G with weight := w } : ArcGraph V E K)
    id (fun _ => rfl) (fun _ => rfl) (p := p) (u := i) (v := j) (es := l)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cycle_reweight {w : E → K} {p : E → Prop} {l : List E} :
    ({ G with weight := w } : ArcGraph V E K).IsSimpleCycle p l ↔ G.IsSimpleCycle p l := by
  cases l with
  | nil => rfl
  | cons e l => exact and_congr (walk_reweight (G := G)) Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem walkWeight_normalizeCosts (G : ArcGraph V E K) (μ : K) (l : List E) :
    (G.normalizeCosts μ).walkWeight l = G.walkWeight l - μ * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [walkWeight_cons, ih, walkWeight_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change G.weight e - μ + _ = _
    rw [mul_add, mul_one]
    abel

private theorem le_mean_iff {l : List E} (hl : l ≠ []) :
    μ ≤ G.cycleMean l ↔ 0 ≤ (G.normalizeCosts μ).walkWeight l := by
  have hp : (0 : K) < l.length := by exact_mod_cast List.length_pos_iff.mpr hl
  rw [cycleMean, le_div_iff₀ hp, walkWeight_normalizeCosts, sub_nonneg]

private theorem feasible_neg :
    (G.normalizeCosts μ).IsFeasiblePotential (fun _ => True) (-x) ↔
      ∀ e, μ + x (G.src e) ≤ G.weight e + x (G.dst e) := by
  simp only [IsFeasiblePotential, normalizeCosts, Pi.neg_apply, forall_const]
  exact forall_congr' fun e => by constructor <;> intro h <;> linarith

section Finite

variable [Finite V] [Finite E]

private theorem feasible_iff (G : ArcGraph V E K) (p : E → Prop) :
    (∃ y, G.IsFeasiblePotential p y) ↔
      ¬ ∃ l, G.IsSimpleCycle p l ∧ G.walkWeight l < 0 := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  exact exists_isFeasiblePotential_iff_not_exists_negSimpleCycle
    (vs := Finset.univ.toList) (arcs := (Finset.univ.filter p).toList)
    (by simp) (by simp) (by simp)

/-- Feasibility of the inequalities in (5.1.3) is equivalent to a lower bound on all
simple cycle means. This direction of potential duality needs no connectivity. -/
theorem exists_tropicalPotential_iff :
    (∃ x : V → K, ∀ e, μ + x (G.src e) ≤ G.weight e + x (G.dst e)) ↔
      ∀ l, G.IsSimpleCycle (fun _ => True) l → μ ≤ G.cycleMean l := by
  constructor
  · rintro ⟨x, hx⟩ l hl
    apply (le_mean_iff hl.ne_nil).mpr
    obtain _ | ⟨e, l⟩ := l
    · exact hl.elim
    exact (feasible_neg.mpr hx).walkWeight_nonneg ((walk_reweight (G := G)).mpr hl.1)
  · intro h
    have hex : ∃ y, (G.normalizeCosts μ).IsFeasiblePotential (fun _ => True) y := by
      apply (feasible_iff _ _).mpr
      rintro ⟨l, hl, hlt⟩
      have hc := (cycle_reweight (G := G)).mp hl
      exact hlt.not_ge ((le_mean_iff hc.ne_nil).mp (h l hc))
    obtain ⟨y, hy⟩ := hex
    exact ⟨-y, feasible_neg.mp (by rwa [neg_neg])⟩

-- A finite set closed under a choice of outgoing arcs contains a simple cycle.
-- Otherwise a feasible potential for constant cost -1 would decrease below its minimum.
private theorem cycle_in_set (G : ArcGraph V E K) (p : E → Prop) (S : Set V)
    (hs : S.Nonempty) (hout : ∀ i ∈ S, ∃ e, G.src e = i ∧ p e ∧ G.dst e ∈ S) :
    ∃ e l, G.src e ∈ S ∧ G.IsSimpleCycle p (e :: l) := by
  let H : ArcGraph V E K := { G with weight := fun _ => -1 }
  let q := fun e => p e ∧ G.src e ∈ S
  have hn : ¬ ∃ y, H.IsFeasiblePotential q y := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi, hmin⟩ := Set.exists_min_image S y (Set.toFinite _) hs
    obtain ⟨e, he, hp, hd⟩ := hout i hi
    have h : y (G.dst e) ≤ y (G.src e) + -1 := hy e ⟨hp, he.symm ▸ hi⟩
    rw [he] at h
    linarith [hmin _ hd]
  obtain ⟨l, hl, _⟩ := not_not.mp ((feasible_iff H q).not.mp hn)
  have hc := (cycle_reweight (G := G)).mp hl
  cases l with
  | nil => exact hc.elim
  | cons e l =>
    exact ⟨e, l, (hc.1.mem e List.mem_cons_self).2,
      hc.1.mono fun a ha => (hc.1.mem a ha).1, hc.2⟩

/-- Strong connectivity with a positive-length return walk even at a singleton vertex. -/
@[expose] def HasPositiveWalks (G : ArcGraph V E K) : Prop :=
  ∀ i j, ∃ l, l ≠ [] ∧ G.IsWalk (fun _ => True) i j l

/-- Minimum simple cycle mean, with attainment. -/
@[expose] def IsMinCycleMean (G : ArcGraph V E K) (μ : K) : Prop :=
  IsLeast (G.cycleMean '' {l | G.IsSimpleCycle (fun _ => True) l}) μ

theorem exists_minCycleMean [Nonempty V] (h : G.HasPositiveWalks) :
    ∃ μ, G.IsMinCycleMean μ := by
  let := Fintype.ofFinite E
  have hf : {l | G.IsSimpleCycle (fun _ => True) l}.Finite :=
    (List.finite_length_le E (Fintype.card E)).subset fun l hl =>
      (show G.IsSimpleCycle _ l from hl).nodup.length_le_card
  obtain ⟨e, l, _, hc⟩ := cycle_in_set G (fun _ => True) Set.univ Set.univ_nonempty (by
    intro i _
    obtain ⟨_ | ⟨e, l⟩, hn, hw⟩ := h i i
    · exact (hn rfl).elim
    exact ⟨e, hw.1, trivial, Set.mem_univ _⟩)
  obtain ⟨c, hc, hm⟩ := Set.exists_min_image _ G.cycleMean hf ⟨e :: l, hc⟩
  refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hm d hd

/-- Proposition 5.1.2. The minimum cycle mean is the attained maximum of the potential LP. -/
theorem IsMinCycleMean.isGreatest_potential (hm : G.IsMinCycleMean μ) :
    IsGreatest {r | ∃ x : V → K, ∀ e, r + x (G.src e) ≤ G.weight e + x (G.dst e)} μ := by
  refine ⟨exists_tropicalPotential_iff.mpr fun l hl => hm.2 ⟨l, hl, rfl⟩, ?_⟩
  intro r hr
  obtain ⟨l, hl, he⟩ := hm.1
  exact he ▸ exists_tropicalPotential_iff.mp hr l hl

/-- Allowing repeated vertices in a directed cycle, as in §5.1, gives the same minimum. -/
theorem IsMinCycleMean.isLeast_closedWalk (hm : G.IsMinCycleMean μ) :
    IsLeast (G.cycleMean '' {l | l ≠ [] ∧ ∃ i, G.IsWalk (fun _ => True) i i l}) μ := by
  constructor
  · obtain ⟨l, hl, he⟩ := hm.1
    change G.IsSimpleCycle _ l at hl
    refine ⟨l, ⟨hl.ne_nil, ?_⟩, he⟩
    cases l with
    | nil => exact hl.elim
    | cons e l => exact ⟨G.src e, hl.1⟩
  · rintro _ ⟨l, ⟨hn, i, hw⟩, rfl⟩
    obtain ⟨x, hx⟩ := hm.isGreatest_potential.1
    exact (le_mean_iff hn).mpr
      ((feasible_neg.mpr hx).walkWeight_nonneg ((walk_reweight (G := G)).mpr hw))

/-- Kleene plus: each entry is attained by a nonempty walk of at most `|V|` arcs and is
a lower bound on all nonempty walks between its endpoints. -/
@[expose] def IsKleenePlus (G : ArcGraph V E K) (d : V → V → K) : Prop :=
  ∀ i j, (∃ l, l ≠ [] ∧ G.IsWalk (fun _ => True) i j l ∧ l.length ≤ Nat.card V ∧
    G.walkWeight l = d i j) ∧
    ∀ l, l ≠ [] → G.IsWalk (fun _ => True) i j l → d i j ≤ G.walkWeight l

omit [Finite E] in
private theorem shorten_pos {i j : V} {l : List E}
    (h0 : ∀ v a, G.IsWalk (fun _ => True) v v a → 0 ≤ G.walkWeight a)
    (hn : l ≠ []) (hw : G.IsWalk (fun _ => True) i j l) :
    ∃ a, a ≠ [] ∧ G.IsWalk (fun _ => True) i j a ∧ a.length ≤ Nat.card V ∧
      G.walkWeight a ≤ G.walkWeight l := by
  let := Fintype.ofFinite V
  cases l with
  | nil => contradiction
  | cons e l =>
    obtain ⟨a, _, ha, hle, hlen⟩ := hw.2.2.exists_sublist_length_lt_card h0
    refine ⟨e :: a, List.cons_ne_nil _ _, ⟨hw.1, trivial, ha⟩, ?_, ?_⟩
    · rwa [List.length_cons, Nat.card_eq_fintype_card]
    · rw [walkWeight_cons, walkWeight_cons]
      exact add_le_add_right hle _

/-- The normalized Kleene plus exists at the minimum cycle mean. -/
theorem IsMinCycleMean.exists_kleenePlus (hm : G.IsMinCycleMean μ) (h : G.HasPositiveWalks) :
    ∃ d, (G.normalizeCosts μ).IsKleenePlus d := by
  classical
  let B := G.normalizeCosts μ
  obtain ⟨x, hx⟩ := hm.isGreatest_potential.1
  have h0 : ∀ v a, B.IsWalk (fun _ => True) v v a → 0 ≤ B.walkWeight a :=
    fun _ _ ha => (feasible_neg.mpr hx).walkWeight_nonneg ha
  have aux (i j : V) : ∃ a, a ≠ [] ∧ B.IsWalk (fun _ => True) i j a ∧
      a.length ≤ Nat.card V ∧
      ∀ l, l ≠ [] → B.IsWalk (fun _ => True) i j l → B.walkWeight a ≤ B.walkWeight l := by
    let S := {a | a ≠ [] ∧ B.IsWalk (fun _ => True) i j a ∧ a.length ≤ Nat.card V}
    have hf : S.Finite := (List.finite_length_le E _).subset fun a ha => ha.2.2
    obtain ⟨l, hn, hw⟩ := h i j
    obtain ⟨a, ha, hw', hl, _⟩ := shorten_pos h0 hn ((walk_reweight (G := G)).mpr hw)
    obtain ⟨b, hb, hmin⟩ := Set.exists_min_image S B.walkWeight hf ⟨a, ha, hw', hl⟩
    refine ⟨b, hb.1, hb.2.1, hb.2.2, fun t ht hw => ?_⟩
    obtain ⟨c, hc, hwc, hlc, hle⟩ := shorten_pos h0 ht hw
    exact (hmin c ⟨hc, hwc, hlc⟩).trans hle
  choose a ha hw hl hm using aux
  exact ⟨fun i j => B.walkWeight (a i j), fun i j =>
    ⟨⟨a i j, ha i j, hw i j, hl i j, rfl⟩, hm i j⟩⟩

end Finite

variable {d : V → V → K}

theorem isTropicalEigenvector_normalizeCosts_iff :
    (G.normalizeCosts μ).IsTropicalEigenvector 0 x ↔ G.IsTropicalEigenvector μ x := by
  simp only [IsTropicalEigenvector, normalizeCosts, zero_add, sub_add_eq_add_sub,
    le_sub_iff_add_le, eq_sub_iff_add_eq, add_comm μ]

/-- A zero diagonal entry lets the corresponding column solve the Bellman equation even
at the destination, where the tail of a minimizing walk can be empty. -/
theorem IsKleenePlus.isTropicalEigenvector_column (hd : G.IsKleenePlus d)
    {j : V} (hj : d j j = 0) : G.IsTropicalEigenvector 0 (fun i => d i j) := by
  have hle (e : E) : d (G.src e) j ≤ G.weight e + d (G.dst e) j := by
    obtain ⟨l, _, hw, _, he⟩ := (hd (G.dst e) j).1
    rw [← he, ← walkWeight_cons]
    exact (hd _ _).2 _ (List.cons_ne_nil _ _) ⟨rfl, trivial, hw⟩
  refine ⟨fun e => (zero_add _).le.trans (hle e), fun i => ?_⟩
  obtain ⟨_ | ⟨e, l⟩, hn, hw, _, he⟩ := (hd i j).1
  · exact (hn rfl).elim
  obtain ⟨rfl, _, ht⟩ := hw
  refine ⟨e, rfl, ?_⟩
  rw [zero_add]
  refine le_antisymm (hle e) ?_
  change G.weight e + d (G.dst e) j ≤ d (G.src e) j
  rw [← he, walkWeight_cons]
  apply add_le_add_right
  by_cases h : l = []
  · subst l
    change G.dst e = j at ht
    rw [ht, hj, walkWeight_nil]
  exact (hd _ _).2 l h ht

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem tight_walk {i j : V} {l : List E}
    (hw : G.IsWalk (fun e => x (G.src e) = G.weight e + x (G.dst e)) i j l) :
    x i = G.walkWeight l + x j := by
  induction l generalizing i with
  | nil => rw [show i = j from hw, walkWeight_nil, zero_add]
  | cons e l ih =>
    obtain ⟨rfl, he, ht⟩ := hw
    rw [he, ih ht, walkWeight_cons, add_assoc]

private theorem eigen_bound (hd : G.IsKleenePlus d) (hx : G.IsTropicalEigenvector 0 x)
    (u v : V) : x u ≤ d u v + x v := by
  obtain ⟨b, _, hb, _, he⟩ := (hd u v).1
  have hf : G.IsFeasiblePotential (fun _ => True) (-x) := by
    intro f _
    simp only [Pi.neg_apply]
    linarith [hx.1 f]
  have hh := hf.le_add_walkWeight hb
  simp only [Pi.neg_apply, he] at hh
  linarith

/-- Every row reaches a critical vertex by tight arcs. The corresponding column
attains the row minimum with coefficient `x j`. -/
private theorem reaches_critical [Finite V] [Finite E] (hd : G.IsKleenePlus d)
    (hx : G.IsTropicalEigenvector 0 x) (i : V) :
    ∃ j, d j j = 0 ∧ x i = d i j + x j := by
  let p := fun e => x (G.src e) = G.weight e + x (G.dst e)
  let S := {j | ∃ l, G.IsWalk p i j l}
  have hout : ∀ j ∈ S, ∃ e, G.src e = j ∧ p e ∧ G.dst e ∈ S := by
    rintro j ⟨a, ha⟩
    obtain ⟨e, rfl, he⟩ := hx.2 j
    have hp : p e := (zero_add _).symm.trans he
    exact ⟨e, rfl, hp, a ++ [e], ha.append ⟨rfl, hp, rfl⟩⟩
  obtain ⟨e, l, ⟨a, ha⟩, hc⟩ := cycle_in_set G p S ⟨i, [], rfl⟩ hout
  have hz : G.walkWeight (e :: l) = 0 := by linarith [tight_walk hc.1]
  have hdiag : d (G.src e) (G.src e) = 0 := by
    have hu := (hd _ _).2 _ (List.cons_ne_nil e l) (hc.1.mono fun _ _ => trivial)
    linarith [eigen_bound hd hx (G.src e) (G.src e)]
  refine ⟨G.src e, hdiag, le_antisymm (eigen_bound hd hx _ _) ?_⟩
  have hu := (hd _ _).2 _ (List.append_ne_nil_of_right_ne_nil a (List.cons_ne_nil e l))
    ((ha.append hc.1).mono fun _ _ => trivial)
  rw [walkWeight_append, hz, add_zero] at hu
  exact (add_le_add_left hu _).trans_eq (tight_walk ha).symm

/-- Theorem 5.1.3. The image of the critical columns consists exactly of the eigenvectors.
The minimum ranges over the columns with zero diagonal, with arbitrary finite coefficients. -/
theorem IsKleenePlus.isTropicalEigenvector_iff [Finite V] [Finite E] (hd : G.IsKleenePlus d) :
    G.IsTropicalEigenvector 0 x ↔
      ∃ y : V → K, ∀ i, IsLeast ((fun j => d i j + y j) '' {j | d j j = 0}) (x i) := by
  constructor
  · intro hx
    refine ⟨x, fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨j, hj, he⟩ := reaches_critical hd hx i
      exact ⟨j, hj, he.symm⟩
    · rintro _ ⟨j, _, rfl⟩
      exact eigen_bound hd hx i j
  · rintro ⟨y, hy⟩
    have hle (e : E) : 0 + x (G.src e) ≤ G.weight e + x (G.dst e) := by
      obtain ⟨j, hj, he⟩ := (hy (G.dst e)).1
      have hu := (hy (G.src e)).2 ⟨j, hj, rfl⟩
      linarith [(hd.isTropicalEigenvector_column hj).1 e]
    refine ⟨hle, fun i => ?_⟩
    obtain ⟨j, hj, he⟩ := (hy i).1
    obtain ⟨e, rfl, ht⟩ := (hd.isTropicalEigenvector_column hj).2 i
    refine ⟨e, rfl, le_antisymm (hle e) ?_⟩
    linarith [(hy (G.dst e)).2 ⟨j, hj, rfl⟩]

/-- At the minimum cycle mean a minimizing cycle supplies a critical column. -/
theorem IsMinCycleMean.exists_isTropicalEigenvector [Finite V] [Finite E]
    (hm : G.IsMinCycleMean μ) (h : G.HasPositiveWalks) :
    ∃ x, G.IsTropicalEigenvector μ x := by
  obtain ⟨d, hd⟩ := hm.exists_kleenePlus h
  obtain ⟨l, hl, he⟩ := hm.1
  change G.IsSimpleCycle _ l at hl
  have hz : (G.normalizeCosts μ).walkWeight l = 0 := by
    have hp : (0 : K) < l.length := by exact_mod_cast List.length_pos_iff.mpr hl.ne_nil
    rw [walkWeight_normalizeCosts, sub_eq_zero]
    exact (div_eq_iff hp.ne').mp he
  cases l with
  | nil => exact hl.elim
  | cons e l =>
    have hu := (hd (G.src e) (G.src e)).2 (e :: l) (List.cons_ne_nil _ _)
      ((walk_reweight (G := G)).mpr hl.1)
    obtain ⟨a, _, ha, _, heq⟩ := (hd (G.src e) (G.src e)).1
    obtain ⟨y, hy⟩ := hm.isGreatest_potential.1
    have hn := (feasible_neg.mpr hy).walkWeight_nonneg ha
    have hc : d (G.src e) (G.src e) = 0 := le_antisymm (hu.trans_eq hz) (heq ▸ hn)
    exact ⟨_, isTropicalEigenvector_normalizeCosts_iff.mp (hd.isTropicalEigenvector_column hc)⟩

/-- Comparison at a vertex minimizing the difference of the two labels. -/
theorem IsTropicalEigenvector.isGreatest_potential [Finite V] [Nonempty V]
    (hx : G.IsTropicalEigenvector μ x) :
    IsGreatest {r | ∃ y : V → K, ∀ e, r + y (G.src e) ≤ G.weight e + y (G.dst e)} μ := by
  refine ⟨⟨x, hx.1⟩, ?_⟩
  rintro r ⟨y, hy⟩
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ (fun i => x i - y i)
    Set.finite_univ Set.univ_nonempty
  obtain ⟨e, rfl, he⟩ := hx.2 i
  linarith [hi (G.dst e) (Set.mem_univ _), hy e]

/-- Theorem 5.1.1. A strongly connected finite graph with a positive-length return walk
has exactly one tropical eigenvalue, the minimum mean of its directed cycles. -/
theorem exists_unique_tropicalEigenvalue [Finite V] [Finite E] [Nonempty V]
    (h : G.HasPositiveWalks) :
    ∃ μ, G.IsMinCycleMean μ ∧ ∀ r, (∃ x, G.IsTropicalEigenvector r x) ↔ r = μ := by
  obtain ⟨μ, hm⟩ := exists_minCycleMean h
  refine ⟨μ, hm, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact hx.isGreatest_potential.unique hm.isGreatest_potential
  · rintro rfl
    exact hm.exists_isTropicalEigenvector h

/-- Theorem 5.1.3 for the original weights. The normalized positive closure exists,
and its critical columns generate all finite eigenvectors. -/
theorem IsMinCycleMean.exists_criticalColumns [Finite V] [Finite E]
    (hm : G.IsMinCycleMean μ) (h : G.HasPositiveWalks) :
    ∃ d, (G.normalizeCosts μ).IsKleenePlus d ∧ ∀ x, G.IsTropicalEigenvector μ x ↔
      ∃ y : V → K, ∀ i, IsLeast ((fun j => d i j + y j) '' {j | d j j = 0}) (x i) := by
  obtain ⟨d, hd⟩ := hm.exists_kleenePlus h
  exact ⟨d, hd, fun _ => isTropicalEigenvector_normalizeCosts_iff.symm.trans
    hd.isTropicalEigenvector_iff⟩

-- Parallel arcs from false to true cost 1 and 3. The return costs 5, so the mean
-- is 3. The unequal labels distinguish this matrix from its transpose.
private example :
    let G : ArcGraph Bool (Option Bool) K :=
      ⟨Option.isNone, Option.isSome, fun e => match e with
        | none => 5
        | some false => 1
        | some true => 3⟩
    G.HasPositiveWalks ∧ G.IsTropicalEigenvector 3 (fun i => if i then 2 else 0) := by
  intro G
  constructor
  · intro i j
    cases i <;> cases j
    · exact ⟨[some false, none], by simp, rfl, trivial, rfl, trivial, rfl⟩
    · exact ⟨[some false], by simp, rfl, trivial, rfl⟩
    · exact ⟨[none], by simp, rfl, trivial, rfl⟩
    · exact ⟨[none, some false], by simp, rfl, trivial, rfl, trivial, rfl⟩
  · constructor
    · rintro (_ | (_ | _)) <;> norm_num [G]
    · rintro (_ | _)
      · exact ⟨some false, rfl, by norm_num [G]⟩
      · exact ⟨none, rfl, by norm_num [G]⟩

end Cslib.Algorithms.ShortestPaths.ArcGraph

namespace Cslib.Algorithms.ShortestPaths

open MinTropical

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Passing to the finite entries of a matrix preserves the min-plus eigenvector equation
(5.1.1). Both the vector and the eigenvalue have finite coordinates. -/
theorem isTropicalEigenvector_distanceGraph_iff [Fintype V] (D : V → V → WithTop K)
    (μ : K) (x : V → K) :
    (distanceGraph D).IsTropicalEigenvector μ x ↔
      (Matrix.of fun i j => trop (D i j)).mulVec (fun i => trop (x i : WithTop K)) =
        fun i => trop (μ : WithTop K) * trop (x i : WithTop K) := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, Matrix.of_apply, ← untrop_inj_iff,
    Finset.untrop_sum', untrop_mul, untrop_trop]
  constructor
  · intro h i
    obtain ⟨⟨⟨u, j⟩, hj⟩, rfl, he⟩ := h.2 i
    apply le_antisymm
    · refine (Finset.inf_le (Finset.mem_univ j)).trans ?_
      change D u j + _ ≤ _
      rw [← WithTop.coe_add, he, WithTop.coe_add, coe_distanceGraph_weight]
      exact le_rfl
    · apply Finset.le_inf
      intro k _
      change (μ : WithTop K) + x u ≤ D u k + (x k : WithTop K)
      cases hk : D u k with
      | top => simp
      | coe w =>
        have hu := h.1 ⟨(u, k), by simp [hk]⟩
        simp only [distanceGraph, hk, WithTop.untop_coe] at hu
        exact_mod_cast hu
  · intro h
    constructor
    · rintro ⟨⟨i, j⟩, hj⟩
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hj
      have hu := (h i).symm.le.trans (Finset.inf_le (Finset.mem_univ j))
      change (μ : WithTop K) + x i ≤ D i j + (x j : WithTop K) at hu
      simp only [distanceGraph, ← hw, WithTop.untop_coe] at hu ⊢
      exact_mod_cast hu
    · intro i
      let : Nonempty V := ⟨i⟩
      obtain ⟨j, _, he⟩ := Finset.exists_mem_eq_inf _ Finset.univ_nonempty
        (fun j => D i j + (x j : WithTop K))
      have hj := (h i).symm.trans he
      cases hw : D i j with
      | top => simp [hw, ← WithTop.coe_add] at hj
      | coe w =>
        refine ⟨⟨(i, j), by simp [hw]⟩, rfl, ?_⟩
        simp only [distanceGraph, hw, WithTop.untop_coe] at hj ⊢
        exact_mod_cast hj

-- An isolated singleton has no finite row minimum. A loop of cost a has eigenvalue a.
private example (μ : K) (x : Unit → K) :
    ¬ (distanceGraph (fun _ _ : Unit => (⊤ : WithTop K))).IsTropicalEigenvector μ x := by
  intro hx
  obtain ⟨e, _⟩ := hx.2 ()
  exact e.property rfl

private example (a : K) :
    (distanceGraph (fun _ _ : Unit => (a : WithTop K))).IsTropicalEigenvector a (fun _ => 0) := by
  refine ⟨fun e => ?_, fun i => ⟨⟨(i, i), WithTop.coe_ne_top⟩, rfl, ?_⟩⟩ <;>
    simp [distanceGraph]

end Cslib.Algorithms.ShortestPaths
