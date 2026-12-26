/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.LessGreedyDecoupling
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.SymmOffDiag
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# How rigid a simple temporal network is

In a consistent simple temporal network with distances `d`, the time between `i` and `j` can take
any value from `- d j i` to `d i j`. The length `d i j + d j i` of this interval is the
*flexibility* of the pair, and `1 / (1 + d i j + d j i)` is its *rigidity*. The rigidity of the
network is the root mean square over all pairs. [Hunsberger2002] uses it to compare the results of
the decoupling algorithm, and to choose the edge for the next pass.

* **Both numbers lie in `[0, 1]`.** A pair has rigidity `1` exactly when the time between its
  time-points is fixed, and `0` exactly when it is not bounded on both sides. The network has
  rigidity `1` exactly when this time is fixed for all pairs, and `0` exactly when it is not bounded
  on both sides for any pair. The first needs at least two time-points.
* **Tighter networks are at least as rigid** (`rmsRigidity_le_of_le`). So no pass of the decoupling
  algorithm lowers the rigidity (`SplitStep.rmsRigidity_le`).
* **The rule for choosing an edge** takes, from a set of candidates, one whose pass changes the
  rigidity least. It always finds one (`exists_isLeastRigidStep`). Its pass is an ordinary pass, so
  if a run with this rule ends in a network that is split between the agents, this is a decoupling.
  The rule does not bound the number of passes: it may choose one that changes nothing. The bounds
  in `LessGreedyDecoupling.lean` need new entries that follow one of the strategies there.

## Relation to the source

* Where no path joins two time-points, their distance is `∞`. This is Definition 3 of the source;
  Definition 4.14 of the thesis has `-∞`, which does not fit its own formula.
* The source sums over the pairs `i < j` of numbered time-points. `rmsRigidity_eq` gives this form.
  With `N + 1` time-points, the reference time-point included, there are `N (N + 1) / 2` pairs.
* The source states the values `1` and `0` in one direction: rigidity is `1` in rigid networks, and
  `0` in networks without constraints. Monotonicity is not in the source.
* The source draws the candidates at random: a set of 2, 4 or 8 edges, or one edge, for which the
  rule has nothing to choose. Here the set is any nonempty finite set of edges between different
  agents, and no probabilities appear. The source's candidates are also tight and have a shortfall,
  which is not needed. It also draws at random how a reduction is divided between two entries. Here
  `a` and `b` are the new entries for each candidate, and may be any that the pass allows.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.flexibility`, `Cslib.Algorithms.TemporalNetworks.rigidity`,
  `Cslib.Algorithms.TemporalNetworks.rmsRigidity`: the measures.
* `Cslib.Algorithms.TemporalNetworks.IsLeastRigidStep`: a pass chosen by the rule.

## References

* [Hunsberger, *Algorithms for a temporal decoupling problem in multi-agent
  planning*][Hunsberger2002]: Definition 6 and Figure 4.
* [Hunsberger, *Group decision making and temporal reasoning*][Hunsberger2002Thesis]: Definitions
  4.37 and 4.38.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths
open scoped BigOperators

variable {V ι : Type*} {D E : V → V → WithTop ℝ} {i j : V}

/-! ### Pairs of time-points -/

/-- The flexibility of two time-points: the length of the interval of possible times between
them. -/
@[expose] def flexibility (D : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := D i j + D j i

/-- The rigidity of two time-points, `1 / (1 + flexibility)`, which is `0` for infinite
flexibility. -/
@[expose] noncomputable def rigidity (D : V → V → WithTop ℝ) (i j : V) : ℝ :=
  WithTop.recTopCoe 0 (fun f : ℝ => 1 / (1 + f)) (flexibility D i j)

theorem flexibility_comm (D : V → V → WithTop ℝ) (i j : V) :
    flexibility D i j = flexibility D j i :=
  add_comm _ _

theorem rigidity_comm (D : V → V → WithTop ℝ) (i j : V) : rigidity D i j = rigidity D j i := by
  rw [rigidity, flexibility_comm, rigidity]

theorem rigidity_of_eq_top (h : flexibility D i j = ⊤) : rigidity D i j = 0 := by
  rw [rigidity, h, WithTop.recTopCoe_top]

theorem rigidity_of_eq_coe {f : ℝ} (h : flexibility D i j = f) : rigidity D i j = 1 / (1 + f) := by
  rw [rigidity, h, WithTop.recTopCoe_coe]

/-- Entries that satisfy the triangle inequality have nonnegative flexibility. -/
theorem flexibility_nonneg (tri : ∀ i j k, D i j ≤ D i k + D k j) (i j : V) :
    0 ≤ flexibility D i j :=
  (zero_le_diag tri i).trans (tri i i j)

theorem rigidity_nonneg (h : 0 ≤ flexibility D i j) : 0 ≤ rigidity D i j := by
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).ge
  | coe f =>
    rw [hf] at h
    have : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf]
    positivity

theorem rigidity_le_one (h : 0 ≤ flexibility D i j) : rigidity D i j ≤ 1 := by
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).trans_le zero_le_one
  | coe f =>
    rw [hf] at h
    have : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf, div_le_one (by positivity)]
    linarith

/-- Two time-points have rigidity `1` exactly when they are rigidly connected: the time between them
is fixed. -/
theorem rigidity_eq_one_iff : rigidity D i j = 1 ↔ flexibility D i j = 0 := by
  cases hf : flexibility D i j with
  | top => simp [rigidity_of_eq_top hf]
  | coe f => simp [rigidity_of_eq_coe hf]

/-- Two time-points have rigidity `0` exactly when the time between them is not bounded on both
sides. -/
theorem rigidity_eq_zero_iff (h : 0 ≤ flexibility D i j) :
    rigidity D i j = 0 ↔ flexibility D i j = ⊤ := by
  cases hf : flexibility D i j with
  | top => simp [rigidity_of_eq_top hf]
  | coe f =>
    rw [hf] at h
    have h₀ : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf]
    simp only [WithTop.coe_ne_top, iff_false]
    positivity

/-- Lower entries give a higher rigidity. -/
theorem rigidity_le_of_le (h : 0 ≤ flexibility E i j) (hij : E i j ≤ D i j) (hji : E j i ≤ D j i) :
    rigidity D i j ≤ rigidity E i j := by
  have hle : flexibility E i j ≤ flexibility D i j := add_le_add hij hji
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).trans_le (rigidity_nonneg h)
  | coe f =>
    obtain ⟨e, he, hef⟩ := WithTop.le_coe_iff.mp (hf ▸ hle)
    rw [he] at h
    have h₀ : 0 ≤ e := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf, rigidity_of_eq_coe he]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### The whole network -/

section Rms

variable [Fintype V]

/-- The rigidity of a network with the distances `D`: the root mean square of the rigidity of its
pairs. It is `0` if there is only one time-point. -/
@[expose] noncomputable def rmsRigidity (D : V → V → WithTop ℝ) : ℝ :=
  √(𝔼 p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2)

/-- The rigidity as the source writes it, for `n` time-points in some order. -/
theorem rmsRigidity_eq {V : Type*} [Fintype V] [LinearOrder V] (D : V → V → WithTop ℝ) :
    rmsRigidity D = √(2 / (Fintype.card V * (Fintype.card V - 1)) *
      ∑ p : V × V with p.1 < p.2, rigidity D p.1 p.2 ^ 2) := by
  have h : ∑ p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2 =
      2 * ∑ p : V × V with p.1 < p.2, rigidity D p.1 p.2 ^ 2 := by
    have := Cslib.ForMathlib.Finset.sum_lt_symm_eq Finset.univ
      (fun i j => if i ≠ j then rigidity D i j ^ 2 else 0)
      fun i j => by simp only [rigidity_comm D i j, ne_comm]
    rw [Cslib.ForMathlib.Finset.sum_offDiag_eq_sum_ite_ne Finset.univ fun i j =>
      rigidity D i j ^ 2, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [ne_eq, not_true_eq_false, ite_false, Finset.sum_const_zero, sub_zero] at this
    rw [← this]
    congr! 5 with i _ j _ hij
    exact ite_eq_left hij.ne
  have hc : ((Finset.univ : Finset V).offDiag.card : ℝ) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [rmsRigidity, Finset.expect_eq_sum_div_card, h, hc]
  congr 1
  ring

theorem rmsRigidity_nonneg (D : V → V → WithTop ℝ) : 0 ≤ rmsRigidity D := Real.sqrt_nonneg _

private theorem sq_le_one (h : ∀ i j, i ≠ j → 0 ≤ flexibility D i j) {p : V × V}
    (hp : p ∈ (Finset.univ : Finset V).offDiag) : rigidity D p.1 p.2 ^ 2 ≤ 1 :=
  have h := h _ _ (Finset.mem_offDiag.mp hp).2.2
  pow_le_one₀ (rigidity_nonneg h) (rigidity_le_one h)

theorem rmsRigidity_le_one (h : ∀ i j, i ≠ j → 0 ≤ flexibility D i j) : rmsRigidity D ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  rcases (Finset.univ : Finset V).offDiag.eq_empty_or_nonempty with h₀ | h₀
  · simp [h₀]
  · exact Finset.expect_le h₀ fun _ => sq_le_one h

/-- A network has rigidity `1` exactly when all its time-points are rigidly connected. -/
theorem rmsRigidity_eq_one_iff [Nontrivial V] (h : ∀ i j, i ≠ j → 0 ≤ flexibility D i j) :
    rmsRigidity D = 1 ↔ ∀ i j, i ≠ j → flexibility D i j = 0 := by
  have hc : ((Finset.univ : Finset V).offDiag.card : ℝ) ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (a := (x, y)) (by simpa using hxy))
  rw [rmsRigidity, Real.sqrt_eq_one, Finset.expect_eq_sum_div_card, div_eq_one_iff_eq hc,
    Finset.cast_card, Finset.sum_eq_sum_iff_of_le fun _ => sq_le_one h]
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.forall]
  refine forall₃_congr fun i j hij => ?_
  rw [pow_eq_one_iff_of_nonneg (rigidity_nonneg (h i j hij)) two_ne_zero, rigidity_eq_one_iff]

/-- A network has rigidity `0` exactly when the time between any two time-points is not bounded on
both sides. -/
theorem rmsRigidity_eq_zero_iff (h : ∀ i j, i ≠ j → 0 ≤ flexibility D i j) :
    rmsRigidity D = 0 ↔ ∀ i j, i ≠ j → flexibility D i j = ⊤ := by
  rw [rmsRigidity, Real.sqrt_eq_zero (Finset.expect_nonneg fun _ _ => sq_nonneg _),
    Finset.expect_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.forall]
  refine forall₃_congr fun i j hij => ?_
  rw [pow_eq_zero_iff two_ne_zero, rigidity_eq_zero_iff (h i j hij)]

/-- **Tightening does not lower the rigidity.** -/
theorem rmsRigidity_le_of_le (hE : ∀ i j, i ≠ j → 0 ≤ flexibility E i j)
    (h : ∀ i j, i ≠ j → E i j ≤ D i j) : rmsRigidity D ≤ rmsRigidity E := by
  refine Real.sqrt_le_sqrt (Finset.expect_le_expect fun p hp => ?_)
  have hp := (Finset.mem_offDiag.mp hp).2.2
  have h₁ := h _ _ hp
  have h₂ := h _ _ hp.symm
  exact pow_le_pow_left₀ (rigidity_nonneg ((hE _ _ hp).trans (add_le_add h₁ h₂)))
    (rigidity_le_of_le (hE _ _ hp) h₁ h₂) 2

/-- A network without constraints between different time-points has rigidity `0`. -/
theorem rmsRigidity_of_eq_top (h : ∀ i j, i ≠ j → D i j = ⊤) : rmsRigidity D = 0 := by
  have h {i j} (hij : i ≠ j) : flexibility D i j = ⊤ := by rw [flexibility, h i j hij, top_add]
  exact (rmsRigidity_eq_zero_iff fun _ _ hij => (h hij).ge.trans' le_top).mpr fun _ _ => h

/-! ### Choosing the edge for a pass -/

variable [DecidableEq V] {z : V} {owner : V → ι} {ks : List V} {E₀ E' : V → V → WithTop ℝ}

/-- **A pass does not lower the rigidity.** -/
theorem SplitStep.rmsRigidity_le (hks : ∀ v, v ∈ ks) (h : SplitStep z owner ks D E E') :
    rmsRigidity E ≤ rmsRigidity E' := by
  obtain ⟨i, j, a, b, hs⟩ := h
  exact rmsRigidity_le_of_le
    (fun x y _ => flexibility_nonneg
      (fun x y k => le_add_of_close_eq_inr hs.close_eq (hks k) x y) x y)
    fun x y _ => (le_of_close_eq_inr hs.close_eq x y).trans ((lowerRef_le E i j a b).1 x y)

/-- The rigidity does not go down during a run. -/
theorem rmsRigidity_le_of_reflTransGen (hks : ∀ v, v ∈ ks)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E) :
    rmsRigidity E₀ ≤ rmsRigidity E := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (hs.rmsRigidity_le hks)

/-- A pass for the edge `e` from the candidates `K`, such that no other candidate's pass leads to a
smaller change of the rigidity. For a candidate `e'`, the pass takes the new entries `a e'` and
`b e'`. -/
structure IsLeastRigidStep (z : V) (owner : V → ι) (ks : List V) (D : V → V → WithTop ℝ)
    (K : Finset (V × V)) (a b : V × V → ℝ) (e : V × V) (E E' : V → V → WithTop ℝ) : Prop where
  /-- The edge is a candidate. -/
  mem : e ∈ K
  /-- `E'` is the result of the pass for this edge. -/
  isSplitStep : IsSplitStep z owner ks D e.1 e.2 (a e) (b e) E E'
  /-- The passes for the other candidates change the rigidity at least as much. -/
  le : ∀ e' ∈ K, ∀ F, IsSplitStep z owner ks D e'.1 e'.2 (a e') (b e') E F →
    |rmsRigidity E' - rmsRigidity E| ≤ |rmsRigidity F - rmsRigidity E|

/-- **The rule finds an edge**, at any time in a run and for every nonempty set of candidates. If
the new entries follow the greedy or the less greedy strategy for every candidate, so does the
pass that is found. -/
theorem exists_isLeastRigidStep (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E) {K : Finset (V × V)}
    (hK : K.Nonempty) {a b : V × V → ℝ} (hl : ∀ e ∈ K, ¬ IsLocalPair z owner e.1 e.2)
    (ha : ∀ e ∈ K, (a e : WithTop ℝ) ≤ E e.1 z) (hb : ∀ e ∈ K, (b e : WithTop ℝ) ≤ E z e.2)
    (hab : ∀ e ∈ K, D e.1 e.2 ≤ ((a e + b e : ℝ) : WithTop ℝ)) :
    ∃ e E', IsLeastRigidStep z owner ks D K a b e E E' := by
  have ex : ∀ e : K, ∃ F, IsSplitStep z owner ks D e.val.1 e.val.2 (a e) (b e) E F := fun e =>
    exists_isSplitStep hks h₀ h (hl e e.property) (ha e e.property) (hb e e.property)
      (hab e e.property)
  choose F hF using ex
  have := hK.to_subtype
  obtain ⟨e, he⟩ := Finite.exists_min fun e => |rmsRigidity (F e) - rmsRigidity E|
  refine ⟨e, F e, e.property, hF e, fun e' he' F' hF' => ?_⟩
  obtain rfl : F ⟨e', he'⟩ = F' := Sum.inr.inj ((hF ⟨e', he'⟩).close_eq.symm.trans hF'.close_eq)
  exact he ⟨e', he'⟩

end Rms

/-! ### Examples -/

/-- Three time-points, where the time from `0` to `1` is fixed at `5`, and the time from `0` to `2`
is between `0` and `1`. -/
private noncomputable def threePoints : Fin 3 → Fin 3 → WithTop ℝ :=
  ![![0, (5 : ℝ), (1 : ℝ)], ![(-5 : ℝ), 0, (-4 : ℝ)], ![0, (5 : ℝ), 0]]

/-- The pairs of the example have the rigidities `1`, `1 / 2` and `1 / 2`. -/
private example : rigidity threePoints 0 1 = 1 ∧ rigidity threePoints 0 2 = 1 / 2 ∧
    rigidity threePoints 1 2 = 1 / 2 := by
  have h₁ : flexibility threePoints 0 1 = ((0 : ℝ) : WithTop ℝ) := by
    change ((5 : ℝ) : WithTop ℝ) + ((-5 : ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_add]
    norm_num
  have h₂ : flexibility threePoints 0 2 = ((1 : ℝ) : WithTop ℝ) := add_zero _
  have h₃ : flexibility threePoints 1 2 = ((1 : ℝ) : WithTop ℝ) := by
    change ((-4 : ℝ) : WithTop ℝ) + ((5 : ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_add]
    norm_num
  rw [rigidity_of_eq_coe h₁, rigidity_of_eq_coe h₂, rigidity_of_eq_coe h₃]
  norm_num

end Cslib.Algorithms.TemporalNetworks
