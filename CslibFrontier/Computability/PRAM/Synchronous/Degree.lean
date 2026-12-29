/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# The degree bound for synchronous CREW

Each read splits on the old state. Each write changes a cell by a sum of
corrections, at most one of which is active on any given input. This gives the
two halves of the Fibonacci recurrence without requiring processors to remember
their full history or writers to publish distinct symbols.

## Main results

* `Execution.degree_le` bounds the real degree of the output by `F(2T+1)`
  after $T$ steps.
* `Computes.degree_le` applies the bound to a function computed in that time.

## References

[Dietzfelbinger, Kutyłowski and Reischuk][DietzfelbingerKutylowskiReischuk1994],
Definition 2.13, Lemma 3.2 and Theorem 3.1.
-/

public section

namespace Cslib.PRAM.Synchronous

open BitString QueryComplexity

variable {n a b : ℕ} {I Q W : Type*}

/-- On the finite input cube, only finitely many disjoint cases can occur.
A sum over those cases preserves the common degree bound. -/
private theorem of_disjoint (s : I → Set (BitString n)) (f : BitString n → ℝ)
    (unique : ∀ x i k, x ∈ s i → x ∈ s k → i = k)
    (miss : ∀ x, (∀ i, x ∉ s i) → f x = 0)
    (piece : ∀ i, (s i).indicator f ∈ lowDegree ℝ (Fin n) a) :
    f ∈ lowDegree ℝ (Fin n) a := by
  have finite : (⋃ x, {i | x ∈ s i}).Finite :=
    Set.finite_iUnion fun x => Set.Subsingleton.finite fun i hi k hk => unique x i k hi hk
  have disj : (↑finite.toFinset : Set I).PairwiseDisjoint s :=
    fun i _ k _ ne => Set.disjoint_left.mpr fun x hi hk => ne (unique x i k hi hk)
  have cover : Function.support f ⊆ ⋃ i ∈ finite.toFinset, s i := by
    intro x hx
    obtain ⟨i, hi⟩ := not_forall_not.mp (fun h => hx (miss x h))
    exact Set.mem_iUnion₂.mpr ⟨i, finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x, hi⟩), hi⟩
  have eq : f = ∑ i ∈ finite.toFinset, (s i).indicator f := by
    calc
      f = _ := (Set.indicator_eq_self.mpr cover).symm
      _ = _ := by
        rw [Finset.indicator_biUnion _ _ disj]
        funext x
        rw [Finset.sum_apply]
  rw [eq]
  exact sum_mem_lowDegree _ fun i _ => piece i

/-- All real functions of one observation have degree at most `d`.
Taking indicators recovers the information classes of Definition 2.13. -/
private def Observation (d : ℕ) (f : BitString n → Q) : Prop :=
  ∀ g : Q → ℝ, (fun x => g (f x)) ∈ lowDegree ℝ (Fin n) d

/-- Fixing the old state fixes the read address. Each piece is the product
of a state indicator and a function of one old word. -/
private theorem readDegree {f : BitString n → Q} {cell : Q → BitString n → W}
    (hs : Observation a f) (hc : ∀ q, Observation b (cell q)) (update : Q → W → Q) :
    Observation (a + b) (fun x => update (f x) (cell (f x) x)) := by
  classical
  intro g
  refine of_disjoint (fun q => {x | f x = q}) _ (fun _ _ _ h k => Eq.trans (Eq.symm h) k)
    (fun x h => (h (f x) rfl).elim) ?_
  intro q
  convert mul_mem_lowDegree (hs (fun r => if r = q then 1 else 0))
    (hc q (fun w => g (update q w))) using 1
  ext x
  by_cases h : f x = q <;> simp [Set.indicator, h]

variable {m : Machine I Q W} {t T : ℕ}

/-- Subtract the old observation. On the inputs where processor `i` writes,
its correction is the emitted value minus the old value, both gated by its
write flag. Without a writer the correction vanishes. -/
private theorem writeDegree (e : Execution m n T) (ht : t < T) (j : ℕ)
    (old : Observation b (e.cell t j)) (next : ∀ i, Observation a (e.state (t + 1) i)) :
    Observation (b + a) (e.cell (t + 1) j) := by
  classical
  intro g
  let writes (i : I) := {x | m.target i (e.state (t + 1) i x) = some j}
  let delta := fun x => g (e.cell (t + 1) j x) - g (e.cell t j x)
  have correction : delta ∈ lowDegree ℝ (Fin n) (b + a) := by
    refine of_disjoint writes _ (fun x i k => (e.legal x).exclusive t ht i k j) ?_ ?_
    · intro x miss
      exact sub_eq_zero.mpr (congrArg g ((e.legal x).keep t ht j miss))
    · intro i
      let gate (q : Q) := m.target i q = some j
      have emit := next i (fun q => if gate q then g (m.emit i q) else 0)
      have mask := next i (fun q => if gate q then 1 else 0)
      convert Submodule.sub_mem _ (lowDegree_mono (Nat.le_add_left a b) emit)
        (mul_mem_lowDegree (old g) mask) using 1
      ext x
      by_cases h : x ∈ writes i
      · rw [Set.indicator_of_mem h]
        simp [delta, (e.legal x).write t ht i j h, gate, show m.target i _ = some j from h]
      · rw [Set.indicator_of_notMem h]
        simp [gate, show m.target i (e.state (t + 1) i x) ≠ some j from h]
  convert Submodule.add_mem _ correction (lowDegree_mono (Nat.le_add_right b a) (old g)) using 1
  ext x
  exact (sub_add_cancel _ _).symm

/-- Lemma 3.2. A processor starts at degree zero and a cell at degree at most one. -/
private theorem Execution.observations (e : Execution m n T) (ht : t ≤ T) :
    (∀ i, Observation (Nat.fib (2 * t)) (e.state t i)) ∧
    (∀ j, Observation (Nat.fib (2 * t + 1)) (e.cell t j)) := by
  induction t with
  | zero =>
    constructor
    · intro i g
      rw [show e.state 0 i = fun _ => m.init i from funext fun x => (e.legal x).start i]
      exact const_mem_lowDegree _ _
    · intro j g
      rw [show e.cell 0 j = _ from funext fun x => (e.legal x).load j]
      by_cases hj : j < n
      · simpa [Machine.load, hj] using DecisionTree.comp_eval_mem_lowDegree
          (fun b => g (m.input b)) (.node (⟨j, hj⟩ : Fin n) (.leaf false) (.leaf true))
      · simpa [Machine.load, hj] using
          const_mem_lowDegree (ι := Fin n) 1 (g m.blank)
  | succ t ih =>
    obtain ⟨hs, hc⟩ := ih (Nat.le_of_succ_le ht)
    have next (i) : Observation (Nat.fib (2 * (t + 1))) (e.state (t + 1) i) := by
      rw [Nat.mul_succ, Nat.fib_add_two,
        show e.state (t + 1) i = _ from funext fun x => (e.legal x).read t ht i]
      exact readDegree (hs i) (fun q => hc (m.read i q)) (m.update i)
    refine ⟨next, fun j => ?_⟩
    rw [Nat.mul_succ, Nat.fib_add_two (n := 2 * t + 1)]
    exact writeDegree e ht j (hc j) next

/-- Theorem 3.1 in integer form, before inverting the Fibonacci threshold. -/
theorem Execution.degree_le (e : Execution m n T) : degree e.output ≤ Nat.fib (2 * T + 1) :=
  degree_le_iff_mem_lowDegree.mpr ((e.observations le_rfl).2 0 (fun w => bitVal ℝ (m.out w)))

/-- A function computed in `T` synchronous steps has degree at most `F(2T+1)`. -/
theorem Computes.degree_le {f : BooleanFunction n} (h : Computes T f) :
    degree f ≤ Nat.fib (2 * T + 1) := by
  obtain ⟨_, _, _, _, e, rfl⟩ := h
  exact e.degree_le

end Cslib.PRAM.Synchronous
