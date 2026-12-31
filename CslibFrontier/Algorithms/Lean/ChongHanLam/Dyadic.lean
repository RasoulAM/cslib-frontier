/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.ChongHanLam.Preservation
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Sharing Chong–Han–Lam phases between reports

This is a variant of the threads of [ChongHanLam2001], §§3–5. Organize the first
`2 ^ H` reports in a binary tree. A node of width `b` and index `q` serves reports
`q * b + 1` through `q * b + b`. Its lists account for a prefix of the reports ending
`b` places before the first report of the node. At a leaf the prefix ends one report
before the report to be produced. The two children take the same lists and independently
apply one phase with different prefixes and size bounds.

Decreasing the size bound preserves the list requirements at the old length bound.
This lets the left child use its parent's lists directly. Both children can test length
with at most `8 * b - 2` rounds of doubling, where `b` is the child's width. The variant need not
give the same individual reports as the paper, since a stage may make extra selections
from large trees.

## Main results

* `requirements_lists` gives the list invariant at every node.
* `isStaged_report` shows that the reports are valid Borůvka stages.
* `upTo_report_eq_msf` gives the minimum spanning forest.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001].
-/

public section

namespace Cslib.Algorithms.ChongHanLam.Dyadic

open Cslib.Multigraph

variable {V E W : Type*} [LinearOrder W] {ends : E → Sym2 V} {w : E → W}
  {S : Finset E} {B : ℕ → Set E} {H d b q : ℕ}

/-- Last report already taken into account at the node of width `b` and index `q`. -/
@[expose] def received (b q : ℕ) : ℕ := q * b + 1 - b

/-- Last report in the interval served by the node. -/
@[expose] def target (b q : ℕ) : ℕ := q * b + b

/-- The list length bound used at this node. -/
@[expose] def cap (b q : ℕ) : ℕ := 2 ^ (target b q - received b q) - 1

/-- How far the two children are from the left edge of their parent's interval. -/
theorem child_offset (b q : ℕ) :
    q * b = q / 2 * (2 * b) ∨ q * b = q / 2 * (2 * b) + b := by
  rw [← Nat.mul_assoc]
  rcases show q = q / 2 * 2 ∨ q = q / 2 * 2 + 1 by omega with h | h
  · exact .inl (congrArg (· * b) h)
  · exact .inr ((congrArg (· * b) h).trans (Nat.succ_mul _ _))

/-- The reports needed by a parent come no later than those needed by its children. -/
theorem received_parent (b q : ℕ) : received (2 * b) (q / 2) ≤ received b q := by
  unfold received
  rcases child_offset b q with h | h <;> omega

private theorem target_le_parent (b q : ℕ) : target b q ≤ target (2 * b) (q / 2) := by
  unfold target
  rcases child_offset b q with h | h <;> omega

/-- Doubling rounds for a child of width `b` with parent at depth `d`.
At the root the parent covers just `2 * b` reports. At every other
level the interval from the parent's prefix to its last report
contains at most `4 * b - 1` reports. -/
@[expose] def window (d b : ℕ) : ℕ := if d = 0 then 4 * b else 8 * b - 2

/-- The window covers the square of the parent cap. -/
private theorem sq_cap_parent (b : ℕ) (hq : q / 2 < 2 ^ d) :
    cap (2 * b) (q / 2) ^ 2 ≤ 2 ^ window d b := by
  unfold cap
  refine (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold target received window
  split
  · subst d
    rw [show q / 2 = 0 by omega, Nat.zero_mul]
    omega
  · omega

-- A smaller size bound only makes the obligations for light edges weaker.
private theorem lower {N N' c : ℕ} {F : Set E} {σ : State V E W}
    (h : Requirements ends w S N F c σ) (le : N' ≤ N) : Requirements ends w S N' F c σ where
  group_subset := h.group_subset
  external := h.external
  unique := h.unique
  card_le := h.card_le
  mem_of_light he hxy hj hp hl :=
    h.mem_of_light he hxy hj hp (lt_of_lt_of_le hl (Nat.cast_le.mpr le))
  heavy_of_not_isPrimary hd hp hl :=
    h.heavy_of_not_isPrimary hd hp (lt_of_lt_of_le hl (Nat.cast_le.mpr le))
  threshold_heavy hu ht hl := h.threshold_heavy hu ht (lt_of_lt_of_le hl (Nat.cast_le.mpr le))
  threshold_le := h.threshold_le

private theorem child {σ : State V E W} (hw : Function.Injective w) (hq : q / 2 < 2 ^ d)
    (hB : IsStaged ends w S B (received b q))
    (h : Requirements ends w S (2 ^ target (2 * b) (q / 2))
      (upTo B (received (2 * b) (q / 2))) (cap (2 * b) (q / 2)) σ) :
    Requirements ends w S (2 ^ target b q) (upTo B (received b q)) (cap b q)
      (step ends w σ (between B (received (2 * b) (q / 2)) (received b q))
        (2 ^ window d b) (cap b q)) := by
  have old := hB.phase hw (received_parent b q) h (sq_cap_parent b hq)
  have le : 2 ^ target b q ≤ 2 ^ target (2 * b) (q / 2) :=
    Nat.pow_le_pow_right (by decide) (target_le_parent b q)
  have phase : Phase ends w S (2 ^ target b q) (upTo B (received (2 * b) (q / 2)))
      (between B (received (2 * b) (q / 2)) (received b q)) (cap (2 * b) (q / 2))
      (2 ^ received (2 * b) (q / 2)) (cap b q) (2 ^ received b q) σ (2 ^ window d b) :=
    ⟨lower h le, hw, old.subset_msf, old.exitBounded, old.grown, le.trans old.le_mul,
      old.grown', two_pow_le_succ_mul_two_pow _ _, old.sq_le⟩
  have step := phase.requirements_step
  rwa [upTo_union_between B (received_parent b q)] at step

section Definitions

variable (ends : E → Sym2 V) (w : E → W) (S : Finset E)

/-- Lists at depth `d`, width `b` and index `q`. The parent has twice the width.
Depth zero starts with the full root interval and no reports. -/
noncomputable def lists (B : ℕ → Set E) : ℕ → ℕ → ℕ → State V E W
  | 0, b, _ => initial ends w S (cap b 0)
  | d + 1, b, q =>
    step ends w (lists B d (2 * b) (q / 2))
      (between B (received (2 * b) (q / 2)) (received b q)) (2 ^ window d b) (cap b q)

/-- Report `i` for a tree of height `H`. The reports numbered one through `2 ^ H` are used. -/
noncomputable def report (H i : ℕ) : Set E :=
  output w (lists ends w S (fun k => if _ : k < i then report H k else ∅) H 1 (i - 1))
termination_by i

end Definitions

/-- The root at width `b` starts with no reports. -/
theorem lists_zero (B : ℕ → Set E) (b : ℕ) :
    lists ends w S B 0 b 0 = initial ends w S (cap b 0) := by rw [lists]

/-- Each non-root node needs just one phase on the lists of its parent. -/
theorem lists_succ (B : ℕ → Set E) (d b q : ℕ) :
    lists ends w S B (d + 1) b q =
      step ends w (lists ends w S B d (2 * b) (q / 2))
        (between B (received (2 * b) (q / 2)) (received b q)) (2 ^ window d b) (cap b q) := by
  rw [lists]

private theorem lists_congr {B' : ℕ → Set E} (d b q : ℕ)
    (h : ∀ k, 0 < k → k ≤ received b q → B k = B' k) :
    lists ends w S B d b q = lists ends w S B' d b q := by
  induction d generalizing b q with
  | zero => rfl
  | succ d ih =>
    rw [lists_succ, lists_succ, ih _ _ fun k h0 hk => h k h0 (hk.trans (received_parent b q)),
      between_congr fun k hk hk' => h k (Nat.zero_lt_of_lt hk) hk']

/-- Leaf `q` reads only the preceding reports and supplies report `q + 1`. -/
theorem report_eq (H q : ℕ) :
    report ends w S H (q + 1) = output w (lists ends w S (report ends w S H) H 1 q) := by
  rw [report, Nat.add_sub_cancel, lists_congr H 1 q fun k _ hk => ?_]
  simp only [received, Nat.mul_one, Nat.add_sub_cancel] at hk
  rw [dite_eq_left (Nat.lt_succ_of_le hk)]

/-- Each node satisfies the requirements as soon as the reports it needs are valid stages. -/
theorem requirements_lists (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) (hb : 0 < b) (hq : q < 2 ^ d)
    (hB : IsStaged ends w S B (received b q)) :
    Requirements ends w S (2 ^ target b q) (upTo B (received b q)) (cap b q)
      (lists ends w S B d b q) := by
  induction d generalizing b q with
  | zero =>
    have hq0 : q = 0 := by omega
    subst q
    have hr : received b 0 = 0 := by simp [received, Nat.sub_eq_zero_of_le hb]
    rw [lists_zero, hr, upTo_zero]
    exact requirements_initial hw hloop hpar
      (by rw [cap, hr, Nat.sub_zero, Nat.sub_add_cancel Nat.one_le_two_pow])
  | succ d ih =>
    rw [Nat.pow_succ] at hq
    rw [lists_succ]
    exact child hw (by omega) hB (ih (by omega) (by omega) (hB.mono (received_parent b q)))

/-- In the tree of height `H`, the first `i ≤ 2 ^ H` reports form Borůvka stages. -/
theorem isStaged_report (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) {i : ℕ} (hi : i ≤ 2 ^ H) :
    IsStaged ends w S (report ends w S H) i := by
  induction i with
  | zero => exact .zero
  | succ q ih =>
    have prior := ih (Nat.le_of_succ_le hi)
    have hr : received 1 q = q := by simp [received]
    have hcap : cap 1 q = 1 := by simp [cap, hr, target]
    have h := requirements_lists (b := 1) hw hloop hpar (by decide) hi
      (B := report ends w S H) (by rw [hr]; exact prior)
    rw [hcap, hr, target, Nat.mul_one] at h
    exact h.isStaged_succ prior (report_eq H q)

/-- Once the reports cover all possible growth, their union is the minimum spanning forest. -/
theorem upTo_report_eq_msf (hw : Function.Injective w)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S)
    (hn : ∀ v, (joined ends S v).ncard < 2 ^ (2 ^ H + 1)) :
    upTo (report ends w S H) (2 ^ H) = msf ends w S :=
  (isStaged_report hw hloop hpar le_rfl).upTo_eq_msf_of_ncard_lt hw hn

/-- A full incoming edge cannot close a circuit with the old groups and the remaining
full edges. The current list invariant excludes edges internal to the old forest. -/
theorem not_joins_of_mem_full (hw : Function.Injective w)
    (hB : IsStaged ends w S B (received b q)) {σ : State V E W}
    (h : Requirements ends w S (2 ^ target (2 * b) (q / 2))
      (upTo B (received (2 * b) (q / 2))) (cap (2 * b) (q / 2)) σ)
    {e : E} (he : e ∈ full ends σ (between B (received (2 * b) (q / 2)) (received b q)))
    {x y : V} (hxy : ends e = s(x, y)) :
    ¬Joins ends (σ.group ∪
      full ends σ (between B (received (2 * b) (q / 2)) (received b q)) \ {e}) x y := by
  have hf := (isAcyclic_msf _ hw).mono hB.subset_msf
  rw [← upTo_union_between B (received_parent b q)] at hf
  have hne : e ∉ σ.group := by
    obtain ⟨_, _, z, hz, hj⟩ := h.external ((mem_full_iff hxy).1 he).2.1
    exact fun hg => hj (Joins.of_mem (h.group_subset hg) hz)
  refine fun hj => isAcyclic_iff.1 hf e (Or.inr he.1) x y hxy (hj.mono ?_)
  rintro f (hg | ⟨hg, hne'⟩)
  · exact ⟨Or.inl (h.group_subset hg), fun heq => hne (heq ▸ hg)⟩
  · exact ⟨Or.inr hg.1, hne'⟩

open Classical in
/-- Number of the last report through `i` emitting an edge, or zero. -/
noncomputable def latest (B : ℕ → Set E) : ℕ → E → ℕ
  | 0, _ => 0
  | i + 1, e => if e ∈ B (i + 1) then i + 1 else latest B i e

/-- No report has been made at initialization. -/
theorem latest_zero (B : ℕ → Set E) (e : E) : latest B 0 e = 0 := by rw [latest]

/-- Each edge can update its own report number from just its new flag. -/
theorem latest_succ (B : ℕ → Set E) (i : ℕ) (e : E) [Decidable (e ∈ B (i + 1))] :
    latest B (i + 1) e = if e ∈ B (i + 1) then i + 1 else latest B i e := by
  rw [latest]
  split_ifs <;> rfl

/-- A single comparison against a prefix snapshot tests membership in every interval
ending at that prefix. An edge may have been reported more than once. -/
theorem lt_latest_iff (B : ℕ → Set E) (a i : ℕ) (e : E) :
    a < latest B i e ↔ e ∈ between B a i := by
  induction i with
  | zero =>
    rw [latest_zero]
    exact iff_of_false (Nat.not_lt_zero _) fun ⟨j, h, hj, _⟩ => by omega
  | succ i ih =>
    rw [latest]
    split
    · rename_i he
      exact ⟨fun h => ⟨_, h, le_rfl, he⟩, fun ⟨_, h, hj, _⟩ => h.trans_le hj⟩
    · rename_i he
      rw [ih]
      refine ⟨fun ⟨j, h, hj, hem⟩ => ⟨j, h, hj.trans i.le_succ, hem⟩, ?_⟩
      rintro ⟨j, h, hj, hem⟩
      exact ⟨j, h, Nat.le_of_lt_succ (hj.lt_of_ne (fun eq => he (eq ▸ hem))), hem⟩

/-! ### Number of reports -/

/-- The root lists need at most one edge per other vertex and at most
one entry per input edge. This many reports also suffice to span each
component, regardless of the number of isolated vertices. -/
@[expose] def height (n m : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (min n (m + 1)))

theorem root_cap (H : ℕ) : cap (2 ^ H) 0 = 2 ^ (2 ^ H) - 1 := by
  simp [cap, received, target, Nat.sub_eq_zero_of_le (Nat.two_pow_pos H)]

/-- The root accommodates all initial lists and the report count is logarithmic. -/
theorem height_bounds (n m : ℕ) :
    min (n - 1) m ≤ cap (2 ^ height n m) 0 ∧
      2 ^ height n m ≤ max 1 (2 * Nat.clog 2 (min n (m + 1))) := by
  have h : min n (m + 1) ≤ 2 ^ (2 ^ height n m) := (Nat.le_pow_clog Nat.one_lt_two _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog Nat.one_lt_two _))
  rw [root_cap]
  refine ⟨by omega, ?_⟩
  unfold height
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (min n (m + 1))) with zero | pos
  · simp [zero]
  exact (Nat.pow_clog_le_mul Nat.one_lt_two pos.ne').trans (le_max_right ..)

end Cslib.Algorithms.ChongHanLam.Dyadic
