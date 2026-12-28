/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Retry
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.InferenceCost
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PrincipalCost

/-!
# Combined cost of the doubling driver

With `K` attempts and `N` rows at the final capacity, span is bounded by
`K` times the bound for the largest table at a common depth. Space is
reused. Each job's syntax is charged `K` times in the work bound. The
charge for its instance slots sums a geometric series and is at most
twice the final slot contribution.

This accounts for all PRAM invocations, including those ending in a type
error or a capacity error. As in `Batch.retry`, host control and preparation
of the specialized instances are outside the PRAM charge.

## Main results

* `Batch.History.cost` uses a common bound on the actual solves.
* `Batch.History.principal_cost` applies the depth bound of the source plan.
* `Batch.History.cost_any` works on every compiled input, including failures.
* `Batch.Estimate.peak_le` bounds the largest processor pool by the final row count.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

namespace Batch

universe u

variable {rule : WriteRule} {machine : ∀ n, Kernel rule n} {res : Retry}
  {n i j d time lanes words : ℕ} {bits : ℕ → ℕ} {p : Plan} {Base : Type u}

/-- Sum of `rows + 1` over an inclusive interval of attempts. -/
@[expose] def rowSum (p : Plan) (n first last : ℕ) :=
  (last + 1 - first) * (p.nodes + n + 1) +
    p.references * (2 ^ (last + 2) - 2 ^ (first + 1))

theorem rows_mono (p : Plan) (n : ℕ) (le : i ≤ j) :
    p.rowCount n (capacity i) ≤ p.rowCount n (capacity j) := by
  rw [Plan.rowCount_eq, Plan.rowCount_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (capacity_strict.monotone le))) _

private theorem rowSum_last (p : Plan) (n i : ℕ) :
    rowSum p n i i = p.rowCount n (capacity i) + 1 := by
  rw [rowSum, Plan.rowCount_eq, slot_size, pow_succ _ (i + 1),
    show i + 1 - i = 1 by omega, Nat.one_mul,
    show 2 ^ (i + 1) * 2 - 2 ^ (i + 1) = 2 ^ (i + 1) by omega]
  omega

private theorem rowSum_step (p : Plan) (n : ℕ) (lt : i < j) :
    rowSum p n i j = p.rowCount n (capacity i) + 1 + rowSum p n (i + 1) j := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show (i + 1) + 1 ≤ j + 2 by omega)
  have shift : 2 ^ (j + 2) - 2 ^ (i + 1) =
      2 ^ (i + 1) + (2 ^ (j + 2) - 2 ^ (i + 1 + 1)) := by
    rw [pow_succ _ (i + 1)] at le ⊢
    omega
  rw [rowSum, rowSum, Plan.rowCount_eq, slot_size, shift, Nat.mul_add p.references,
    show j + 1 - i = (j + 1 - (i + 1)) + 1 by omega, Nat.succ_mul]
  omega

/-- One depth bound for all PRAM invocations from `first` through `last`. -/
@[expose] def DepthBound (machine : ∀ n, Kernel rule n) (p : Plan) (n first last : ℕ)
    (Base : Type u) (d : ℕ) : Prop :=
  ∀ j, first ≤ j → j ≤ last →
    ∀ net, p.wiring n (capacity j) = some net →
      (machine (p.rowCount n (capacity j))).Bounded
        net (input _ (p.jobs n)).get Base d

theorem depthBound (machine : ∀ n, Kernel rule n) (p : Plan) (n i j : ℕ) :
    DepthBound machine p n i j Empty (3 * p.rowCount n (capacity j)) :=
  fun _ _ le _ _ _ _ _ _ _ => Or.inl (Nat.mul_le_mul_left 3 (rows_mono p n le))

private theorem time_mono {d r a : ℕ} (le : i ≤ j) :
    Kernel.batchTime i d r a ≤ Kernel.batchTime j d r a :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right le 2)) _)))) _

/-- Total span, work and peak space for the attempted tables. -/
@[expose] def retryLimit (p : Plan) (n first last d time lanes words : ℕ) : Usage :=
  let rows := p.rowCount n (capacity last)
  let span := Kernel.batchTime rows d (p.levels n) time
  ⟨(last + 1 - first) * span, lanes * rowSum p n first last * span, words * (rows + 1)⟩

private theorem retryLimit_step (lt : i < j) :
    retryLimit p n i j d time lanes words =
      let rows := p.rowCount n (capacity j)
      let span := Kernel.batchTime rows d (p.levels n) time
      (Usage.mk span (lanes * (p.rowCount n (capacity i) + 1) * span) (words * (rows + 1))).thenDo
        (retryLimit p n (i + 1) j d time lanes words) := by
  dsimp only [retryLimit, Usage.thenDo]
  rw [show j + 1 - i = (j + 1 - (i + 1)) + 1 by omega, Nat.succ_mul, Nat.add_comm,
    rowSum_step p n lt, Nat.mul_add lanes, Nat.add_mul, max_self]

variable (est : Estimate machine time lanes words bits) (ord : p.Ordered n 0)

include est ord in
theorem History.cost (h : History machine n p i res)
    (depth : DepthBound machine p n i res.last Base d) :
    res.used ≤ retryLimit p n i res.last d time lanes words := by
  induction h with
  | @stop i out ran done =>
    obtain ⟨net, hw⟩ := Plan.exists_wiring (capacity i) ord
    have cost := est.cost ord hw (Inspection.ran ran) (depth i le_rfl le_rfl net hw)
    dsimp only [retryLimit]
    rw [rowSum_last, show i + 1 - i = 1 by omega, Nat.one_mul]
    exact ⟨cost.span, cost.work, cost.space⟩
  | @grow i out rest ran full hist ih =>
    have lt : i < rest.last := hist.start_le
    obtain ⟨net, hw⟩ := Plan.exists_wiring (capacity i) ord
    have cost := est.cost ord hw (Inspection.ran ran) (depth i le_rfl lt.le net hw)
    have rows := rows_mono p n lt.le
    dsimp only
    rw [retryLimit_step lt]
    exact Usage.thenDo_mono ⟨cost.span.trans (time_mono rows),
        cost.work.trans (Nat.mul_le_mul_left _ (time_mono rows)),
        cost.space.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ rows))⟩
      (ih (fun j le => depth j (Nat.le_of_succ_le le)))

include est ord in
theorem History.principal_cost (h : History machine n p i res)
    (small : p.principalDepth n ≤ d) :
    res.used ≤ retryLimit p n i res.last d time lanes words :=
  h.cost est ord (Base := Empty) (fun _ _ _ _ hw => (machine _).bounded_of_plan ord hw small)

include est ord in
theorem History.cost_any (h : History machine n p i res) :
    res.used ≤ retryLimit p n i res.last (3 * p.rowCount n (capacity res.last))
      time lanes words :=
  h.cost est ord (depthBound machine p n i res.last)

include est ord in
/-- The processor and word-width bounds hold at any fixed capacity,
whether or not the adaptive driver visits it. -/
theorem Estimate.hardware (b : ℕ) :
    let rows := p.rowCount n b
    (machine rows).workers ≤ lanes * (rows + 1) ∧ (machine rows).width ≤ bits rows := by
  obtain ⟨net, hw⟩ := Plan.exists_wiring b ord
  obtain ⟨_, _, measured, _⟩ := measured machine ord hw Unit
    ((machine _).bounded net (input b (p.jobs n)).get Empty)
  have cost := est measured
  exact ⟨cost.processors, cost.width⟩

/-- The largest processor pool among all attempts, including the failed ones. -/
@[expose] def peakWorkers (machine : ∀ m, Kernel rule m) (n : ℕ) (p : Plan) (last : ℕ) :=
  (Finset.range (last + 1)).sup fun i => (machine (p.rowCount n (capacity i))).workers

theorem workers_le_peak (machine : ∀ m, Kernel rule m) (n : ℕ) (p : Plan) (hi : j ≤ i) :
    (machine (p.rowCount n (capacity j))).workers ≤ peakWorkers machine n p i :=
  Finset.le_sup (f := fun k => (machine (p.rowCount n (capacity k))).workers)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- An attempt starting later is also covered by this maximum. -/
theorem History.work (h : History machine n p i res) :
    res.used.work ≤ peakWorkers machine n p res.last * res.used.time := by
  induction h with
  | stop ran done =>
    exact (Inspection.work ran).trans (Nat.mul_le_mul_right _ (workers_le_peak _ _ _ le_rfl))
  | grow ran _ rest ih =>
    dsimp only [Usage.thenDo]
    rw [Nat.mul_add]
    have hi := Nat.le_of_succ_le rest.start_le
    exact Nat.add_le_add ((Inspection.work ran).trans
      (Nat.mul_le_mul_right _ (workers_le_peak _ _ _ hi))) ih

include est ord in
theorem Estimate.peak_le (last : ℕ) :
    peakWorkers machine n p last ≤ lanes * (p.rowCount n (capacity last) + 1) := by
  refine Finset.sup_le fun j hj => ?_
  have hi : j ≤ last := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (est.hardware ord (capacity j)).1.trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rows_mono p n hi)))

end Batch

end Cslib.LambdaCalculus.HindleyMilner
